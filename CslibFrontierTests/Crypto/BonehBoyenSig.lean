/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.BonehBoyenSig
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Boneh–Boyen Short Signatures

Executable and negative boundary witnesses for `Cslib.Crypto.BonehBoyenSig` using the
multiplication pairing `(a, b) ↦ a * b` on `ZMod 7` and `ZMod 11`:

1. **Weak Boneh–Boyen (`ZMod 7` and `ZMod 11`):**
   - Completeness across all `m : ZMod 7` with `x + m ≠ 0`.
   - Uniqueness via `smul_eq_generator_of_weakVerify` and `eq_weakSignVal_of_weakVerify`.
   - Negative boundary witness at forbidden message `m = -x` (`weakSign = none`, `weakVerifyBool =
     false` for all `σ : ZMod 7`).
2. **Full Boneh–Boyen (`ZMod 7` and `ZMod 11`):**
   - Completeness across multiple salts and messages, forbidden-salt `fullSign = none` boundary,
     and tampered message/salt failures.
   - Collision key recovery (`recoverY`) when two signatures produce the same group
     element.
   - Degenerate zero pairing collapsing verification.
3. **Exact `PMF` salt uniformity and resampling invariance (`ZMod 11`):**
   - `Fintype.card (ValidSalt x y m) = 10`, exact `(10 : ℝ≥0∞)⁻¹` mass per valid salt, and
     `eval_resign_fullSignProb`.
-/

public section

namespace CslibFrontierTests.Crypto.BonehBoyenSig

open Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig Cslib.Probability
open scoped ENNReal

/-- Multiplication pairing on `ZMod q`. -/
@[expose] def mulPairing (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q where
  toFun a := a • LinearMap.id
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- `mulPairing q` satisfies left non-degeneracy at `g₂ = 1`. -/
theorem mulPairing_nondeg (q : ℕ) (a : ZMod q) (ha : mulPairing q a 1 = 0) : a = 0 := by
  simpa only [mulPairing, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul, mul_one] using ha

/-- Executable weak Boneh–Boyen tests over `ZMod 7` (`x = 3`) and `ZMod 11` (`x = 5`), including
exhaustive verification over valid messages, tampered-message failure, and the forbidden message
`m = -x`. -/
theorem weakBB_exec_and_boundaries :
    (∀ m : ZMod 7, 3 + m ≠ 0 →
      weakVerifyBool (mulPairing 7) 1 1 (3 • (1 : ZMod 7)) m (weakSignVal (1 : ZMod 7) 3 m) =
        true) ∧
    weakSign (1 : ZMod 7) (3 : ZMod 7) 4 = none ∧
    (∀ σ : ZMod 7, weakVerifyBool (mulPairing 7) 1 1 (3 • (1 : ZMod 7)) 4 σ = false) ∧
    weakVerifyBool (mulPairing 7) 1 1 (3 • (1 : ZMod 7)) 2
        (weakSignVal (q := 7) (1 : ZMod 7) 3 1) =
      false ∧
    (∀ m : ZMod 11, 5 + m ≠ 0 →
      weakVerifyBool (mulPairing 11) 1 1 (5 • (1 : ZMod 11)) m (weakSignVal (1 : ZMod 11) 5 m) =
        true) ∧
    weakSign (1 : ZMod 11) (5 : ZMod 11) 6 = none := by
  decide +kernel

/-- Executable full Boneh–Boyen tests over `ZMod 7` and `ZMod 11`: completeness across salts,
forbidden-salt rejection, tampered salt/message rejection, colliding-signature `y` recovery, and
zero-pairing degeneracy. -/
theorem fullBB_exec_collision_and_boundaries :
    (∀ m r : ZMod 7, 3 + m + 5 * r ≠ 0 →
      fullVerifyBool (mulPairing 7) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) m
        (fullSignVal (1 : ZMod 7) 3 5 m r) = true) ∧
    fullSign (1 : ZMod 7) (3 : ZMod 7) 5 1 2 = none ∧
    (∀ σ : ZMod 7,
      fullVerifyBool (mulPairing 7) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1 ⟨σ, 2⟩ =
        false) ∧
    fullVerifyBool (mulPairing 7) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1
      ⟨(fullSignVal (q := 7) (1 : ZMod 7) 3 5 1 0).sig, 3⟩ = false ∧
    (let s₁ := fullSignVal (1 : ZMod 11) 2 4 1 3
     let s₂ := fullSignVal (1 : ZMod 11) 2 4 5 2
     s₁.sig = s₂.sig ∧ s₁.salt ≠ s₂.salt ∧
       recoverY 1 s₁.salt 5 s₂.salt = (4 : ZMod 11)) ∧
    fullVerifyBool (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7)
      1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1 (fullSignVal (1 : ZMod 7) 3 5 1 2) =
      true := by
  decide +kernel

/-- Local primality witness for `11`. -/
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Weak uniqueness, `ValidSalt` cardinality, uniform salt mass, and `resign` invariance over
`ZMod 11`. -/
theorem weakBB_uniqueness_and_fullBB_pmf_zmod11 :
    (∀ σ : ZMod 11,
      weakVerify (mulPairing 11) 1 1 ((5 : ZMod 11) • 1) 2 σ →
      σ = weakSignVal (q := 11) (1 : ZMod 11) 5 2) ∧
    Fintype.card (ValidSalt (2 : ZMod 11) 4 3) = 10 ∧
    ProbComp.eval (fullSignProb (q := 11) (1 : ZMod 11) 2 4 3 (by decide))
      (fullSignVal (1 : ZMod 11) 2 4 3 1) = (10 : ℝ≥0∞)⁻¹ ∧
    ProbComp.eval (do
        let s ← fullSignProb (q := 11) (1 : ZMod 11) 2 4 3 (by decide)
        resign (1 : ZMod 11) 2 4 3 (by decide) s) =
      ProbComp.eval (fullSignProb (q := 11) (1 : ZMod 11) 2 4 3 (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hver
    exact eq_weakSignVal_of_weakVerify (mulPairing 11) 1 1 (mulPairing_nondeg 11)
      (by decide) hver
  · exact card_validSalt (q := 11) (x := 2) (y := 4) (m := 3) (by decide)
  · exact eval_fullSignProb_apply_mem (q := 11) (1 : ZMod 11) (by decide) (by decide)
  · exact eval_resign_fullSignProb (q := 11) (1 : ZMod 11) (by decide)

end CslibFrontierTests.Crypto.BonehBoyenSig
