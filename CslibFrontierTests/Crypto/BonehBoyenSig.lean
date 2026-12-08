/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.BonehBoyenSig

/-!
# Tests for Boneh–Boyen Short Signatures

Executable and negative boundary witnesses for `Cslib.Crypto.BonehBoyenSig` using the
multiplication pairing `LinearMap.mul (ZMod q) (ZMod q)` on `ZMod 7` and `ZMod 11`:

1. **Weak Boneh–Boyen (`ZMod 7`):**
   - Exhaustive completeness across all `m : ZMod 7` with `x + m ≠ 0`.
   - Tampered-message failure and negative boundary witness at forbidden message `m = -x`
     (`weakSign = none`, `¬ weakVerify ...` for all `σ : ZMod 7`).
2. **Full Boneh–Boyen (`ZMod 7` and `ZMod 11`):**
   - Exhaustive completeness across `(m, r)` pairs, forbidden-salt `fullSign = none` boundary,
     and tampered message/salt failures.
   - Collision key recovery (`recoverY`) when two signatures produce the same group element, and
     the `y = 0` failure boundary of `retargetSig` when retargeting onto a new message.
   - Degenerate zero pairing collapsing verification.
-/

public section

namespace CslibFrontierTests.Crypto.BonehBoyenSig

open Cslib.Crypto.BonehBoyenSig

/-- Executable weak Boneh–Boyen tests over `ZMod 7` (`x = 3`), including exhaustive verification
over valid messages, tampered-message failure, and the forbidden message `m = -x`. -/
theorem weakBB_exec_and_boundaries :
    (∀ m : ZMod 7, 3 + m ≠ 0 →
      weakVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) m
        (weakSignVal (1 : ZMod 7) 3 m)) ∧
    weakSign (1 : ZMod 7) (3 : ZMod 7) 4 = none ∧
    (∀ σ : ZMod 7,
      ¬ weakVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) 4 σ) ∧
    ¬ weakVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) 2
        (weakSignVal (q := 7) (1 : ZMod 7) 3 1) := by
  decide +kernel

/-- Executable full Boneh–Boyen tests over `ZMod 7` and `ZMod 11`: completeness across salts,
forbidden-salt rejection, tampered salt/message rejection, colliding-signature `y` recovery, and
zero-pairing degeneracy. -/
theorem fullBB_exec_collision_and_boundaries :
    (∀ m r : ZMod 7, 3 + m + 5 * r ≠ 0 →
      fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) m
        (fullSignVal (1 : ZMod 7) 3 5 m r)) ∧
    fullSign (1 : ZMod 7) (3 : ZMod 7) 5 1 2 = none ∧
    (∀ σ : ZMod 7,
      ¬ fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1
          ⟨σ, 2⟩) ∧
    ¬ fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1
        ⟨(fullSignVal (q := 7) (1 : ZMod 7) 3 5 1 0).sig, 3⟩ ∧
    (let s₁ := fullSignVal (1 : ZMod 11) 2 4 1 3
     let s₂ := fullSignVal (1 : ZMod 11) 2 4 5 2
     s₁.sig = s₂.sig ∧ s₁.salt ≠ s₂.salt ∧
       recoverY 1 s₁.salt 5 s₂.salt = (4 : ZMod 11)) ∧
    fullVerify (0 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7)
      1 1 (3 • (1 : ZMod 7)) (5 • (1 : ZMod 7)) 1 (fullSignVal (1 : ZMod 7) 3 5 1 2) := by
  decide +kernel

private theorem retargetSig_zero_y_boundary :
    fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7))
        ((0 : ZMod 7) • (1 : ZMod 7)) 1 (fullSignVal (1 : ZMod 7) 3 0 1 0) ∧
      ¬ fullVerify (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 (3 • (1 : ZMod 7))
        ((0 : ZMod 7) • (1 : ZMod 7)) 2
        (retargetSig (0 : ZMod 7) 1 (fullSignVal (1 : ZMod 7) 3 0 1 0) 2) := by
  decide +kernel

end CslibFrontierTests.Crypto.BonehBoyenSig
