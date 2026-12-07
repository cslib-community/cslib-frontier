/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.VisualCrypto

/-!
# Concrete and Boundary Tests for Naor–Shamir Visual Cryptography

Concrete `stackWeight` evaluations for `twoNScheme` (`(2, 2)` and `(2, 4)`) and `kkScheme`
(`(3, 3)` and `(4, 4)`), and a negative witness showing that equal basis matrices (`S0 = S1`)
cannot satisfy `IsThresholdVisualScheme`.
-/

public section

namespace CslibFrontierTests.Crypto.VisualCrypto

open Cslib.Crypto.Protocols.SecretSharing.VisualCrypto

theorem twoNScheme_stackWeight_witness :
    stackWeight Finset.univ (twoNScheme 2).S0 = 1 ∧
      stackWeight Finset.univ (twoNScheme 2).S1 = 2 ∧
      stackWeight ({1, 3} : Finset (Fin 4)) (twoNScheme 4).S0 = 1 ∧
      stackWeight ({1, 3} : Finset (Fin 4)) (twoNScheme 4).S1 = 2 := by
  decide

theorem kkScheme_stackWeight_witness :
    stackWeight Finset.univ (kkScheme 2).S0 = 3 ∧
      stackWeight Finset.univ (kkScheme 2).S1 = 4 ∧
      stackWeight Finset.univ (kkScheme 3).S0 = 7 ∧
      stackWeight Finset.univ (kkScheme 3).S1 = 8 := by
  decide

theorem degenerate_equalBasis_negative_witness :
    ∀ k ≤ 2, ∀ l h : ℕ, ¬ IsThresholdVisualScheme ⟨(twoNScheme 2).S0, (twoNScheme 2).S0⟩ k l h := by
  intro k hk l h hC
  have hw := hC.white_le Finset.univ (by simpa using hk)
  have hb := hC.black_ge Finset.univ (by simpa using hk)
  dsimp only at hw hb
  have hlt := hC.contrast_lt
  omega

end CslibFrontierTests.Crypto.VisualCrypto
