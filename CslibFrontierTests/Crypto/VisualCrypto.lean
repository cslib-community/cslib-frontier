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

Concrete tests for `twoNScheme` (`(2, 2)` and `(2, 4)`), `kkScheme` (`(3, 3)` and `(4, 4)`),
permutation-invariant threshold decoding, `PMF` security on forbidden subsets, and negative
contrast/security witnesses:
1. `(2, 2)` scheme (`twoNScheme 2`, `m = 2`, `l = 1`, `h = 2`, relative contrast `1 / 2`) across
   row subsets and permutations, plus `(2, 4)` (`twoNScheme 4`, relative contrast `1 / 4`).
2. `(3, 3)` (`kkScheme 2`, `m = 4`, `l = 3`, `h = 4`) and `(4, 4)` (`kkScheme 3`, `m = 8`, `l = 7`,
   `h = 8`) Naor–Shamir schemes with threshold decoding and forbidden-subset `PMF` equality.
3. Negative witnesses: equal basis matrices (`S0 = S1`) cannot satisfy `IsThresholdVisualScheme`,
   and unpermuted `twoNScheme 2` shares leak the pixel bit from row `1` alone.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.VisualCrypto

open Cslib.Crypto.Protocols.SecretSharing.VisualCrypto

theorem twoTwo_witness :
    let C := twoNScheme 2
    let Q : Finset (Fin 2) := Finset.univ
    IsThresholdVisualScheme C 2 1 2 ∧
      stackWeight Q C.S0 = 1 ∧
      stackWeight Q C.S1 = 2 ∧
      ((2 - 1 : ℚ) / 2 = 1 / 2) ∧
      (∀ (b : Bool) (π : Equiv.Perm (Fin 2)),
        decide (2 ≤ stackWeight Q (permuteCols (if b then C.S1 else C.S0) π)) = b) ∧
      (C.shareDist false).map (fun M (u : ({0} : Finset (Fin 2))) => M u.val) =
        (C.shareDist true).map (fun M (u : ({0} : Finset (Fin 2))) => M u.val) := by
  have hC : IsThresholdVisualScheme (twoNScheme 2) 2 1 2 := twoNScheme_isThreshold (by decide)
  refine ⟨hC, by decide, by decide, by norm_num, fun b π => hC.thresholdDecode_eq (by decide) b π,
    hC.secure {0} (by decide)⟩

theorem twoFour_witness :
    let C := twoNScheme 4
    let Q : Finset (Fin 4) := {1, 3}
    IsThresholdVisualScheme C 2 1 2 ∧
      stackWeight Q C.S0 = 1 ∧
      stackWeight Q C.S1 = 2 ∧
      ((2 - 1 : ℚ) / 4 = 1 / 4) ∧
      (C.shareDist false).map (fun M (u : ({2} : Finset (Fin 4))) => M u.val) =
        (C.shareDist true).map (fun M (u : ({2} : Finset (Fin 4))) => M u.val) := by
  have hC : IsThresholdVisualScheme (twoNScheme 4) 2 1 2 := twoNScheme_isThreshold (by decide)
  refine ⟨hC, by decide, by decide, by norm_num, hC.secure {2} (by decide)⟩

theorem kkThreeThree_and_fourFour_witness :
    let C3 := kkScheme 2
    let C4 := kkScheme 3
    IsThresholdVisualScheme C3 3 3 4 ∧
      stackWeight Finset.univ C3.S0 = 3 ∧
      stackWeight Finset.univ C3.S1 = 4 ∧
      (∀ (b : Bool) (π : Equiv.Perm (Fin 4)),
        decide (4 ≤ stackWeight Finset.univ (permuteCols (if b then C3.S1 else C3.S0) π)) = b) ∧
      (C3.shareDist false).map (fun M (u : ({0, 2} : Finset (Fin 3))) => M u.val) =
        (C3.shareDist true).map (fun M (u : ({0, 2} : Finset (Fin 3))) => M u.val) ∧
      IsThresholdVisualScheme C4 4 7 8 ∧
      stackWeight Finset.univ C4.S0 = 7 ∧
      stackWeight Finset.univ C4.S1 = 8 ∧
      (C4.shareDist false).map (fun M (u : ({0, 1, 3} : Finset (Fin 4))) => M u.val) =
        (C4.shareDist true).map (fun M (u : ({0, 1, 3} : Finset (Fin 4))) => M u.val) := by
  have h3 : IsThresholdVisualScheme (kkScheme 2) 3 3 4 := kkScheme_isThreshold 2
  have h4 : IsThresholdVisualScheme (kkScheme 3) 4 7 8 := kkScheme_isThreshold 3
  refine ⟨h3, by decide, by decide, fun b π => h3.thresholdDecode_eq (by decide) b π,
    h3.secure {0, 2} (by decide), h4, by decide, by decide, h4.secure {0, 1, 3} (by decide)⟩

theorem degenerate_and_unpermuted_negative_witness :
    (∀ k ≤ 2, ∀ l h : ℕ, ¬ IsThresholdVisualScheme ⟨(twoNScheme 2).S0, (twoNScheme 2).S0⟩ k l h) ∧
      (twoNScheme 2).S0 1 0 ≠ (twoNScheme 2).S1 1 0 := by
  refine ⟨fun k hk l h hC => ?_, by decide⟩
  have hw := hC.white_le Finset.univ (by simpa using hk)
  have hb := hC.black_ge Finset.univ (by simpa using hk)
  dsimp only at hw hb
  have hlt := hC.contrast_lt
  omega

end CslibFrontierTests.Crypto.VisualCrypto
