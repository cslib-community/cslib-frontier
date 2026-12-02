/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE
import Mathlib.Algebra.Field.ZMod

/-!
# Sakai–Kasahara identity-based encryption: checked instances

Non-vacuous concrete evaluations and exact finite-`PMF` marginal uniformity checks for
`Cslib.Crypto.SakaiKasaharaIBE` over prime order `ZMod 7` with multiplication as the bilinear
pairing:

1. **Positive prime-order regime (`ZMod 7`):** `DecidableEq` on `Ciphertext`, concrete `encrypt`
   output (`ct7 = ⟨5, 0⟩`), extracted key `extractKey 2 4 = 6`, exhaustive `decrypt`/`encrypt`
   completeness across all `(r, m)` at `(s = 2, id = 4)`, and exhaustive identity key uniqueness
   on `(s = 2, id = 4)`.
2. **Negative and degenerate boundaries:** forbidden identity `id = -2 = 5` (`u = 0` for all `r`,
   no key `sk : ZMod 7` decrypts or matches the pairing equation), wrong-identity failure,
   tampered `u`/`v` rejection, and `zeroPairing7` losing nondegeneracy and identity binding.
3. **Marginal uniformity non-vacuity on `ZMod 7`:** concrete `decide` check verifying the
   `Fintype.card` and nonzero key/pairing hypotheses of `map_encrypt_u_uniform` and
   `map_encrypt_v_uniform`.
-/

public section

namespace CslibFrontierTests.Crypto.SakaiKasaharaIBE

open Cslib.Crypto.SakaiKasaharaIBE

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Positive Prime-Order Regime (`ZMod 7`) -/

/-- Pairing parameters over `ZMod 7` with `g₁ = 1`, `g₂ = 3`, and multiplication as pairing. -/
@[expose] def skParams7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₁ := 1
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- Concrete ciphertext encrypting `m = 5` under master secret `2` to `id = 4` with `r = 3`. -/
@[expose] def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  skParams7.encrypt (skParams7.mpk 2) 4 3 5

private theorem extractKey7_eq (s id k : ZMod 7) (hk : (s + id) * k = 1) :
    skParams7.extractKey s id = k := by
  have hne : s + id ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hk
    exact absurd hk (by decide)
  have hinv : (s + id)⁻¹ = k :=
    mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hk])
  dsimp only [Params.extractKey, skParams7]
  rw [hinv, smul_eq_mul, mul_one]

/-- Concrete `encrypt` output (`DecidableEq` on `Ciphertext`), extracted key `6`, and decryption
across all `(r, m)` at `(s = 2, id = 4)`. -/
example :
    ct7 = ⟨5, 0⟩ ∧ ct7 ≠ ⟨5, 1⟩ ∧ skParams7.extractKey 2 4 = 6 ∧
      ∀ r m : ZMod 7,
        skParams7.decrypt (skParams7.extractKey 2 4)
          (skParams7.encrypt (skParams7.mpk 2) 4 r m) = m := by
  refine ⟨by decide, by decide, extractKey7_eq 2 4 6 (by decide), ?_⟩
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-- Exhaustive pairing characterization of `extractKey 2 4` on `ZMod 7`. -/
example :
    ∀ sk : ZMod 7,
      skParams7.pair sk (skParams7.mpk 2 + 4 • skParams7.g₂) =
          skParams7.pair skParams7.g₁ skParams7.g₂ ↔
        sk = skParams7.extractKey 2 4 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  decide

/-! ### 2. Negative and Degenerate Boundaries -/

/-- Forbidden identity `id = -2 = 5`: `ct.u` collapses to `0` for every `r`, no key `sk`
decrypts `r = 3` back to `5`, and no `sk` satisfies the identity pairing equation. -/
example :
    (∀ r : ZMod 7, (skParams7.encrypt (skParams7.mpk 2) 5 r 5).u = 0) ∧
      (∀ sk : ZMod 7, skParams7.decrypt sk (skParams7.encrypt (skParams7.mpk 2) 5 3 5) ≠ 5) ∧
      ¬ ∃ sk : ZMod 7,
          skParams7.pair sk (skParams7.mpk 2 + 5 • skParams7.g₂) =
            skParams7.pair skParams7.g₁ skParams7.g₂ := by
  decide

/-- Wrong-identity key failure for every valid key `id' ≠ 4` (`2 + id' ≠ 0`) and tampered
`u` / `v` rejection. -/
example :
    (∀ id' k' : ZMod 7, id' ≠ 4 → (2 + id') * k' = 1 →
        k' = skParams7.extractKey 2 id' ∧ skParams7.decrypt k' ct7 ≠ 5) ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨6, ct7.v⟩ ≠ 5 ∧
      skParams7.decrypt (skParams7.extractKey 2 4) ⟨ct7.u, 6⟩ ≠ 5 := by
  rw [extractKey7_eq 2 4 6 (by decide)]
  refine ⟨fun id' k' hne hk => ⟨(extractKey7_eq 2 id' k' hk).symm, ?_⟩,
    by decide, by decide⟩
  revert id' k' hne hk
  decide

/-- `skParams7` with the zero pairing. -/
private def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { skParams7 with pair := 0 }

/-- With the zero pairing, nondegeneracy at `g₂` fails and wrong identity `1 ≠ 4` still decrypts
the ciphertext for `id = 4` back to `5`. -/
example :
    ¬ (∀ u : ZMod 7, zeroPairing7.pair u zeroPairing7.g₂ = 0 → u = 0) ∧
      zeroPairing7.decrypt (zeroPairing7.extractKey 2 1)
        (zeroPairing7.encrypt (zeroPairing7.mpk 2) 4 3 5) = 5 := by
  decide

/-! ### 3. Marginal Uniformity Non-Vacuity on `ZMod 7` -/

/-- Non-vacuity check on `ZMod 7` discharging the cardinality and nonzero hypotheses of
`map_encrypt_u_uniform` and `map_encrypt_v_uniform`. -/
example :
    Fintype.card (ZMod 7) = 7 ∧
      skParams7.mpk 2 + 4 • skParams7.g₂ ≠ 0 ∧
      skParams7.pair skParams7.g₁ skParams7.g₂ ≠ 0 := by
  decide

end CslibFrontierTests.Crypto.SakaiKasaharaIBE
