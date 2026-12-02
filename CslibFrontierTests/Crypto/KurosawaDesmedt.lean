/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.KurosawaDesmedt
public import CslibFrontierTests.Crypto.PrimeFieldGroups
public import CslibFrontier.Probability.PMF

/-!
# Kurosawa–Desmedt KEM: checked instances

Concrete runs in the group `ZMod 7` of the shared fixture `PrimeFieldGroups.primeFields`
(generator `1`), with second generator `u = 3` (`α = 3`) and the tag function `t(a, b) = a + b`:

1. **Correctness**: for the secret key `(1, 2, 3, 4)`, decapsulation recovers the encapsulated key
   for every randomness `r`.
2. **Valid versus invalid ciphertexts**: the secret keys `(1, 2, 3, 4)` and `(4, 1, 3, 4)` have the
   same public key; they agree on the Diffie–Hellman ciphertext `(2, 6)` but not on the
   non-Diffie–Hellman ciphertext `(2, 4)`.
3. **Smoothness and the $\text{universal}_2$ property**: in fiber coordinates, the key of the
   non-Diffie–Hellman challenge `(2, 4)` runs through all of `ZMod 7` as `ξ` varies, and the key of
   the non-Diffie–Hellman query `(1, 4)` (tag `5 ≠ 6`) runs through all of `ZMod 7` as `τ₂` varies
   with the challenge key fixed, so it hits any target with probability `1 / 7`.
4. **Tag collision**: `(2, 5) = 2 • (1, 6)` has the same tag `0` as `(1, 6)`, and its key is twice
   the key of `(1, 6)`.
-/

public section

namespace CslibFrontierTests.Crypto.KurosawaDesmedt

open Cslib.Crypto Cslib.Crypto.KurosawaDesmedt CslibFrontierTests.Crypto.PrimeFieldGroups
open Cslib.Probability

/-- The prime `7` as group parameters. -/
abbrev d₇ : PrimeDesc := ⟨7, by decide⟩

/-- The tag function `t(a, b) = a + b`. -/
@[expose] def tag₇ (a b : ZMod 7) : ZMod 7 := a + b

/-- The secret key `(1, 2, 3, 4)`. -/
@[expose] def sk₁ : SecretKey primeFields d₇ := ⟨1, 2, 3, 4⟩

/-- The secret key `(4, 1, 3, 4)`, with the same public key as `sk₁` for `u = 3`. -/
@[expose] def sk₂ : SecretKey primeFields d₇ := ⟨4, 1, 3, 4⟩

/-- A ciphertext of `ZMod 7`. -/
@[expose] def ct (a b : ZMod 7) : Ciphertext primeFields d₇ := ⟨a, b⟩

/-! ### Correctness and valid versus invalid ciphertexts -/

example : ∀ r : ZMod 7,
    decaps tag₇ sk₁ (encapsCt (publicKey sk₁ (3 : ZMod 7)) r) =
      encapsKey tag₇ (publicKey sk₁ (3 : ZMod 7)) r := by
  decide

example :
    (publicKey sk₁ (3 : ZMod 7)).c = (publicKey sk₂ (3 : ZMod 7)).c ∧
      (publicKey sk₁ (3 : ZMod 7)).e = (publicKey sk₂ (3 : ZMod 7)).e ∧
      decaps tag₇ sk₁ (ct 2 6) = decaps tag₇ sk₂ (ct 2 6) ∧
      decaps tag₇ sk₁ (ct 2 4) ≠ decaps tag₇ sk₂ (ct 2 4) := by
  decide

/-! ### Smoothness and the universal₂ property -/

-- In fiber coordinates `(δ₁, δ₂, τ₂) = (1, 2, 3)`, the challenge key runs through `ZMod 7` as `ξ`
-- varies; with `ξ = 5` also fixed, the key of the query `(1, 4)` runs through `ZMod 7` as `τ₂`
-- varies.
example :
    Function.Bijective (fun ξ : ZMod 7 =>
        decaps tag₇ (fiberKey (F := primeFields) (d := d₇) 3 6 1 2 ξ 3) (ct 2 4)) ∧
      Function.Bijective (fun τ₂ : ZMod 7 =>
        decaps tag₇ (fiberKey (F := primeFields) (d := d₇) 3 6 1 2 5 τ₂) (ct 1 4)) := by
  decide

/-- The key of the query `(1, 4)` hits any target with probability `1 / 7`, given the public key
and the key of the challenge `(2, 4)` (fiber coordinates `δ₁, δ₂, ξ`): the side conditions of
`decaps_fiberKey_query_apply_of_ne` (non-Diffie–Hellman query, distinct tags) hold. -/
theorem query_apply_eq (δ₁ δ₂ ξ z : ZMod 7) :
    ((PMF.uniformOfFintype (ZMod 7)).map fun τ₂ =>
      decaps tag₇ (fiberKey (F := primeFields) (d := d₇) 3 6 δ₁ δ₂ ξ τ₂)
        ⟨(1 : ZMod 7) • (1 : ZMod 7), (4 : ZMod 7) • (1 : ZMod 7)⟩) z = (7 : ENNReal)⁻¹ := by
  have hγ : (4 : ZMod 7) ≠ 3 * 1 := by decide
  have hρ : tag₇ ((1 : ZMod 7) • (1 : ZMod 7)) ((4 : ZMod 7) • (1 : ZMod 7)) ≠ 6 := by decide
  exact decaps_fiberKey_query_apply_of_ne (F := primeFields) (d := d₇) tag₇ hγ hρ δ₁ δ₂ ξ z

/-! ### Tag collision -/

example :
    tag₇ 2 5 = tag₇ 1 6 ∧
      decaps tag₇ sk₁ (ct 2 5) = 2 • decaps tag₇ sk₁ (ct 1 6) ∧
      decaps tag₇ sk₂ (ct 2 5) = 2 • decaps tag₇ sk₂ (ct 1 6) := by
  decide

end CslibFrontierTests.Crypto.KurosawaDesmedt
