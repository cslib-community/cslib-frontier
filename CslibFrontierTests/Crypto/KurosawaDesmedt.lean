/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.KurosawaDesmedt
public import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Kurosawa–Desmedt KEM: boundary checks on `ZMod 7`

Concrete `decide` boundary tests in `ZMod 7` (`PrimeFieldGroups.primeFields`, generator `1`,
second generator `u = 3`, tag function `t(a, b) = a + b`):

1. **KEM encapsulation/decapsulation boundary**: `(kdKEM primeFields d₇ tag₇).decaps` recovers
   the encapsulated key for every `r : ZMod 7`; distinct secret keys `sk₁ = (1, 2, 3, 4)` and
   `sk₂ = (4, 1, 3, 4)` sharing the same public key agree on the Diffie–Hellman ciphertext `(2, 6)`
   but disagree on the non-Diffie–Hellman ciphertext `(2, 4)`.
2. **Fiber bijection and `τ₂`-independence vs `τ₂`-dependence boundary**: `fiberKeyEquiv`
   round-trips on `sk₁`; on the challenge ciphertext `(2, 4)` with tag `6`, `decaps` is constant
   across all `τ₂ : ZMod 7`, whereas on the non-Diffie–Hellman query `(1, 4)` with distinct tag
   `5 ≠ 6`, `decaps` varies bijectively with `τ₂`.
3. **Tag-collision malleability boundary**: `(2, 5) = 2 • (1, 6)` collides on tag `0` with
   `(1, 6)` and doubles its decapsulated key, whereas `(2, 4) = 2 • (1, 2)` does not collide
   (`tag₇ 2 4 = 6 ≠ 3 = tag₇ 1 2`) and does not double the decapsulated key.
-/

public section

namespace CslibFrontierTests.Crypto.KurosawaDesmedt

open Cslib.Crypto Cslib.Crypto.KurosawaDesmedt CslibFrontierTests.Crypto.PrimeFieldGroups

/-- The prime `7` as group parameters. -/
abbrev d₇ : PrimeDesc := ⟨7, by decide⟩

/-- The tag function `t(a, b) = a + b`. -/
@[expose] def tag₇ (a b : ZMod 7) : ZMod 7 := a + b

/-- The secret key `(1, 2, 3, 4)`. -/
@[expose] def sk₁ : SecretKey primeFields d₇ := ⟨1, 2, 3, 4⟩

/-- The secret key `(4, 1, 3, 4)`, with the same public key as `sk₁` for `u = 3`. -/
@[expose] def sk₂ : SecretKey primeFields d₇ := ⟨4, 1, 3, 4⟩

/-- A ciphertext in `ZMod 7`. -/
@[expose] def ct (a b : ZMod 7) : Ciphertext primeFields d₇ := ⟨a, b⟩

/-! ### `kdKEM` round-trip and valid vs invalid ciphertexts -/

example :
    (∀ r : ZMod 7,
      (kdKEM primeFields d₇ tag₇).decaps sk₁ (encapsCt (publicKey sk₁ (3 : ZMod 7)) r) =
        some (encapsKey tag₇ (publicKey sk₁ (3 : ZMod 7)) r)) ∧
    publicKey sk₁ (3 : ZMod 7) = publicKey sk₂ (3 : ZMod 7) ∧
    (kdKEM primeFields d₇ tag₇).decaps sk₁ (ct 2 6) =
      (kdKEM primeFields d₇ tag₇).decaps sk₂ (ct 2 6) ∧
    (kdKEM primeFields d₇ tag₇).decaps sk₁ (ct 2 4) ≠
      (kdKEM primeFields d₇ tag₇).decaps sk₂ (ct 2 4) := by
  simp only [kdKEM]
  decide

/-! ### `fiberKeyEquiv` round-trip and `τ₂`-independence vs `τ₂`-dependence -/

example :
    (fiberKeyEquiv primeFields d₇ 3 6).symm sk₁ = ((0, 1), (5, 4)) ∧
    fiberKeyEquiv primeFields d₇ 3 6 ((0, 1), (5, 4)) = sk₁ ∧
    (∀ τ₂ : ZMod 7,
      decaps tag₇ (fiberKey (F := primeFields) (d := d₇) 3 6 0 1 5 τ₂) (ct 2 4) =
        decaps tag₇ sk₁ (ct 2 4)) ∧
    Function.Bijective (fun τ₂ : ZMod 7 =>
      decaps tag₇ (fiberKey (F := primeFields) (d := d₇) 3 6 0 1 5 τ₂) (ct 1 4)) := by
  decide

/-! ### Tag-collision vs non-collision boundary -/

example :
    tag₇ 2 5 = tag₇ 1 6 ∧
    decaps tag₇ sk₁ (ct 2 5) = 2 • decaps tag₇ sk₁ (ct 1 6) ∧
    tag₇ 2 4 ≠ tag₇ 1 2 ∧
    decaps tag₇ sk₁ (ct 2 4) ≠ 2 • decaps tag₇ sk₁ (ct 1 2) := by
  decide

end CslibFrontierTests.Crypto.KurosawaDesmedt
