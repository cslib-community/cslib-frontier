/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.KurosawaDesmedt
import CslibFrontierTests.Crypto.PrimeFieldGroups

set_option linter.privateModule false

/-!
# Kurosawa–Desmedt KEM: boundary checks on `ZMod 7`

Concrete `decide` and numeric boundary tests in `ZMod 7` (`PrimeFieldGroups.primeFields`, generator
`1`, second generator `u = 3`, tag function `t(a, b) = a + b`):

1. **KEM encapsulation/decapsulation boundary**: `(kdKEM primeFields d₇ tag₇).decaps` recovers
   the encapsulated key for every `r : ZMod 7`; distinct secret keys `sk₁ = (1, 2, 3, 4)` and
   `sk₂ = (4, 1, 3, 4)` sharing the same public key agree on the Diffie–Hellman ciphertext `(2, 6)`
   but disagree on the non-Diffie–Hellman ciphertext `(2, 4)`.
2. **Fiber key coordinates and `τ₂`-independence vs `τ₂`-dependence boundary**: `fiberKey` with
   `(δ₁, δ₂, ξ, τ₂) = (0, 1, 5, 4)` reproduces `sk₁` and preserves `publicKey`; on the challenge
   ciphertext `(2, 4)` with tag `6`, `decaps` is constant across all `τ₂ : ZMod 7`, whereas on
   the non-Diffie–Hellman query `(1, 4)` with distinct tag `5 ≠ 6`, `decaps` varies bijectively
   with `τ₂`.
3. **Tag-collision malleability and multi-query `universal₂` boundary**: `(2, 5) = 2 • (1, 6)`
   collides on tag `0` with `(1, 6)` and doubles its decapsulated key, whereas `(2, 4) = 2 • (1, 2)`
   does not collide (`tag₇ 2 4 = 6 ≠ 3 = tag₇ 1 2`) and does not double the decapsulated key;
   a `1`-query invalid-ciphertext adversary `singleInvalidAdv` satisfies `Admissible tag₇ 1` with
   `kdInvalidQueryGame` success probability strictly below `1`.
-/

namespace CslibFrontierTests.Crypto.KurosawaDesmedt

open Cslib Cslib.Crypto Cslib.Crypto.KurosawaDesmedt CslibFrontierTests.Crypto.PrimeFieldGroups

/-- The prime `7` as group parameters. -/
private abbrev d₇ : PrimeDesc := ⟨7, by decide⟩

/-- The tag function `t(a, b) = a + b`. -/
private def tag₇ (a b : ZMod 7) : ZMod 7 := a + b

/-- The secret key `(1, 2, 3, 4)`. -/
private def sk₁ : SecretKey primeFields d₇ := ⟨1, 2, 3, 4⟩

/-- The secret key `(4, 1, 3, 4)`, with the same public key as `sk₁` for `u = 3`. -/
private def sk₂ : SecretKey primeFields d₇ := ⟨4, 1, 3, 4⟩

/-- A ciphertext in `ZMod 7`. -/
private def ct (a b : ZMod 7) : Ciphertext primeFields d₇ := ⟨a, b⟩

/-- A `1`-query adversary targeting `(1, 4)` whenever `pk.u = 3` and empty otherwise. -/
private noncomputable def singleInvalidAdv :
    KDInvalidQueryAdversary primeFields d₇ Unit where
  chooseChallenge _ := pure (ct 2 4, ())
  guess _ pk ctStar _ :=
    if pk.u = 3 ∧ tag₇ ctStar.u₁ ctStar.u₂ = 6 then pure [(ct 1 4, 0)] else pure []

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

/-! ### `fiberKey` representation and `τ₂`-independence vs `τ₂`-dependence -/

example :
    fiberKey (F := primeFields) (d := d₇) 3 6 0 1 5 4 = sk₁ ∧
    publicKey (fiberKey (F := primeFields) (d := d₇) 3 6 0 1 5 4) (3 : ZMod 7) =
      publicKey sk₁ (3 : ZMod 7) ∧
    (∀ τ₂ : ZMod 7,
      decaps tag₇ (fiberKey (F := primeFields) (d := d₇) 3 6 0 1 5 τ₂) (ct 2 4) =
        decaps tag₇ sk₁ (ct 2 4)) ∧
    Function.Bijective (fun τ₂ : ZMod 7 =>
      decaps tag₇ (fiberKey (F := primeFields) (d := d₇) 3 6 0 1 5 τ₂) (ct 1 4)) := by
  decide

/-! ### Tag-collision boundary and `1`-query invalid-ciphertext bound -/

example :
    tag₇ 2 5 = tag₇ 1 6 ∧
    decaps tag₇ sk₁ (ct 2 5) = 2 • decaps tag₇ sk₁ (ct 1 6) ∧
    tag₇ 2 4 ≠ tag₇ 1 2 ∧
    decaps tag₇ sk₁ (ct 2 4) ≠ 2 • decaps tag₇ sk₁ (ct 1 2) := by
  decide

example : Game.succProbability (kdInvalidQueryGame primeFields d₇ tag₇ singleInvalidAdv) < 1 := by
  have hadm : singleInvalidAdv.Admissible tag₇ 1 := by
    intro _ pk ctStar _ queries hq
    dsimp only [singleInvalidAdv] at hq
    split_ifs at hq with h
    · rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      refine ⟨le_rfl, fun q hqmem => ?_⟩
      simp only [List.mem_singleton] at hqmem
      subst hqmem
      refine ⟨?_, ?_⟩
      · intro hdh
        rcases hdh with ⟨α, hα₁, hα₂⟩
        have hu₁ : (ct 1 4).u₁ = (1 : ZMod 7) := rfl
        have hu₂ : (ct 1 4).u₂ = (4 : ZMod 7) := rfl
        have hgen : primeFields.generator d₇ = (1 : ZMod 7) := rfl
        have h1 : (1 : ZMod 7) = α := by simpa [hu₁, hgen] using hα₁
        have h2 : (4 : ZMod 7) = α * 3 := by simpa [hu₂, h.1] using hα₂
        rw [← h1] at h2
        exact absurd h2 (by decide)
      · rw [h.2]; decide
    · rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨Nat.zero_le 1, fun _ hmem => (List.not_mem_nil hmem).elim⟩
  have hle := succProbability_kdInvalidQueryGame_le tag₇ singleInvalidAdv hadm
  have hord : primeFields.order d₇ = 7 := rfl
  rw [hord] at hle
  exact lt_of_le_of_lt hle (by norm_num)

end CslibFrontierTests.Crypto.KurosawaDesmedt
