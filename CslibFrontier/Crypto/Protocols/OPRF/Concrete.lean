/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman

/-!
# Concrete input hiding for the Diffie–Hellman OPRF receiver message

`CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman` shows that the receiver's message in Protocol
`OPRF2`, `maskedBlind g ρ τ h = ρ • h + τ • g` for a uniform `τ`, has the law of `τ • g` whatever
the hashed input `h` and the multiplier `ρ`. This module states that fact as a concrete
indistinguishability statement in the vocabulary of `Game.IndistinguishableWithin`: every
distinguisher of the sender's view, of any resource class, has advantage `0` between two inputs.

It also records why the mask is needed. In the unmasked message `ρ • h` of Protocol `OPRF1`, with
`ρ` a uniform unit, the zero element is sent to itself, so the test "is the message zero?"
distinguishes the input `0` from every other input with advantage `1`.

Both statements are information-theoretic: they use no computational assumption.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.maskedBlindGame`: a distinguisher run on the masked receiver
  message.
* `Cslib.Crypto.Protocols.OPRF.blindGame`: a distinguisher run on the unmasked receiver message.
* `Cslib.Crypto.Protocols.OPRF.zeroTest`: the distinguisher that tests whether the message is zero.

## Main results

* `Cslib.Crypto.Protocols.OPRF.maskedBlind_indistinguishableWithin`: the masked message hides the
  input with error `0`.
* `Cslib.Crypto.Protocols.OPRF.advantage_blindGame_zeroTest`: the zero test has advantage `1`
  against the unmasked message.

## References

The protocols are `OPRF1` and `OPRF2` of [BonehShoup2023], Section 11.6.3; the statements here
repackage `uniformOfFintype_bind_maskedBlind` and are otherwise original.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF

open Cslib Cslib.Probability
open scoped NNReal

variable {Resource : Type*} {G : ℕ → Type} [∀ κ, AddCommGroup (G κ)] {q : ℕ → ℕ}
  [∀ κ, NeZero (q κ)] [∀ κ, Module (ZMod (q κ)) (G κ)]

/-- The sender's view of the masked receiver message of `OPRF2` on hashed input `h κ`, judged by
the distinguisher `D κ`. -/
@[expose] noncomputable def maskedBlindGame (g : ∀ κ, G κ) (ρ : ∀ κ, (ZMod (q κ))ˣ)
    (h : ∀ κ, G κ) (D : ∀ κ, G κ → ProbComp Bool) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (q κ))).bind fun τ => (D κ (maskedBlind (g κ) (ρ κ) τ (h κ))).eval

/-- **Input hiding of the masked message, concretely.** When `g κ` generates `G κ`, the masked
receiver messages for any two hashed inputs and any two multipliers are indistinguishable with
error `0`, for every class of distinguishers. -/
theorem maskedBlind_indistinguishableWithin (g : ∀ κ, G κ)
    (hg : ∀ κ, Function.Surjective fun c : ZMod (q κ) => c • g κ)
    (ρ₀ ρ₁ : ∀ κ, (ZMod (q κ))ˣ) (h₀ h₁ : ∀ κ, G κ)
    (Within : ℕ → Resource → (∀ κ, G κ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (maskedBlindGame g ρ₀ h₀) (maskedBlindGame g ρ₁ h₁) Within
      (fun _ _ => 0) := fun κ _ D _ => le_of_eq (by
  have e₀ := uniformOfFintype_bind_maskedBlind (hg κ) (ρ₀ κ) (h₀ κ) fun v => (D κ v).eval
  have e₁ := uniformOfFintype_bind_maskedBlind (hg κ) (ρ₁ κ) (h₁ κ) fun v => (D κ v).eval
  rw [show maskedBlindGame g ρ₀ h₀ D κ = maskedBlindGame g ρ₁ h₁ D κ from e₀.trans e₁.symm]
  exact Game.advantage_self _)

/-- The sender's view of the unmasked receiver message `ρ • h κ` of `OPRF1`, for a uniform unit
`ρ`, judged by the distinguisher `D κ`. -/
@[expose] noncomputable def blindGame (h : ∀ κ, G κ) (D : ∀ κ, G κ → ProbComp Bool) (κ : ℕ) :
    Game :=
  (PMF.uniformOfFintype (ZMod (q κ))ˣ).bind fun ρ => (D κ (ρ • h κ)).eval

/-- The distinguisher that outputs `true` exactly on the zero element. -/
@[expose] def zeroTest [∀ κ, DecidableEq (G κ)] (κ : ℕ) (v : G κ) : ProbComp Bool :=
  pure (decide (v = 0))

/-- **The unmasked message leaks whether the input is zero.** Against the message `ρ • h` with a
uniform unit `ρ`, the zero test distinguishes the input `0` from any nonzero input with advantage
`1`: a unit multiple of `h` is zero exactly when `h` is. -/
theorem advantage_blindGame_zeroTest [∀ κ, DecidableEq (G κ)] (h : ∀ κ, G κ) (κ : ℕ)
    (hh : h κ ≠ 0) :
    Game.advantage (blindGame (q := q) (fun κ => (0 : G κ)) zeroTest κ)
      (blindGame (q := q) h zeroTest κ) = 1 := by
  have h₀ : blindGame (q := q) (fun κ => (0 : G κ)) zeroTest κ = PMF.pure true := by
    simp [blindGame, zeroTest]
  have h₁ : blindGame (q := q) h zeroTest κ = PMF.pure false := by
    simp [blindGame, zeroTest, Units.smul_def, hh]
  rw [h₀, h₁]
  simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.Protocols.OPRF
