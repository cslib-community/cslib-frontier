/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BlindSchnorr
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Game-level concrete security and refutations for Blind Schnorr signatures

This module packages the prime-order uniformity and parallel two-message blindness guarantees of
`Cslib.Crypto.Protocols.BlindSchnorr` at the game level
(`Cslib.Crypto.Game.IndistinguishableWithin`), together with non-vacuity refutations showing
necessity of both `g ≠ 0` and `Fintype.card G = q`:

1. **Game-level `ε = 0` parallel two-message blindness & single-session uniformity
   (`blindness_indistinguishableWithin`, `blindMap_indistinguishableWithin`,
   `blindChallenge_indistinguishableWithin`)**:
   Game-level `ε = 0` packaging of `blindnessAdvantage_eq_zero`, `map_blindMap_uniform`, and
   `map_blindChallenge_uniform` for any prime-order group family `[Fact (q n).Prime]`, generator
   `g n ≠ 0`, `Fintype.card (G n) = q n`, arbitrary challenge map `H`, arbitrary key `pk`, and
   arbitrary `{Resource, Within}` (no runtime or query bounds; computational / ROM unforgeability
   and key-extraction bounds are out of scope).
2. **Unified non-vacuity refutation when `g = 0` or `Fintype.card G ≠ q`
   (`not_blindness_indistinguishableWithin_of_proj`)**:
   Whenever an additive projection `proj : G →+ ZMod q` annihilates `g` (`proj g = 0`) and
   normalizes `pk` (`proj pk = 1`) — covering both degenerate `g = 0` over `ZMod q` and non-cyclic
   `G = ZMod q × ZMod q` (`|G| = q^2 ≠ q`) with `g = (1, 0), pk = (0, 1)` — the challenge map
   `cancelChallengeHash proj m₁` collapses `c'₀` deterministically to `0` (`m₀`) vs `1` (`m₁`),
   giving an explicit constant-time distinguisher achieving advantage `1` and refuting
   `Game.IndistinguishableWithin` for any error bound `< 1`.

## References

* T. Okamoto, *Provably Secure and Practical Identification Schemes and Corresponding Signature
  Schemes* (CRYPTO 1992); D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and
  Blind Signatures* ([PointchevalStern2000]; background reference; specific page locators not
  consulted).
-/

public section

namespace Cslib.Crypto.Protocols.BlindSchnorr

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Game-level `ε = 0` `{Resource, Within}` blindness packaging -/

/-- Family adversary for the parallel two-message Blind Schnorr experiment: a stateful
`BlindSigner` and a distinguisher on `BlindnessView` at each parameter `n`. -/
structure BlindnessAdversary
    (St₁ St₂ G : ℕ → Type) (q : ℕ → ℕ) where
  /-- Stateful parallel two-message signer at security parameter `n`. -/
  signer : ∀ n, BlindSigner (St₁ n) (St₂ n) (G n) (q n)
  /-- Distinguisher on the view and unblinded output pair at parameter `n`. -/
  distinguisher : ∀ n, BlindnessView (St₂ n) (G n) (q n) → PMF Bool

/-- Parallel two-message Blind Schnorr blindness experiment for challenge bit `b` against `A`. -/
@[expose] noncomputable def blindnessExp
    {St₁ St₂ G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)]
    (g : ∀ n, G n) (H : ∀ n, G n → M n → ZMod (q n)) (pk : ∀ n, G n)
    (m₀ m₁ : ∀ n, M n) (b : Bool)
    (A : BlindnessAdversary St₁ St₂ G q) (n : ℕ) : Game :=
  blindnessGame (g n) (H n) (pk n) (m₀ n) (m₁ n) (A.signer n) (A.distinguisher n) b

/-- Single-session joint `(R', c')` experiment for message `m` against distinguisher `D`. -/
@[expose] noncomputable def blindMapExp
    {G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    (g : ∀ n, G n) (H : ∀ n, G n → M n → ZMod (q n)) (pk R : ∀ n, G n)
    (m : ∀ n, M n) (D : ∀ n, BlindOutput (G n) (q n) → PMF Bool) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BlindFactor (q n))).map
    (blindMap (H n) (g n) (pk n) (R n) (m n))).bind (D n)

/-- Single-session marginal blinded-challenge `c'` experiment for message `m` against `D`. -/
@[expose] noncomputable def blindChallengeExp
    {G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    (g : ∀ n, G n) (H : ∀ n, G n → M n → ZMod (q n)) (pk R : ∀ n, G n)
    (m : ∀ n, M n) (D : ∀ n, ZMod (q n) → PMF Bool) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BlindFactor (q n))).map
    (blindChallenge (H n) (g n) (pk n) (R n) (m n))).bind (D n)

/-- Game-level `ε = 0` packaging of `blindnessAdvantage_eq_zero`: under `[Fact (q n).Prime]`,
`g n ≠ 0`, and `Fintype.card (G n) = q n`, `blindnessExp ... false` and `blindnessExp ... true`
have exact distinguishing advantage `0` under arbitrary `{Resource, Within}` (no computational/ROM
unforgeability or key extraction is claimed). -/
theorem blindness_indistinguishableWithin
    {St₁ St₂ G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ} {Resource : Type*}
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (hcard : ∀ n, Fintype.card (G n) = q n)
    (H : ∀ n, G n → M n → ZMod (q n)) (pk : ∀ n, G n) (m₀ m₁ : ∀ n, M n)
    (Within : ℕ → Resource → BlindnessAdversary St₁ St₂ G q → Prop) :
    Game.IndistinguishableWithin
      (blindnessExp g H pk m₀ m₁ false) (blindnessExp g H pk m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  exact le_of_eq (blindnessAdvantage_eq_zero (g n) (hg n) (hcard n) (H n) (pk n) (m₀ n) (m₁ n)
    (A.signer n) (A.distinguisher n))

/-- Game-level `ε = 0` packaging of `map_blindMap_uniform`: under the prime-order generator
assumptions, `blindMapExp ... m₀` and `blindMapExp ... m₁` have exact advantage `0` under
arbitrary `{Resource, Within}` (no computational/ROM unforgeability is claimed). -/
theorem blindMap_indistinguishableWithin
    {G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ} {Resource : Type*}
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, Fintype (G n)]
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (hcard : ∀ n, Fintype.card (G n) = q n)
    (H : ∀ n, G n → M n → ZMod (q n)) (pk R : ∀ n, G n) (m₀ m₁ : ∀ n, M n)
    (Within : ℕ → Resource → (∀ n, BlindOutput (G n) (q n) → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
      (blindMapExp g H pk R m₀) (blindMapExp g H pk R m₁) Within (fun _ _ => 0) := by
  intro n _ D _
  simp [blindMapExp, map_blindMap_uniform (hg n) (hcard n) (H n) (pk n) (R n) (m₀ n),
    map_blindMap_uniform (hg n) (hcard n) (H n) (pk n) (R n) (m₁ n)]

/-- Game-level `ε = 0` packaging of `map_blindChallenge_uniform`: under the prime-order generator
assumptions, `blindChallengeExp ... m₀` and `blindChallengeExp ... m₁` have exact advantage `0`
under arbitrary `{Resource, Within}` (no computational/ROM unforgeability is claimed). -/
theorem blindChallenge_indistinguishableWithin
    {G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ} {Resource : Type*}
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, Fintype (G n)]
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (hcard : ∀ n, Fintype.card (G n) = q n)
    (H : ∀ n, G n → M n → ZMod (q n)) (pk R : ∀ n, G n) (m₀ m₁ : ∀ n, M n)
    (Within : ℕ → Resource → (∀ n, ZMod (q n) → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
      (blindChallengeExp g H pk R m₀) (blindChallengeExp g H pk R m₁)
      Within (fun _ _ => 0) := by
  intro n _ D _
  simp [blindChallengeExp,
    map_blindChallenge_uniform (hg n) (hcard n) (H n) (pk n) (R n) (m₀ n),
    map_blindChallenge_uniform (hg n) (hcard n) (H n) (pk n) (R n) (m₁ n)]

/-! ### 2. Non-vacuity refutations for `g = 0` and `Fintype.card G ≠ q` -/

/-- Challenge hash cancelling a `proj : G →+ ZMod q` image and separating `m₁` from `m ≠ m₁`. -/
@[expose] def cancelChallengeHash {q : ℕ} {G M : Type*} [AddZeroClass G] [DecidableEq M]
    (proj : G →+ ZMod q) (m₁ : M) (R' : G) (m : M) : ZMod q :=
  (if m = m₁ then 1 else 0) - proj R'

/-- Trivial stateful signer emitting `R₀ = R₁ = 0` and responses `s'₀ = s'₁ = 0`, paired with a
distinguisher checking `v.c'₀ = 1`. -/
@[expose] noncomputable def challengeBitAdversary
    (G : ℕ → Type) (q : ℕ → ℕ) [∀ n, AddCommGroup (G n)] :
    BlindnessAdversary (fun _ => Unit) (fun _ => Unit) G q where
  signer _ :=
    { commit := PMF.pure ⟨(), 0, 0⟩
      respond _ _ _ := PMF.pure ⟨(), 0, 0⟩ }
  distinguisher _ v :=
    open scoped Classical in
    PMF.pure (decide (v.c'₀ = 1))

/-- **Unified non-vacuity refutation of `g ≠ 0` and `Fintype.card G = q`**: whenever at some `n₀`
an additive homomorphism `proj : G n₀ →+ ZMod (q n₀)` annihilates `g n₀` (`proj (g n₀) = 0`) and
fixes `pk n₀` (`∀ β : ZMod (q n₀), proj (β • pk n₀) = β`), `cancelChallengeHash proj (m₁ n₀)`
forces `v.c'₀` in `challengeBitAdversary` to equal `0` (`b = false`) vs `1` (`b = true`),
achieving exact advantage `1` whenever `(1 : ZMod (q n₀)) ≠ 0` and refuting
`Game.IndistinguishableWithin` for any bound `< 1`. -/
theorem not_blindness_indistinguishableWithin_of_proj
    {G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ} {Resource : Type*}
    [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, DecidableEq (M n)]
    (g pk : ∀ n, G n) (H : ∀ n, G n → M n → ZMod (q n))
    (m₀ m₁ : ∀ n, M n)
    {Within : ℕ → Resource → BlindnessAdversary (fun _ => Unit) (fun _ => Unit) G q → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (n₀ : ℕ) (r₀ : Resource) (proj : G n₀ →+ ZMod (q n₀))
    (hH : H n₀ = cancelChallengeHash proj (m₁ n₀))
    (hmsg : m₀ n₀ ≠ m₁ n₀) (hne1 : (1 : ZMod (q n₀)) ≠ 0)
    (hpg : ∀ α : ZMod (q n₀), proj (α • g n₀) = 0)
    (hppk : ∀ β : ZMod (q n₀), proj (β • pk n₀) = β)
    (hw : Within n₀ r₀ (challengeBitAdversary G q)) (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (blindnessExp g H pk m₀ m₁ false) (blindnessExp g H pk m₀ m₁ true) Within ε := by
  classical
  have hc0 : ∀ bf : BlindFactor (q n₀),
      blindChallenge (H n₀) (g n₀) (pk n₀) 0 (m₀ n₀) bf = 0 := by
    intro bf
    simp [blindChallenge, hH, cancelChallengeHash, blindNonce, hmsg, hpg, hppk]
  have hc1 : ∀ bf : BlindFactor (q n₀),
      blindChallenge (H n₀) (g n₀) (pk n₀) 0 (m₁ n₀) bf = 1 := by
    intro bf
    simp [blindChallenge, hH, cancelChallengeHash, blindNonce, hpg, hppk]
  have hfalse :
      blindnessExp g H pk m₀ m₁ false (challengeBitAdversary G q) n₀ = PMF.pure false := by
    simp only [blindnessExp, blindnessGame, blindnessView, challengeBitAdversary, pmf_norm,
      Bool.false_eq_true, ↓reduceIte, hc0, decide_eq_false hne1.symm, PMF.bind_const]
  have htrue : blindnessExp g H pk m₀ m₁ true (challengeBitAdversary G q) n₀ = PMF.pure true := by
    simp only [blindnessExp, blindnessGame, blindnessView, challengeBitAdversary, pmf_norm,
      ↓reduceIte, hc1, decide_true, PMF.bind_const]
  intro hsec
  have hle := hsec n₀ r₀ (challengeBitAdversary G q) hw
  rw [hfalse, htrue, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.BlindSchnorr
