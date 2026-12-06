/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.ChaumBlindRSA
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Support

/-!
# Game-level concrete security and attacks for Chaum RSA blind signatures

This module packages the algebraic and information-theoretic guarantees of
`Cslib.Crypto.Protocols.ChaumBlindRSA` at the game level
(`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`), together with
concrete non-vacuity and attack refutations:

1. **Game-level `ε = 0` two-message blindness (`blindness_indistinguishableWithin`)**:
   Game-level `ε = 0` packaging of `blindnessAdvantage_eq_zero` under
   `ValidKey (G := G n) (e n) (d n)`, holding for every adversary family under arbitrary
   `{Resource, Within}` (no runtime or query bounds). Computational / random-oracle-model
   unforgeability and key-extraction bounds are out of scope.
2. **Non-coprime blindness refutation (`advantage_blindDist_eq_one_of_disjoint`)**:
   Whenever some parameter `n₀` has a non-surjective exponent causing `blind (e n₀) (m₀ n₀)` and
   `blind (e n₀) (m₁ n₀)` to have disjoint images (for example non-coprime `e = 2` on `(ZMod 7)ˣ`),
   `blindImageDist e m₁` achieves exact distinguishing advantage `1` on `blindDistExp`, refuting
   `Game.IndistinguishableWithin` via `Game.IndistinguishableWithin.not_of_lt` for `< 1`.
3. **Textbook homomorphic one-more unforgeability attack
   (`succProbability_oneMoreGame_homomorphic_eq_one`, `not_oneMore_succWithin_of_two_queries`)**:
   In the query-logged one-more game `oneMoreGame` (`ProbOracleComp.runLog` against `blindSign d`,
   requiring `log.length < claims.length` and `Nodup` messages), querying `m₁` and `m₂`
   (`2` queries, `m₁ ≠ m₂`, `m₁ ≠ 1`, `m₂ ≠ 1`) and multiplying their signatures via `verify_mul`
   produces `3` distinct valid signatures (`SignedMessage`) with probability `1`, refuting
   `Game.SuccWithin` for every `ε n q < 1` at `2 ≤ q` and illustrating why textbook unhashed
   Chaum RSA requires hashing (FDH/ROM) for one-more unforgeability ([PointchevalStern2000]).

## Main definitions

* `Cslib.Crypto.Protocols.ChaumBlindRSA.BlindnessAdversary`: family adversary for two-message
  Chaum RSA blindness.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.blindDistExp`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.blindnessExp`: single-message blinded-distribution and
  two-message blindness game families.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.blindImageDist`: deterministic image-membership
  distinguisher.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.oneMoreSpec`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.SignedMessage`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.oneMoreAccept`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.oneMoreGame`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.homomorphicOneMoreAdversary`: query-logged Chaum RSA
  one-more forgery experiment and `2`-query multiplicative-homomorphism attacker.

## Main results

* `Cslib.Crypto.Protocols.ChaumBlindRSA.blindness_indistinguishableWithin`: `ε = 0` game-level
  two-message blindness under `ValidKey`.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.advantage_blindDist_eq_one_of_disjoint`: exact `= 1`
  disjoint-image blindness advantage for non-coprime exponents.
* `Cslib.Crypto.Protocols.ChaumBlindRSA.withinQueries_homomorphicOneMoreAdversary`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.succProbability_oneMoreGame_homomorphic_eq_one`,
  `Cslib.Crypto.Protocols.ChaumBlindRSA.not_oneMore_succWithin_of_two_queries`: query bound, exact
  `= 1` attack probability, and `Game.SuccWithin` refutation at budget `2 ≤ q`.

## References

* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000] (background reference; specific page locators not consulted).
-/

public section

namespace Cslib.Crypto.Protocols.ChaumBlindRSA

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Game-level `ε = 0` `{Resource, Within}` blindness packaging -/

/-- Family adversary for the two-message Chaum RSA blindness experiment: at each security parameter
`n`, a stateful malicious signer `signer n` and a distinguisher `distinguisher n` seeing
`BlindnessView (St n) (G n)`. -/
structure BlindnessAdversary (St : ℕ → Type*) (G : ℕ → Type*) where
  /-- Stateful round-1/2 malicious signer at security parameter `n`. -/
  signer : ∀ n, G n × G n → PMF (St n × G n × G n)
  /-- Distinguisher on the resulting view and unblinded output at parameter `n`. -/
  distinguisher : ∀ n, BlindnessView (St n) (G n) → PMF Bool

/-- Single-message blinded-distribution experiment against distinguisher family `D`. -/
@[expose] noncomputable def blindDistExp {G : ℕ → Type*}
    [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    (e : ℕ → ℕ) (m : ∀ n, G n) (D : ∀ n, G n → PMF Bool) (n : ℕ) : Game :=
  (blindDist (e n) (m n)).bind (D n)

/-- Two-message Chaum RSA blindness experiment for challenge bit `b` against `A`. -/
@[expose] noncomputable def blindnessExp {St G : ℕ → Type*}
    [∀ n, DecidableEq (G n)] [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    (e : ℕ → ℕ) (m₀ m₁ : ∀ n, G n) (b : Bool) (A : BlindnessAdversary St G) (n : ℕ) : Game :=
  (blindnessView (e n) (A.signer n) (m₀ n) (m₁ n) b).bind (A.distinguisher n)

/-- Game-level `ε = 0` packaging of `blindnessAdvantage_eq_zero`: whenever
`ValidKey (G := G n) (e n) (d n)` for every `n`, `blindnessExp e m₀ m₁ false` and
`blindnessExp e m₀ m₁ true` have exact advantage `0` under arbitrary `{Resource, Within}` (no
computational/ROM unforgeability or key extraction is claimed). -/
theorem blindness_indistinguishableWithin {St G : ℕ → Type*} {Resource : Type*}
    [∀ n, DecidableEq (G n)] [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    (e d : ℕ → ℕ) (m₀ m₁ : ∀ n, G n)
    (hkey : ∀ n, ValidKey (G := G n) (e n) (d n))
    (Within : ℕ → Resource → BlindnessAdversary St G → Prop) :
    Game.IndistinguishableWithin (blindnessExp e m₀ m₁ false) (blindnessExp e m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  exact le_of_eq
    (blindnessAdvantage_eq_zero (hkey n) (A.signer n) (m₀ n) (m₁ n) (A.distinguisher n))

/-! ### 2. Non-coprime exponent blindness refutation -/

/-- Deterministic distinguisher returning `true` iff `y` lies in the `r ↦ blind e m₁ r` image. -/
@[expose] noncomputable def blindImageDist {G : ℕ → Type*} [∀ n, CommGroup (G n)]
    (e : ℕ → ℕ) (m₁ : ∀ n, G n) : ∀ n, G n → PMF Bool :=
  fun n y =>
    open scoped Classical in
    PMF.pure (decide (∃ r : G n, blind (e n) (m₁ n) r = y))

/-- **Exact `= 1` non-coprime blindness break**: whenever at parameter `n₀`,
`blind (e n₀) (m₀ n₀)` and `blind (e n₀) (m₁ n₀)` have disjoint images (so `e n₀` necessarily
fails coprimality with `|G n₀|`), `blindImageDist e m₁` achieves exact advantage `1` on
`blindDistExp`. Callers derive `¬ Game.IndistinguishableWithin ...` via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_blindDist_eq_one_of_disjoint
    {G : ℕ → Type*} [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    (e : ℕ → ℕ) (m₀ m₁ : ∀ n, G n) (n₀ : ℕ)
    (hdisj : ∀ r r' : G n₀, blind (e n₀) (m₀ n₀) r ≠ blind (e n₀) (m₁ n₀) r') :
    Game.advantage
      (blindDistExp e m₀ (blindImageDist e m₁) n₀)
      (blindDistExp e m₁ (blindImageDist e m₁) n₀) = 1 := by
  classical
  have h0 : blindDistExp e m₀ (blindImageDist e m₁) n₀ = PMF.pure false := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
    simp only [blindDist, PMF.support_map, Set.mem_image] at hx
    rcases hx with ⟨r, -, rfl⟩
    have hne : ¬ ∃ r' : G n₀, blind (e n₀) (m₁ n₀) r' = blind (e n₀) (m₀ n₀) r := by
      rintro ⟨r', hr'⟩
      exact hdisj r r' hr'.symm
    simp [blindImageDist, hne]
  have h1 : blindDistExp e m₁ (blindImageDist e m₁) n₀ = PMF.pure true := by
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => ?_
    simp only [blindDist, PMF.support_map, Set.mem_image] at hx
    rcases hx with ⟨r, -, rfl⟩
    have hex : ∃ r' : G n₀, blind (e n₀) (m₁ n₀) r' = blind (e n₀) (m₁ n₀) r := ⟨r, rfl⟩
    simp [blindImageDist, hex]
  rw [h0, h1, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply]
  simp

/-! ### 3. Unhashed textbook one-more (2-to-3) homomorphic forgery refutation -/

/-- Single-query oracle specification for a blind-signing oracle returning `blindSign d m'`. -/
abbrev oneMoreSpec (G : Type) : G → Type := fun _ => G

/-- A candidate `(msg, sig)` message-signature pair returned in the one-more forgery game. -/
@[ext] structure SignedMessage (G : Type) where
  /-- The claimed message. -/
  msg : G
  /-- The candidate RSA signature on `msg`. -/
  sig : G

/-- Query-logged acceptance predicate for the Chaum blind RSA one-more forgery game: the adversary
must log strictly fewer signing queries than distinct valid `(msg, sig)` pairs it outputs. -/
@[expose] def oneMoreAccept {G : Type} [CommGroup G] [DecidableEq G] (e : ℕ)
    (claims : List (SignedMessage G)) (log : List (G × G)) : Bool :=
  decide (log.length < claims.length ∧ (claims.map SignedMessage.msg).Nodup) &&
    claims.all (fun claim => verifyBool e claim.msg claim.sig)

/-- Query-enforced one-more forgery game over `oneMoreSpec G`: runs `adversary n []` via
`ProbOracleComp.runLog` against the deterministic signing oracle `fun m' => pure (blindSign d m')`
and accepts iff `oneMoreAccept` holds. -/
@[expose] noncomputable def oneMoreGame {G : Type} [CommGroup G] [DecidableEq G]
    (e d : ℕ)
    (adversary : ℕ → List Bool → ProbOracleComp (oneMoreSpec G) (List (SignedMessage G)))
    (n : ℕ) : Game :=
  ProbComp.eval do
    let res ← (adversary n []).runLog (fun m' => pure (blindSign d m'))
    return oneMoreAccept e res.1 res.2

/-- Concrete `2`-query adversary exploiting `verify_mul`: queries `blindSign d` on `m₁` and `m₂`
and outputs signed pairs for `m₁`, `m₂`, and `m₁ * m₂`. -/
@[expose] def homomorphicOneMoreAdversary {G : Type} [CommGroup G] (m₁ m₂ : G) :
    ℕ → List Bool → ProbOracleComp (oneMoreSpec G) (List (SignedMessage G)) :=
  fun _ _ => do
    let s₁ ← ProbOracleComp.query (spec := oneMoreSpec G) m₁
    let s₂ ← ProbOracleComp.query (spec := oneMoreSpec G) m₂
    pure [⟨m₁, s₁⟩, ⟨m₂, s₂⟩, ⟨m₁ * m₂, s₁ * s₂⟩]

/-- `homomorphicOneMoreAdversary m₁ m₂` makes at most `q` queries whenever `2 ≤ q`. -/
theorem withinQueries_homomorphicOneMoreAdversary {G : Type} [CommGroup G]
    (m₁ m₂ : G) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (homomorphicOneMoreAdversary m₁ m₂) := by
  have hb : (homomorphicOneMoreAdversary m₁ m₂ n []).IsQueryBounded 2 := by
    change OracleComp.IsCostBounded _ (homomorphicOneMoreAdversary m₁ m₂ n []) (1 + (1 + 0))
    refine (ProbOracleComp.IsQueryBounded.query m₁).bind fun s₁ => ?_
    refine (ProbOracleComp.IsQueryBounded.query m₂).bind fun s₂ => ?_
    exact OracleComp.IsCostBounded.pure
      ([⟨m₁, s₁⟩, ⟨m₂, s₂⟩, ⟨m₁ * m₂, s₁ * s₂⟩] : List (SignedMessage G)) 0
  exact hb.mono hq

/-- **Exact `= 1` 2-query homomorphic forgery on `oneMoreGame`**: under `ValidKey e d`, for any
non-identity distinct messages `m₁ ≠ m₂`, `m₁ ≠ 1`, `m₂ ≠ 1`, `homomorphicOneMoreAdversary m₁ m₂`
logs `2` queries and wins `oneMoreGame` with `3` distinct valid pairs (`succProbability = 1`).
-/
theorem succProbability_oneMoreGame_homomorphic_eq_one {G : Type} [CommGroup G] [DecidableEq G]
    {e d : ℕ} (hkey : ValidKey (G := G) e d) {m₁ m₂ : G}
    (h₁₂ : m₁ ≠ m₂) (hm₁ : m₁ ≠ 1) (hm₂ : m₂ ≠ 1) (n : ℕ) :
    Game.succProbability (oneMoreGame e d (homomorphicOneMoreAdversary m₁ m₂) n) = 1 := by
  have hv₁ : verifyBool e m₁ (blindSign d m₁) = true := by
    rw [verifyBool_eq_true_iff (G := G), verify, blindSign, ← pow_mul, mul_comm]
    exact hkey m₁
  have hv₂ : verifyBool e m₂ (blindSign d m₂) = true := by
    rw [verifyBool_eq_true_iff (G := G), verify, blindSign, ← pow_mul, mul_comm]
    exact hkey m₂
  have hv₃ : verifyBool e (m₁ * m₂) (blindSign d m₁ * blindSign d m₂) = true :=
    (verifyBool_eq_true_iff (G := G) _ _ _).mpr (verify_mul
      ((verifyBool_eq_true_iff (G := G) _ _ _).mp hv₁)
      ((verifyBool_eq_true_iff (G := G) _ _ _).mp hv₂))
  have h₁₃ : m₁ ≠ m₁ * m₂ := fun h => hm₂ (mul_left_cancel ((mul_one m₁).trans h)).symm
  have h₂₃ : m₂ ≠ m₁ * m₂ := fun h => hm₁ (mul_right_cancel ((one_mul m₂).trans h)).symm
  have hgame : oneMoreGame e d (homomorphicOneMoreAdversary m₁ m₂) n = PMF.pure true := by
    simp only [oneMoreGame, homomorphicOneMoreAdversary, ProbOracleComp.runLog,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure, map_pure]
    simp [StateT.run, oneMoreAccept, hv₁, hv₂, hv₃, h₁₂, h₁₃, h₂₃]
  simp [Game.succProbability, hgame]

/-- **Textbook unhashed Chaum blind RSA 1-more forgery refutation**: under `ValidKey e d`, for any
`m₁ ≠ m₂` with `m₁ ≠ 1` and `m₂ ≠ 1`, `homomorphicOneMoreAdversary m₁ m₂` is a `2`-query
adversary refuting `Game.SuccWithin (oneMoreGame e d) Game.WithinQueries ε` whenever `2 ≤ q` and
`ε n q < 1`. -/
theorem not_oneMore_succWithin_of_two_queries {G : Type} [CommGroup G] [DecidableEq G]
    {e d : ℕ} (hkey : ValidKey (G := G) e d) {m₁ m₂ : G}
    (h₁₂ : m₁ ≠ m₂) (hm₁ : m₁ ≠ 1) (hm₂ : m₂ ≠ 1)
    {ε : ℕ → ℕ → ℝ≥0} (n q : ℕ) (hq : 2 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin (oneMoreGame (G := G) e d) Game.WithinQueries ε := by
  intro hsec
  have hle := hsec n q (homomorphicOneMoreAdversary m₁ m₂)
    (withinQueries_homomorphicOneMoreAdversary m₁ m₂ hq)
  rw [succProbability_oneMoreGame_homomorphic_eq_one hkey h₁₂ hm₁ hm₂ n] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.ChaumBlindRSA
