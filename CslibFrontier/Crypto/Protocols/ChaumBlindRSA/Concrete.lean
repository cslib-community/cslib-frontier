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
import CslibFrontier.Probability.PMF.Uniform

/-!
# Game-level concrete security and attacks for Chaum RSA blind signatures

This module packages the algebraic and information-theoretic guarantees of
`Cslib.Crypto.Protocols.ChaumBlindRSA` at the game level
(`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`), together with
concrete non-vacuity and attack refutations:

1. **Game-level `ε = 0` single-message and two-message blindness
   (`blindDist_indistinguishableWithin`, `blindness_indistinguishableWithin`)**:
   Game-level `ε = 0` packaging of `blindDist_eq_uniform` and `blindnessAdvantage_eq_zero` under
   `Nat.Coprime (e n) (Fintype.card (G n))` or `ValidKey (G := G n) (e n) (d n)`, holding for every
   distinguisher/adversary family under arbitrary `{Resource, Within}` (no runtime or query bounds).
   Computational / random-oracle-model unforgeability and key-extraction bounds are out of scope.
2. **Non-coprime blindness refutation (`not_blindDist_indistinguishableWithin_of_disjoint`)**:
   Whenever some parameter `n` has a non-surjective exponent causing `blind (e n) (m₀ n)` and
   `blind (e n) (m₁ n)` to have disjoint images (for example non-coprime `e = 2` on `(ZMod 7)ˣ`), a
   single-sample distinguisher achieves advantage `1`, refuting `Game.IndistinguishableWithin` for
   every bound `< 1`.
3. **Textbook homomorphic one-more unforgeability attack
   (`not_oneMore_succWithin_of_two_queries`)**:
   Over an explicit `blindSign` oracle (`oneMoreSpec G`), querying `m₁` and `m₂` (`2` queries)
   and multiplying their signatures via `verify_mul` produces `3` pairwise-distinct valid
   signatures with probability `1`, refuting `Game.SuccWithin` for every `ε n q < 1` at `2 ≤ q`
   and illustrating why textbook unhashed Chaum RSA requires hashing (FDH/ROM) for one-more
   unforgeability ([PointchevalStern2000]).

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

/-- Game-level `ε = 0` packaging of `blindDist_eq_uniform`: whenever
`Nat.Coprime (e n) (Fintype.card (G n))` for every `n`, `blindDistExp e m₀` and `blindDistExp e m₁`
have exact distinguishing advantage `0` under arbitrary `{Resource, Within}` (no computational/ROM
unforgeability is claimed). -/
theorem blindDist_indistinguishableWithin {G : ℕ → Type*} {Resource : Type*}
    [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    (e : ℕ → ℕ) (m₀ m₁ : ∀ n, G n)
    (he : ∀ n, Nat.Coprime (e n) (Fintype.card (G n)))
    (Within : ℕ → Resource → (∀ n, G n → PMF Bool) → Prop) :
    Game.IndistinguishableWithin (blindDistExp e m₀) (blindDistExp e m₁)
      Within (fun _ _ => 0) := by
  intro n _ D _
  simp [blindDistExp, blindDist_eq_uniform (he n) (m₀ n),
    blindDist_eq_uniform (he n) (m₁ n)]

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
@[expose] noncomputable def blindImageDist {G : ℕ → Type*}
    [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    (e : ℕ → ℕ) (m₁ : ∀ n, G n) : ∀ n, G n → PMF Bool :=
  fun n y =>
    open scoped Classical in
    PMF.pure (decide (∃ r : G n, blind (e n) (m₁ n) r = y))

/-- **Non-vacuity refutation of `blindDist_indistinguishableWithin`**: if at some parameter `n₀`,
`blind (e n₀) (m₀ n₀)` and `blind (e n₀) (m₁ n₀)` have disjoint images (so `e n₀` necessarily
fails coprimality with `|G n₀|`), then `blindImageDist e m₁` achieves exact advantage `1`, refuting
`Game.IndistinguishableWithin` for any budget `r` admitting `blindImageDist e m₁` with error `< 1`.
-/
theorem not_blindDist_indistinguishableWithin_of_disjoint
    {G : ℕ → Type*} {Resource : Type*}
    [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    (e : ℕ → ℕ) (m₀ m₁ : ∀ n, G n)
    {Within : ℕ → Resource → (∀ n, G n → PMF Bool) → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n₀ : ℕ) (r₀ : Resource)
    (hw : Within n₀ r₀ (blindImageDist e m₁)) (hε : ε n₀ r₀ < 1)
    (hdisj : ∀ r r' : G n₀, blind (e n₀) (m₀ n₀) r ≠ blind (e n₀) (m₁ n₀) r') :
    ¬ Game.IndistinguishableWithin (blindDistExp e m₀) (blindDistExp e m₁) Within ε := by
  classical
  intro hsec
  have h0 : blindDistExp e m₀ (blindImageDist e m₁) n₀ = PMF.pure false := by
    simp only [blindDistExp, blindDist, PMF.bind_map, blindImageDist, Function.comp_def]
    have hconst : ∀ r : G n₀,
        decide (∃ r' : G n₀, blind (e n₀) (m₁ n₀) r' = blind (e n₀) (m₀ n₀) r) = false := by
      intro r
      rw [decide_eq_false_iff_not]
      rintro ⟨r', hr'⟩
      exact hdisj r r' hr'.symm
    simp_rw [hconst, PMF.bind_const]
  have h1 : blindDistExp e m₁ (blindImageDist e m₁) n₀ = PMF.pure true := by
    simp only [blindDistExp, blindDist, PMF.bind_map, blindImageDist, Function.comp_def]
    have hconst : ∀ r : G n₀,
        decide (∃ r' : G n₀, blind (e n₀) (m₁ n₀) r' = blind (e n₀) (m₁ n₀) r) = true :=
      fun r => decide_eq_true ⟨r, rfl⟩
    simp_rw [hconst, PMF.bind_const]
  have hadv : Game.advantage (blindDistExp e m₀ (blindImageDist e m₁) n₀)
      (blindDistExp e m₁ (blindImageDist e m₁) n₀) = 1 := by
    rw [h0, h1, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply]
    simp
  have hle := hsec n₀ r₀ (blindImageDist e m₁) hw
  rw [hadv] at hle
  exact not_lt_of_ge hle hε

/-! ### 3. Unhashed textbook one-more (2-to-3) homomorphic forgery refutation -/

/-- Single-query oracle specification for a blind-signing oracle returning `blindSign d m'`. -/
abbrev oneMoreSpec (G : Type) : G → Type := fun _ => G

/-- Output of a 1-more forgery adversary asking for 3 distinct valid `(message, signature)` pairs.
-/
abbrev OneMoreTriple (G : Type) := (G × G) × (G × G) × (G × G)

/-- Check that a triple of `(message, signature)` pairs has pairwise-distinct messages and all three
signatures verify under `verifyBool e`. -/
@[expose] def validDistinctTriple {G : Type} [CommGroup G] [DecidableEq G] (e : ℕ)
    (t : OneMoreTriple G) : Bool :=
  let (p₁, p₂, p₃) := t
  verifyBool e p₁.1 p₁.2 && verifyBool e p₂.1 p₂.2 && verifyBool e p₃.1 p₃.2 &&
    decide (p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₃.1 ∧ p₂.1 ≠ p₃.1)

/-- Concrete 2-query one-more forgery game over `oneMoreSpec G`: run `adversary n []` against
deterministic `blindSign d` and succeed iff the output triple has 3 distinct valid pairs. -/
@[expose] noncomputable def oneMoreGame {G : Type} [CommGroup G] [DecidableEq G]
    (e d : ℕ) (adversary : ℕ → List Bool → ProbOracleComp (oneMoreSpec G) (OneMoreTriple G))
    (n : ℕ) : Game :=
  (ProbOracleComp.runWith (fun m' (s : Unit) => PMF.pure (blindSign d m', s))
    (adversary n []) ()).map (fun r => validDistinctTriple e r.1)

/-- Concrete `2`-query adversary exploiting `verify_mul`: queries `blindSign d` on `m₁` and `m₂`
and outputs `((m₁, s₁), (m₂, s₂), (m₁ * m₂, s₁ * s₂))`. -/
@[expose] def homomorphicOneMoreAdversary {G : Type} [CommGroup G] (m₁ m₂ : G) :
    ℕ → List Bool → ProbOracleComp (oneMoreSpec G) (OneMoreTriple G) :=
  fun _ _ => do
    let s₁ ← ProbOracleComp.query (spec := oneMoreSpec G) m₁
    let s₂ ← ProbOracleComp.query (spec := oneMoreSpec G) m₂
    pure ((m₁, s₁), (m₂, s₂), (m₁ * m₂, s₁ * s₂))

/-- `homomorphicOneMoreAdversary m₁ m₂` makes at most `q` queries whenever `2 ≤ q`. -/
theorem withinQueries_homomorphicOneMoreAdversary {G : Type} [CommGroup G]
    (m₁ m₂ : G) {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q (homomorphicOneMoreAdversary m₁ m₂) := by
  have hb : (homomorphicOneMoreAdversary m₁ m₂ n []).IsQueryBounded 2 := by
    change OracleComp.IsCostBounded _ (homomorphicOneMoreAdversary m₁ m₂ n []) (1 + (1 + 0))
    refine (ProbOracleComp.IsQueryBounded.query m₁).bind fun s₁ => ?_
    refine (ProbOracleComp.IsQueryBounded.query m₂).bind fun s₂ => ?_
    exact OracleComp.IsCostBounded.pure ((m₁, s₁), (m₂, s₂), (m₁ * m₂, s₁ * s₂)) 0
  exact hb.mono hq

/-- **Textbook unhashed Chaum blind RSA 1-more forgery refutation**: under `ValidKey e d`, for any
`m₁, m₂ : G` with `m₁, m₂, m₁ * m₂` pairwise distinct, `homomorphicOneMoreAdversary m₁ m₂` is a
`2`-query adversary succeeding with probability `1`, refuting `Game.SuccWithin (oneMoreGame e d)
Game.WithinQueries ε` whenever `2 ≤ q` and `ε n q < 1`. -/
theorem not_oneMore_succWithin_of_two_queries {G : Type} [CommGroup G] [DecidableEq G]
    {e d : ℕ} (hkey : ValidKey (G := G) e d) {m₁ m₂ : G}
    (h₁₂ : m₁ ≠ m₂) (h₁₃ : m₁ ≠ m₁ * m₂) (h₂₃ : m₂ ≠ m₁ * m₂)
    {ε : ℕ → ℕ → ℝ≥0} (n q : ℕ) (hq : 2 ≤ q) (hε : ε n q < 1) :
    ¬ Game.SuccWithin (oneMoreGame (G := G) e d) Game.WithinQueries ε := by
  intro hsec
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
  have hgame : oneMoreGame e d (homomorphicOneMoreAdversary m₁ m₂) n = PMF.pure true := by
    simp [oneMoreGame, homomorphicOneMoreAdversary, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, validDistinctTriple, hv₁, hv₂, hv₃, h₁₂, h₁₃, h₂₃]
  have hle := hsec n q (homomorphicOneMoreAdversary m₁ m₂)
    (withinQueries_homomorphicOneMoreAdversary m₁ m₂ hq)
  rw [hgame, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.ChaumBlindRSA
