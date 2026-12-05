/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
public import CslibFrontier.Crypto.Computational.Encryption.StreamMalleability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Concrete Chosen-Ciphertext Attacks and CPA-vs-CCA Separation for `prfCipher`

Packages Boneh–Shoup Section 9.2.1 (`StreamMalleability.lean`, [BonehShoup2023], pp. 360–361)
into finite-budget `Game.IndistinguishableWithin` bounds and refutations for `prfCipher`:

* `prfCipherCCAAdversary` issues `2` oracle queries (`1` left-or-right encryption query and `1`
  decryption query) and achieves exact `1CCA` and `CCA` advantage `1` for every `1 ≤ n` and every
  `family`, refuting `Game.IndistinguishableWithin` for any resource predicate `Within` admitting
  `prfCipherCCAAdversary` below `ε = 1` (including `Game.WithinQueries` for `2 ≤ q`).
* Combined with `advantage_cpaGame_prfCipher_le`
  (`CslibFrontier/Crypto/Computational/Encryption/EncryptThenMAC.lean`),
  `indistinguishableWithin_cpaGame_prfCipher_of_reduction_le` and
  `indcpa_prfCipher_of_concretePRF` bridge concrete PRF security to concrete and asymptotic CPA
  security while CCA fails unconditionally.

## Main results

* `Cslib.Crypto.isQueryBounded_prfCipherCCAAdversary`: `prfCipherCCAAdversary` issues at most `2`
  oracle queries.
* `Cslib.Crypto.eval_ccaGame_prfCipher`, `Cslib.Crypto.advantage_ccaOneTimeGame_prfCipher_eq_one`,
  `Cslib.Crypto.advantage_ccaGame_prfCipher_eq_one`: exact advantage `1` in `1CCA` and `CCA`.
* `Cslib.Crypto.not_indistinguishableWithin_ccaOneTimeGame_prfCipher`,
  `Cslib.Crypto.not_indistinguishableWithin_ccaGame_prfCipher`: arbitrary-`Within` concrete CCA
  refutations below `ε = 1`.
* `Cslib.Crypto.indistinguishableWithin_cpaGame_prfCipher_of_reduction_le`,
  `Cslib.Crypto.indcpa_prfCipher_of_concretePRF`: concrete-step CPA bound and concrete-PRF to
  `INDCPA` bridge.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.4.1 (Example 5.2 / Theorem 5.2, pp. 183–189) and Section 9.2.1 (pp. 360–361).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- `prfCipherCCAAdversary n aux` issues at most `2` CCA oracle queries (one encryption query and
one decryption query). -/
theorem isQueryBounded_prfCipherCCAAdversary (n : ℕ) (aux : List Bool) :
    (prfCipherCCAAdversary n aux).IsQueryBounded 2 := by
  unfold prfCipherCCAAdversary SymmetricCipher.maulCCAAdversary
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [show (2 : ℕ) = 1 + (1 + 0) from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun ct =>
    OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _

/-- `prfCipherCCAAdversary` satisfies `Game.WithinQueries n q` for every `2 ≤ q`. -/
theorem withinQueries_prfCipherCCAAdversary {n q : ℕ} (hq : 2 ≤ q) :
    Game.WithinQueries n q prfCipherCCAAdversary :=
  (isQueryBounded_prfCipherCCAAdversary n []).mono hq

/-- `prfCipherCCAAdversary` guesses the challenge bit of the multi-query chosen-ciphertext game
`ccaGame` against `prfCipher` with probability `1`, for every family and every `1 ≤ n`. -/
theorem eval_ccaGame_prfCipher (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (bit : Bool) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval ((prfCipher family hpoly hlen).ccaGame prfCipherCCAAdversary bit n) =
      PMF.pure bit := by
  rw [← eval_ccaOneTimeGame_prfCipher family hpoly hlen bit hn]
  simp only [SymmetricCipher.ccaGame, SymmetricCipher.ccaOneTimeGame, prfCipherCCAAdversary,
    SymmetricCipher.maulCCAAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  simp [SymmetricCipher.ccaOracle, SymmetricCipher.oneTimeCCAOracle, pmf_norm]

/-- `prfCipherCCAAdversary` achieves exact one-time CCA advantage `1` against `prfCipher` for
every family and every `1 ≤ n`. -/
theorem advantage_ccaOneTimeGame_prfCipher_eq_one
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval ((prfCipher family hpoly hlen).ccaOneTimeGame prfCipherCCAAdversary false n))
      (ProbComp.eval ((prfCipher family hpoly hlen).ccaOneTimeGame prfCipherCCAAdversary true n)) =
      1 := by
  rw [eval_ccaOneTimeGame_prfCipher family hpoly hlen false hn,
    eval_ccaOneTimeGame_prfCipher family hpoly hlen true hn]
  simp [Game.advantage, Game.succProbability]

/-- `prfCipherCCAAdversary` achieves exact multi-query CCA advantage `1` against `prfCipher` for
every family and every `1 ≤ n`. -/
theorem advantage_ccaGame_prfCipher_eq_one
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
      (ProbComp.eval ((prfCipher family hpoly hlen).ccaGame prfCipherCCAAdversary false n))
      (ProbComp.eval ((prfCipher family hpoly hlen).ccaGame prfCipherCCAAdversary true n)) =
      1 := by
  rw [eval_ccaGame_prfCipher family hpoly hlen false hn,
    eval_ccaGame_prfCipher family hpoly hlen true hn]
  simp [Game.advantage, Game.succProbability]

/-- **Concrete `1CCA` refutation for `prfCipher`** over any resource predicate `Within` admitting
`prfCipherCCAAdversary` at `(n, r)` (`1 ≤ n`) with concrete error `< 1`. -/
theorem not_indistinguishableWithin_ccaOneTimeGame_prfCipher {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (Within : ℕ → Resource → CCAAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hw : Within n r prfCipherCCAAdversary) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaOneTimeGame adversary false m))
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaOneTimeGame adversary true m))
      Within ε := by
  intro hind
  have hbound := hind n r prfCipherCCAAdversary hw
  rw [advantage_ccaOneTimeGame_prfCipher_eq_one family hpoly hlen hn] at hbound
  exact not_lt_of_ge hbound hε

/-- **Concrete `CCA` refutation for `prfCipher`** over any resource predicate `Within` admitting
`prfCipherCCAAdversary` at `(n, r)` (`1 ≤ n`) with concrete error `< 1`. -/
theorem not_indistinguishableWithin_ccaGame_prfCipher {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (Within : ℕ → Resource → CCAAdversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hn : 1 ≤ n)
    (hw : Within n r prfCipherCCAAdversary) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaGame adversary false m))
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaGame adversary true m))
      Within ε := by
  intro hind
  have hbound := hind n r prfCipherCCAAdversary hw
  rw [advantage_ccaGame_prfCipher_eq_one family hpoly hlen hn] at hbound
  exact not_lt_of_ge hbound hε

/-- Query-bounded (`WithinQueries`, `2 ≤ q`) concrete `1CCA` refutation for `prfCipher`. -/
theorem not_indistinguishableWithin_ccaOneTimeGame_withinQueries_prfCipher
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (ε : ℕ → ℕ → ℝ≥0) {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hε : ε n q < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaOneTimeGame adversary false m))
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaOneTimeGame adversary true m))
      Game.WithinQueries ε :=
  not_indistinguishableWithin_ccaOneTimeGame_prfCipher family hpoly hlen Game.WithinQueries ε hn
    (withinQueries_prfCipherCCAAdversary hq) hε

/-- Query-bounded (`WithinQueries`, `2 ≤ q`) concrete `CCA` refutation for `prfCipher`. -/
theorem not_indistinguishableWithin_ccaGame_withinQueries_prfCipher
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (ε : ℕ → ℕ → ℝ≥0) {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hε : ε n q < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaGame adversary false m))
      (fun adversary m => ProbComp.eval
        ((prfCipher family hpoly hlen).ccaGame adversary true m))
      Game.WithinQueries ε :=
  not_indistinguishableWithin_ccaGame_prfCipher family hpoly hlen Game.WithinQueries ε hn
    (withinQueries_prfCipherCCAAdversary hq) hε

/-- **Conditional concrete `CPA` step helper for `prfCipher`** (`#5285`, `#11120`): packages
`advantage_cpaGame_prfCipher_le` into `Game.IndistinguishableWithin` over arbitrary `WithinCPA`. -/
theorem indistinguishableWithin_cpaGame_prfCipher_of_reduction_le {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (Q : ℕ → ℕ) (WithinCPA : ℕ → Resource → OracleDistinguisher → Prop)
    (εPRF : ℕ → Resource → ℝ≥0)
    (hq : ∀ n r adversary, WithinCPA n r adversary →
      (adversary n []).IsQueryBounded (Q n))
    (hprf : ∀ bit n r adversary, WithinCPA n r adversary →
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary bit) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary bit) n)) ≤
        εPRF n r) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary false n))
      (fun adversary n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary true n))
      WithinCPA (fun n r => 2 * εPRF n r + 2 * (Q n : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) := by
  intro n r adversary hw
  have hle := advantage_cpaGame_prfCipher_le family hpoly hlen adversary n (Q n)
    (hq n r adversary hw)
  have hr :
      (Game.advantage
        (ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary false n))
        (ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary true n)) : ℝ) ≤
      ((2 * εPRF n r + 2 * (Q n : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
    refine hle.trans ?_
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_natCast, NNReal.coe_ofNat]
    have h0 : (Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary false) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary false) n)) : ℝ) ≤
        (εPRF n r : ℝ) := hprf false n r adversary hw
    have h1 : (Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary true) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary true) n)) : ℝ) ≤
        (εPRF n r : ℝ) := hprf true n r adversary hw
    linarith
  exact NNReal.coe_le_coe.mp hr

/-- **Concrete-PRF to asymptotic `INDCPA` bridge for `prfCipher`**: query-bounded PRF security
of `family` with error negligible along every polynomial query schedule yields
`(prfCipher …).INDCPA`. -/
theorem indcpa_prfCipher_of_concretePRF
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (εPRF : ℕ → ℕ → ℝ≥0)
    (hprf : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF)
    (hPRFNeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εPRF n (Q n))) :
    (prfCipher family hpoly hlen).INDCPA := by
  intro adversary hadv
  obtain ⟨Q, _, hQPoly, hQ⟩ := hadv.exists_computable_queryBound
  obtain ⟨Q0, _, hQ0Poly, hQ0⟩ :=
    (isOraclePPT_cpaToPrfDistinguisher hadv false).exists_computable_queryBound
  obtain ⟨Q1, _, hQ1Poly, hQ1⟩ :=
    (isOraclePPT_cpaToPrfDistinguisher hadv true).exists_computable_queryBound
  have hbound (n : ℕ) :
      (Game.advantage
        (ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary false n))
        (ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adversary true n)) : ℝ) ≤
      ((εPRF n (Q0 n) + εPRF n (Q1 n) + 2 * (Q n : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
    have hle := advantage_cpaGame_prfCipher_le family hpoly hlen adversary n (Q n)
      (by simpa only [List.length_nil, Nat.add_zero] using (hQ n []).1)
    have ha0 : (Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary false) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary false) n)) : ℝ) ≤
        (εPRF n (Q0 n) : ℝ) :=
      hprf n (Q0 n) _
        (by simpa only [Game.WithinQueries, List.length_nil, Nat.add_zero] using (hQ0 n []).1)
    have ha1 : (Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher adversary true) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher adversary true) n)) : ℝ) ≤
        (εPRF n (Q1 n) : ℝ) :=
      hprf n (Q1 n) _
        (by simpa only [Game.WithinQueries, List.length_nil, Nat.add_zero] using (hQ1 n []).1)
    refine hle.trans ?_
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_natCast, NNReal.coe_ofNat]
    linarith
  have h0 := hPRFNeg Q0 hQ0Poly
  have h1 := hPRFNeg Q1 hQ1Poly
  have hcoll : Negligible (fun n => 2 * (Q n : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) := by
    have hpow : Negligible (fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by negligible
    have hq2 : PolynomiallyBounded (fun n => 2 * Q n ^ 2) :=
      (PolynomiallyBounded.const 2).mul (hQPoly.pow 2)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_div_assoc', mul_one] using
      hpow.polynomiallyBounded_mul hq2
  negligible using hbound

end Cslib.Crypto
