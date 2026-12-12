/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceCTR
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Query-bounded concrete security of nonce-based counter mode

A query-only counterpart of Theorem 5.6 in `CslibFrontier.Crypto.Computational.Encryption.NonceCTR`.
`NonceCTRWithinQueries` bounds queries and blocks but not running time, so these are
information-theoretic transfers, unlike the computational Theorem 5.6 (running time is tracked in
#5285). They are meaningful whenever the source PRF bound is, for example for a one-time pad.

* `nonceCTR_indistinguishableWithin_queries`: if the function family is
  `Game.IndistinguishableWithin`-secure against `q`-query distinguishers with error `εPRF n q`,
  then every CPA adversary making at most `r.1` queries, each with a left message of at most `r.2`
  blocks, has advantage at most `2 * εPRF n (r.1 * r.2)` against `nonceCTRCipher`. The query count
  of the reduction is proved (`isQueryBounded_nonceCTRToPRF`), so the statement takes no hypothesis
  about the reduction.

The counter-overlap attack on the unscaled variant refutes every query-bounded bound below `1`:
compose `Game.IndistinguishableWithin.not_of_lt` with
`nonceCTRWithinQueries_unscaledNonceCTRAdversary` and
`advantage_cpaExperiment_unscaledNonceCTRAdversary`.

## Main definitions

* `Cslib.Crypto.NonceCTRWithinQueries`: at most `r.1` CPA queries, each decodable query having a
  left message of at most `r.2` blocks of `n` bits.

## Main results

* `Cslib.Crypto.nonceCTR_indistinguishableWithin_queries`
* `Cslib.Crypto.nonceCTRWithinQueries_unscaledNonceCTRAdversary`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed p. 202) and Section 5.5.2 (Theorem 5.6 and (5.32), printed
  pp. 203–204).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

/-- Query-count and block-count resource bound for CPA adversaries against nonce-based counter
mode: at parameter `n`, the adversary makes at most `r.1` CPA queries on empty auxiliary input, and
the left message of every decodable query has at most `r.2` blocks of `n` bits. -/
@[expose] def NonceCTRWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  (adversary n []).IsQueryBounded r.1 ∧
    (adversary n []).QueriesSatisfy fun request => ∀ pair d nonce,
      NonceCipher.unitCPACodec.decodeQuery request = some (pair, d, nonce) →
        pair.msg₀.length / n ≤ r.2

/-- Query-only counterpart of Theorem 5.6 (no running-time bound): against a function family whose
`q`-query PRF advantage is at most `εPRF n q`, every CPA adversary making at most `r.1` queries of
at most `r.2` blocks each has advantage at most `2 * εPRF n (r.1 * r.2)` against
`nonceCTRCipher`. -/
theorem nonceCTR_indistinguishableWithin_queries
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (nonceLen : ℕ → ℕ) (hs : ∀ n, nonceLen n ≤ n)
    {εPRF : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      Game.WithinQueries εPRF) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) false))
      (fun adversary n => ProbComp.eval ((nonceCTRCipher family n (nonceLen n)).cpaExperiment
        (BitString.sampleList n) (nonceCTRValid nonceLen n) (nonceCTRValidNonce nonceLen n)
        (NonceCipher.unitCPACodec.adapt (adversary n [])) true))
      NonceCTRWithinQueries (fun n r => 2 * εPRF n (r.1 * r.2)) := by
  intro n r adversary hadv
  rw [advantage_cpaExperiment_nonceCTRCipher_eq_two_mul hlen (hs n) adversary]
  exact mul_le_mul_of_nonneg_left (hPRF n _ (nonceCTRToPRF nonceLen adversary)
    (isQueryBounded_nonceCTRToPRF nonceLen [] hadv.1 hadv.2)) zero_le

/-- `unscaledNonceCTRAdversary` satisfies `NonceCTRWithinQueries n (2, 2)` for every `n`: it makes
at most `2` CPA queries, each with a `2 * n`-bit left message (`≤ 2` blocks of `n` bits). -/
theorem nonceCTRWithinQueries_unscaledNonceCTRAdversary (n : ℕ) :
    NonceCTRWithinQueries n (2, 2) unscaledNonceCTRAdversary := by
  refine ⟨isQueryBounded_unscaledNonceCTRAdversary n [], ?_⟩
  have hdiv : (2 * n) / n ≤ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [Nat.mul_div_left 2 hn]
  dsimp only [unscaledNonceCTRAdversary]
  refine OracleComp.QueriesSatisfy.bind
    ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
    fun _ => OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query ?_))
      fun _ => .pure _
  · intro pair d nonce h
    change NonceCipher.unitCPACodec.decodeQuery
      (NonceCipher.unitCPACodec.encodeQuery (⟨_, _⟩, (), _)) = some (pair, d, nonce) at h
    rw [OracleCodec.decodeQuery_encodeQuery] at h
    cases h
    simpa only [List.length_replicate] using hdiv
  · intro pair d nonce h
    change NonceCipher.unitCPACodec.decodeQuery
      (NonceCipher.unitCPACodec.encodeQuery (⟨_, _⟩, (), _)) = some (pair, d, nonce) at h
    rw [OracleCodec.decodeQuery_encodeQuery] at h
    cases h
    simpa only [List.length_replicate] using hdiv

end Cslib.Crypto
