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

Concrete counterparts of Theorem 5.6 and the counter-overlap attack of
`CslibFrontier.Crypto.Computational.Encryption.NonceCTR`:

* `nonceCTR_indistinguishableWithin_queries`: if the function family is
  `Game.IndistinguishableWithin`-secure against `q`-query distinguishers with error `εPRF n q`,
  then every CPA adversary making at most `r.1` queries, each with a left message of at most `r.2`
  blocks, has advantage at most `2 * εPRF n (r.1 * r.2)` against `nonceCTRCipher`. The query count
  of the reduction is proved (`isQueryBounded_nonceCTRToPRF`), so the statement takes no hypothesis
  about the reduction.
* `not_indistinguishableWithin_unscaledNonceCTRCipher`: no bound below `1` holds for the unscaled
  variant in any resource class admitting `unscaledNonceCTRAdversary` at some `n ≥ 1`.

## Main definitions

* `Cslib.Crypto.NonceCTRWithinQueries`: at most `r.1` CPA queries, each decodable query having a
  left message of at most `r.2` blocks of `n` bits.

## Main results

* `Cslib.Crypto.nonceCTR_indistinguishableWithin_queries`
* `Cslib.Crypto.not_indistinguishableWithin_unscaledNonceCTRCipher`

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

/-- **Query-bounded concrete Theorem 5.6**: against a function family whose `q`-query PRF
advantage is at most `εPRF n q`, every CPA adversary making at most `r.1` queries of at most `r.2`
blocks each has advantage at most `2 * εPRF n (r.1 * r.2)` against `nonceCTRCipher`. -/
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
    (isQueryBounded_nonceCTRToPRF nonceLen hadv.1 hadv.2)) zero_le

/-- **Concrete counter-overlap attack on unscaled nonce-CTR**: any resource class `Within`
admitting `unscaledNonceCTRAdversary` at some `n ≥ 1` refutes every
`Game.IndistinguishableWithin` bound `ε n r < 1` for `unscaledNonceCTRCipher`. -/
theorem not_indistinguishableWithin_unscaledNonceCTRCipher
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    (family : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (r : Resource) (n : ℕ) (hn : 1 ≤ n)
    (hAdmit : Within n r unscaledNonceCTRAdversary)
    {ε : ℕ → Resource → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) false))
      (fun adversary m => ProbComp.eval ((unscaledNonceCTRCipher family m).cpaExperiment
        (BitString.sampleList m) (blockPairValid m) (nonceCTRValidNonce id m)
        (NonceCipher.unitCPACodec.adapt (adversary m [])) true))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hAdmit
    (hEps.trans_eq (advantage_cpaExperiment_unscaledNonceCTRAdversary hlen hn).symm)

end Cslib.Crypto
