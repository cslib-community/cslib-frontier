/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.ECB
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Query-bounded concrete security for ECB

A query-only counterpart of Theorem 4.1 in `CslibFrontier.Crypto.Computational.Encryption.ECB`.
The resource class bounds only the block-cipher queries of the reduction, not running time, so this
is an information-theoretic transfer, unlike the computational Theorem 4.1 (running time is tracked
in #5285).

* `ecb_indistinguishableWithin_queries`: if the block cipher `E` is
  `Game.IndistinguishableWithin`-secure against `q`-query distinguishers with error `εPRP n q`,
  then every one-time adversary against ECB on messages of at most `ℓ n` distinct blocks has
  advantage at most `2 * εPRP n (ℓ n)`. The query count of the reduction is proved
  (`isQueryBounded_ecbToPrpDistinguisher`), so the statement takes no hypothesis about the
  reduction.

When repeated blocks are allowed, the two-block attack refutes every bound below `1`: compose
`Game.IndistinguishableWithin.not_of_lt` with `advantage_demKeyGameOn_ecbTwoBlockAdversary`.

## Main results

* `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_queries`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], version 0.6,
  §4.1.4 and Theorem 4.1 (pp. 102–106).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

namespace BlockCipher

/-- Query-only counterpart of Theorem 4.1 (no running-time bound): against a block cipher whose
`q`-query distinguishing advantage is at most `εPRP n q`, every one-time adversary against ECB on
messages of at most `ℓ n` distinct blocks has advantage at most `2 * εPRP n (ℓ n)`. -/
theorem ecb_indistinguishableWithin_queries
    (E : BlockCipher) (ℓ : ℕ → ℕ) {εPRP : ℕ → ℕ → ℝ≥0}
    (hPRP : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      Game.WithinQueries εPRP) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.demKeyGameOn (E.ecbValid ℓ) E.keyLen E.ecbEncrypt A true n))
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 * εPRP n (ℓ n)) := by
  intro n _ A _
  rw [E.advantage_demKeyGameOn_ecbEncrypt ℓ A n]
  exact mul_le_mul_of_nonneg_left
    (hPRP n (ℓ n) (E.ecbToPrpDistinguisher ℓ A) (E.isQueryBounded_ecbToPrpDistinguisher ℓ A n []))
    zero_le

end BlockCipher

end Cslib.Crypto
