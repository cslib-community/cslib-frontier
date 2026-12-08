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
# Query-bounded concrete security and the two-block attack for ECB

Concrete counterparts of Theorem 4.1 and the two-block attack of
`CslibFrontier.Crypto.Computational.Encryption.ECB`:

* `ecb_indistinguishableWithin_queries`: if the block cipher `E` is
  `Game.IndistinguishableWithin`-secure against `q`-query distinguishers with error `εPRP n q`,
  then every one-time adversary against ECB on messages of at most `ℓ n` distinct blocks has
  advantage at most `2 * εPRP n (ℓ n)`. The query count of the reduction is proved
  (`isQueryBounded_ecbToPrpDistinguisher`), so the statement takes no hypothesis about the
  reduction.
* `not_ecb_indistinguishableWithin_of_twoBlock`: on `ecbAdmissible E ℓ` (repeated blocks allowed),
  no bound below `1` holds for any resource class admitting `ecbTwoBlockAdversary` at a parameter
  with `2 ≤ ℓ n` and `1 ≤ E.blockLen n`.

## Main results

* `Cslib.Crypto.BlockCipher.ecb_indistinguishableWithin_queries`
* `Cslib.Crypto.BlockCipher.not_ecb_indistinguishableWithin_of_twoBlock`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], version 0.6,
  §4.1.4 and Theorem 4.1 (pp. 102–106).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

namespace BlockCipher

/-- **Query-bounded concrete Theorem 4.1**: against a block cipher whose `q`-query distinguishing
advantage is at most `εPRP n q`, every one-time adversary against ECB on messages of at most `ℓ n`
distinct blocks has advantage at most `2 * εPRP n (ℓ n)`. -/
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

/-- **Concrete two-block attack**: any resource class `Within` admitting
`E.ecbTwoBlockAdversary` at a parameter `n` with `2 ≤ ℓ n` and `1 ≤ E.blockLen n` refutes every
`Game.IndistinguishableWithin` bound `ε n r < 1` for ECB on `ecbAdmissible E ℓ`. -/
theorem not_ecb_indistinguishableWithin_of_twoBlock
    {Resource : Type*} {Within : ℕ → Resource → Encryption.AdversaryOf (List Bool) → Prop}
    (E : BlockCipher) (ℓ : ℕ → ℕ) (r : Resource) (n : ℕ)
    (hℓ : 2 ≤ ℓ n) (hw : 1 ≤ E.blockLen n)
    (hAdmit : Within n r E.ecbTwoBlockAdversary)
    {ε : ℕ → Resource → ℝ≥0} (hEps : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen
        E.ecbEncrypt A false m))
      (fun A m => ProbComp.eval (Encryption.demKeyGameOn (E.ecbAdmissible ℓ) E.keyLen
        E.ecbEncrypt A true m))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hAdmit
    (hEps.trans_eq (E.advantage_demKeyGameOn_ecbTwoBlockAdversary hℓ hw).symm)

end BlockCipher

end Cslib.Crypto
