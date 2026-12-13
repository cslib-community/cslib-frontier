/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.EvenMansour
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security for the Even–Mansour block cipher

This module lifts the quantitative ideal-permutation security bounds of
`CslibFrontier/Crypto/Computational/EvenMansour.lean` and
`CslibFrontier/Crypto/Protocols/Cipher/EvenMansour.lean` into the resource-indexed concrete security
framework of `CslibFrontier/Crypto/Game/Concrete.lean` (`Game.IndistinguishableWithin`).

In the bidirectional ideal-permutation (strong PRP / SPRP) model, an adversary makes at most `q`
forward/inverse cipher queries and at most `p` forward/inverse primitive permutation queries. Both
the single-key variant $E_k(x) = P(x \oplus k) \oplus k$ ([DunkelmanKellerShamir2012]) and the
two-key variant $E_{k_1, k_2}(x) = P(x \oplus k_1) \oplus k_2$ ([EvenMansour1997];
[BonehShoup2023], Theorem 4.14) achieve concrete advantage at most `2 * q * p / 2 ^ n`
independently of the distinguisher's running time. Zero-query boundaries and a `(1, 1)`-query
`n = 1` separation witness (`advantage = 1 / 2`) are exercised in
`CslibFrontierTests.Crypto.BlockCipherAndModesTests`.

## Main definitions

* `Cslib.Crypto.EvenMansour.WithinCallBudgets`: concrete `(q, p)` separate cipher and primitive
  permutation query-budget predicate on `EvenMansourDistinguisher`.
* `Cslib.Crypto.EvenMansour.WithinProbCallBudgets`: concrete `(q, p)` query-budget predicate on
  typed randomized `ProbOracleComp` distinguishers.
* `Cslib.Crypto.EvenMansour.evenMansourBound`: concrete error surface `2 * q * p / 2 ^ n`.

## Main results

* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKey_callBudgets`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_twoKey_callBudgets`: concrete `(q, p, ε)`
  `Game.IndistinguishableWithin` SPRP bounds for single-key and two-key Even–Mansour.
* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKeyProb_callBudgets`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_twoKeyProb_callBudgets`: concrete `(q, p, ε)`
  `Game.IndistinguishableWithin` bounds for typed `ProbOracleComp` distinguishers.

## References

* [S. Even, Y. Mansour, *A Construction of a Cipher from a Single Pseudorandom
  Permutation*][EvenMansour1997].
* [O. Dunkelman, N. Keller, A. Shamir, *Minimalism in Cryptography: The Even–Mansour Scheme
  Revisited*][DunkelmanKellerShamir2012].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.7 (Theorem 4.14, p. 159).
-/

public section

namespace Cslib.Crypto.EvenMansour

open scoped NNReal

/-! ### Concrete resource predicates and error surface -/

/-- Separate concrete query-budget predicate at block length `n`: `adversary n []` makes at most
`r.1` bidirectional cipher queries and at most `r.2` bidirectional primitive permutation queries. -/
@[expose] def WithinCallBudgets (n : ℕ) (r : ℕ × ℕ) (adversary : EvenMansourDistinguisher) : Prop :=
  IsWordCallBounded (adversary n []) r.1 r.2

/-- Separate concrete query-budget predicate for typed randomized `ProbOracleComp` distinguishers
over `BitString n`. -/
@[expose] def WithinProbCallBudgets (n : ℕ) (r : ℕ × ℕ)
    (program : (m : ℕ) → ProbOracleComp (EvenMansourSpec (BitString m)) Bool) : Prop :=
  IsProbCallBounded (program n) r.1 r.2

/-- Concrete Even–Mansour distinguishing bound `2 * q * p / 2 ^ n` at block length `n` and query
budget pair `(q, p)`. -/
@[expose] noncomputable def evenMansourBound (n : ℕ) (r : ℕ × ℕ) : ℝ≥0 :=
  2 * (r.1 : ℝ≥0) * (r.2 : ℝ≥0) / (2 : ℝ≥0) ^ n

@[simp] theorem evenMansourBound_zero_left (n p : ℕ) : evenMansourBound n (0, p) = 0 := by
  simp [evenMansourBound]

@[simp] theorem evenMansourBound_zero_right (n q : ℕ) : evenMansourBound n (q, 0) = 0 := by
  simp [evenMansourBound]

/-! ### Concrete `Game.IndistinguishableWithin` SPRP security bounds -/

/-- **Concrete `(q, p, ε)` SPRP security of single-key Even–Mansour**
([DunkelmanKellerShamir2012]; [BonehShoup2023], Section 4.7): every function-oracle distinguisher
making at most `q` cipher queries and at most `p` primitive permutation queries at block length `n`
has distinguishing advantage at most `2 * q * p / 2 ^ n`. -/
theorem indistinguishableWithin_singleKey_callBudgets :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      WithinCallBudgets evenMansourBound := by
  intro n r adversary hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using
    advantage_singleKeyEvenMansourWordRealGame_evenMansourWordIdealGame_le adversary n r.1 r.2 hw

/-- **Concrete `(q, p, ε)` SPRP security of two-key Even–Mansour**
([EvenMansour1997]; [BonehShoup2023], Theorem 4.14): every function-oracle distinguisher making at
most `q` cipher queries and at most `p` primitive permutation queries at block length `n` has
distinguishing advantage at most `2 * q * p / 2 ^ n`. -/
theorem indistinguishableWithin_twoKey_callBudgets :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (evenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      WithinCallBudgets evenMansourBound := by
  intro n r adversary hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using
    advantage_evenMansourWordRealGame_evenMansourWordIdealGame_le adversary n r.1 r.2 hw

/-- **Concrete `(q, p, ε)` security of typed randomized single-key Even–Mansour** over
`BitString n`. -/
theorem indistinguishableWithin_singleKeyProb_callBudgets :
    Game.IndistinguishableWithin
      (fun program n => singleKeyEvenMansourProbRealGame (program n))
      (fun program n => evenMansourProbIdealGame (program n))
      WithinProbCallBudgets evenMansourBound := by
  intro n r program hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using advantage_singleKeyEvenMansourProbRealGame_bitString_le hw

/-- **Concrete `(q, p, ε)` security of typed randomized two-key Even–Mansour** over
`BitString n`. -/
theorem indistinguishableWithin_twoKeyProb_callBudgets :
    Game.IndistinguishableWithin
      (fun program n => evenMansourProbRealGame (program n))
      (fun program n => evenMansourProbIdealGame (program n))
      WithinProbCallBudgets evenMansourBound := by
  intro n r program hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using advantage_evenMansourProbRealGame_bitString_le hw

end Cslib.Crypto.EvenMansour
