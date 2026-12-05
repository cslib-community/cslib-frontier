/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.EvenMansour
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Concrete security for the Even–Mansour block cipher

This module lifts the quantitative ideal-permutation security bounds of
`CslibFrontier.Crypto.Computational.EvenMansour` and
`CslibFrontier.Crypto.Protocols.Cipher.EvenMansour` into the resource-indexed concrete security
framework of `CslibFrontier.Crypto.Game.Concrete` (`Game.IndistinguishableWithin`).

In the bidirectional ideal-permutation (strong PRP / SPRP) model, an adversary makes at most `q`
forward/inverse cipher queries and at most `p` forward/inverse primitive permutation queries. Both
the single-key variant $E_k(x) = P(x \oplus k) \oplus k$ ([DunkelmanKellerShamir2012]) and the
two-key variant $E_{k_1, k_2}(x) = P(x \oplus k_1) \oplus k_2$ ([EvenMansour1997];
[BonehShoup2023], Theorem 4.14) achieve concrete advantage at most `2 * q * p / 2 ^ n`
independently of the distinguisher's running time.

## Main definitions

* `Cslib.Crypto.EvenMansour.WithinCallBudgets`: concrete `(q, p)` separate cipher and primitive
  permutation query-budget predicate on `EvenMansourDistinguisher`.
* `Cslib.Crypto.EvenMansour.WithinTimeAndCallBudgets`: joint `(t, q, p)` concrete halting-time and
  query-budget predicate.
* `Cslib.Crypto.EvenMansour.WithinProbCallBudgets`: concrete `(q, p)` query-budget predicate on
  typed randomized `ProbOracleComp` distinguishers.
* `Cslib.Crypto.EvenMansour.evenMansourBound`: concrete error surface `2 * q * p / 2 ^ n`.
* `Cslib.Crypto.EvenMansour.singleKeyOneBitDistinguisher`: explicit `IsOraclePPT` `(1, 1)`-query
  word-oracle witness inhabiting `WithinCallBudgets` and `WithinTimeAndCallBudgets`.
* `Cslib.Crypto.EvenMansour.singleKeyOneBitProbDistinguisher`: explicit `(1, 1)`-query typed
  distinguisher witnessing exact advantage `1 / 2` at `n = 1`.

## Main results

* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKey_callBudgets`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_twoKey_callBudgets`: concrete `(q, p, ε)`
  `Game.IndistinguishableWithin` SPRP bounds for single-key and two-key Even–Mansour.
* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKey_timeAndCallBudgets`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_twoKey_timeAndCallBudgets`: joint
  `(t, q, p, ε)` concrete bounds showing time-independence in the ideal-permutation model.
* `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKey_queries`,
  `Cslib.Crypto.EvenMansour.indistinguishableWithin_singleKey_timeAndQueries`: total-query
  specializations under `Game.WithinQueries` and `Game.WithinTimeAndQueries`.
* `Cslib.Crypto.EvenMansour.advantage_singleKey_eq_zero_of_zero_cipher`,
  `Cslib.Crypto.EvenMansour.advantage_singleKey_eq_zero_of_zero_perm`: zero-query boundary
  identities.
* `Cslib.Crypto.EvenMansour.negligible_evenMansourBound`,
  `Cslib.Crypto.EvenMansour.indistinguishable_of_withinCallBudgets`: concrete-to-asymptotic
  recovery of `IsOraclePPT` security from any negligible `WithinCallBudgets` bound.
* `Cslib.Crypto.EvenMansour.evenMansourBound_two_pow`,
  `Cslib.Crypto.EvenMansour.singleKey_128bit_bound`,
  `Cslib.Crypto.EvenMansour.singleKey_128bit_balanced_bound`,
  `Cslib.Crypto.EvenMansour.singleKey_256bit_bound`: concrete numerical parameter instantiations.
* `Cslib.Crypto.EvenMansour.advantage_singleKeyOneBitProbDistinguisher_one`,
  `Cslib.Crypto.EvenMansour.not_indistinguishableWithin_singleKeyProb_of_lt_half`: concrete
  `(1, 1)`-query non-vacuity separation witness achieving exact advantage `1 / 2` at `n = 1`.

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

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete resource predicates and error surface -/

/-- Separate concrete query-budget predicate at block length `n`: `adversary n []` makes at most
`r.1` bidirectional cipher queries and at most `r.2` bidirectional primitive permutation queries. -/
@[expose] def WithinCallBudgets (n : ℕ) (r : ℕ × ℕ) (adversary : EvenMansourDistinguisher) : Prop :=
  IsWordCallBounded (adversary n []) r.1 r.2

/-- Joint concrete `(t, q, p)` resource predicate: `adversary` halts within `t` oracle-machine
steps on `(n, [])`, makes at most `q` cipher queries, and makes at most `p` primitive permutation
queries. -/
@[expose] def WithinTimeAndCallBudgets : ℕ → ℕ × ℕ × ℕ → EvenMansourDistinguisher → Prop
  | n, (t, q, p), adversary =>
    Game.WithinOracleTime encBool n t adversary ∧ IsWordCallBounded (adversary n []) q p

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

/-- `evenMansourBound` is monotone in `(q, p)` and antitone in block length `n`. -/
theorem evenMansourBound_mono {n₁ n₂ q₁ q₂ p₁ p₂ : ℕ}
    (hn : n₁ ≤ n₂) (hq : q₁ ≤ q₂) (hp : p₁ ≤ p₂) :
    evenMansourBound n₂ (q₁, p₁) ≤ evenMansourBound n₁ (q₂, p₂) := by
  unfold evenMansourBound
  have hnum : 2 * (q₁ : ℝ≥0) * (p₁ : ℝ≥0) ≤ 2 * (q₂ : ℝ≥0) * (p₂ : ℝ≥0) := by
    have hq' : (q₁ : ℝ≥0) ≤ q₂ := Nat.cast_le.mpr hq
    have hp' : (p₁ : ℝ≥0) ≤ p₂ := Nat.cast_le.mpr hp
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq' zero_le) hp' zero_le zero_le
  have hden : (2 : ℝ≥0) ^ n₁ ≤ (2 : ℝ≥0) ^ n₂ := pow_le_pow_right₀ (by norm_num) hn
  exact div_le_div₀ zero_le hnum (by positivity) hden

/-- When `q + p ≤ Q`, the arithmetic–geometric mean inequality yields the sharper total-query
bound `2 * q * p / 2 ^ n ≤ Q ^ 2 / 2 ^ (n + 1)`. -/
theorem evenMansourBound_le_of_add_le {n q p Q : ℕ} (h : q + p ≤ Q) :
    evenMansourBound n (q, p) ≤ (Q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ (n + 1) := by
  rw [← NNReal.coe_le_coe]
  push_cast [evenMansourBound]
  have hsum : (q : ℝ) + (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h
  have hprod : 4 * (q : ℝ) * (p : ℝ) ≤ (Q : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((q : ℝ) - (p : ℝ))]
  rw [pow_succ (2 : ℝ) n, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- Dyadic simplification: for `q = 2 ^ a`, `p = 2 ^ b`, and `a + b + 1 ≤ n`,
`evenMansourBound n (2 ^ a, 2 ^ b) = 1 / 2 ^ (n - (a + b + 1))`. -/
theorem evenMansourBound_two_pow {n a b : ℕ} (h : a + b + 1 ≤ n) :
    evenMansourBound n (2 ^ a, 2 ^ b) = 1 / (2 : ℝ≥0) ^ (n - (a + b + 1)) := by
  unfold evenMansourBound
  have hnum : (2 : ℝ≥0) * ((2 ^ a : ℕ) : ℝ≥0) * ((2 ^ b : ℕ) : ℝ≥0) =
      (2 : ℝ≥0) ^ (a + b + 1) := by
    push_cast
    rw [pow_succ, pow_add]
    ring
  rw [hnum, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    Nat.add_sub_of_le h]

/-! ### Concrete `Game.IndistinguishableWithin` SPRP security bounds -/

/-- **Concrete `(q, p, ε)` SPRP security of single-key Even–Mansour**
([DunkelmanKellerShamir2012]; [BonehShoup2023], Section 4.7): every word-oracle distinguisher
making at most `q` cipher queries and `p` primitive permutation queries at block length `n` has
distinguishing advantage at most `2 * q * p / 2 ^ n`. -/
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
([EvenMansour1997]; [BonehShoup2023], Theorem 4.14): every word-oracle distinguisher making at most
`q` cipher queries and `p` primitive permutation queries at block length `n` has distinguishing
advantage at most `2 * q * p / 2 ^ n`. -/
theorem indistinguishableWithin_twoKey_callBudgets :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (evenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      WithinCallBudgets evenMansourBound := by
  intro n r adversary hw
  rw [← NNReal.coe_le_coe]
  simpa [evenMansourBound] using
    advantage_evenMansourWordRealGame_evenMansourWordIdealGame_le adversary n r.1 r.2 hw

/-- **Concrete `(t, q, p, ε)` SPRP security of single-key Even–Mansour**: the advantage bound
`2 * q * p / 2 ^ n` holds uniformly for all `t`-step oracle machines and is independent of `t`. -/
theorem indistinguishableWithin_singleKey_timeAndCallBudgets :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      WithinTimeAndCallBudgets (fun n r => evenMansourBound n r.2) :=
  fun n r adversary hw => indistinguishableWithin_singleKey_callBudgets n r.2 adversary hw.2

/-- **Concrete `(t, q, p, ε)` SPRP security of two-key Even–Mansour**: the advantage bound
`2 * q * p / 2 ^ n` holds uniformly for all `t`-step oracle machines and is independent of `t`. -/
theorem indistinguishableWithin_twoKey_timeAndCallBudgets :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (evenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      WithinTimeAndCallBudgets (fun n r => evenMansourBound n r.2) :=
  fun n r adversary hw => indistinguishableWithin_twoKey_callBudgets n r.2 adversary hw.2

/-- **Total-query concrete SPRP security of single-key Even–Mansour**: any distinguisher making at
most `Q` combined cipher and primitive queries has advantage at most `2 * Q ^ 2 / 2 ^ n`. -/
theorem indistinguishableWithin_singleKey_queries :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      Game.WithinQueries (fun n Q => evenMansourBound n (Q, Q)) :=
  fun n Q adversary hQ =>
    indistinguishableWithin_singleKey_callBudgets n (Q, Q) adversary
      (IsWordCallBounded.of_isQueryBounded hQ)

/-- **Total-query concrete SPRP security of two-key Even–Mansour**: any distinguisher making at
most `Q` combined cipher and primitive queries has advantage at most `2 * Q ^ 2 / 2 ^ n`. -/
theorem indistinguishableWithin_twoKey_queries :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (evenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      Game.WithinQueries (fun n Q => evenMansourBound n (Q, Q)) :=
  fun n Q adversary hQ =>
    indistinguishableWithin_twoKey_callBudgets n (Q, Q) adversary
      (IsWordCallBounded.of_isQueryBounded hQ)

/-- **Concrete `(t, Q, ε)` SPRP security of single-key Even–Mansour** under
`Game.WithinTimeAndQueries`. -/
theorem indistinguishableWithin_singleKey_timeAndQueries :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) (fun n r => evenMansourBound n (r.2, r.2)) :=
  fun n r adversary hw => indistinguishableWithin_singleKey_queries n r.2 adversary hw.2

/-- **Concrete `(t, Q, ε)` SPRP security of two-key Even–Mansour** under
`Game.WithinTimeAndQueries`. -/
theorem indistinguishableWithin_twoKey_timeAndQueries :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (evenMansourWordRealGame adversary n))
      (fun adversary n => ProbComp.eval (evenMansourWordIdealGame adversary n))
      (Game.WithinTimeAndQueries encBool) (fun n r => evenMansourBound n (r.2, r.2)) :=
  fun n r adversary hw => indistinguishableWithin_twoKey_queries n r.2 adversary hw.2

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

/-! ### Zero-query boundary identities -/

/-- A distinguisher making zero cipher queries has exact advantage `0` against single-key
Even–Mansour. -/
theorem advantage_singleKey_eq_zero_of_zero_cipher (adversary : EvenMansourDistinguisher)
    (n p : ℕ) (hcall : IsWordCallBounded (adversary n []) 0 p) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (ProbComp.eval (evenMansourWordIdealGame adversary n)) = 0 :=
  le_antisymm
    (by simpa using indistinguishableWithin_singleKey_callBudgets n (0, p) adversary hcall)
    zero_le

/-- A distinguisher making zero primitive permutation queries has exact advantage `0` against
single-key Even–Mansour. -/
theorem advantage_singleKey_eq_zero_of_zero_perm (adversary : EvenMansourDistinguisher)
    (n q : ℕ) (hcall : IsWordCallBounded (adversary n []) q 0) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adversary n))
      (ProbComp.eval (evenMansourWordIdealGame adversary n)) = 0 :=
  le_antisymm
    (by simpa using indistinguishableWithin_singleKey_callBudgets n (q, 0) adversary hcall)
    zero_le

/-- A distinguisher making zero cipher queries has exact advantage `0` against two-key
Even–Mansour. -/
theorem advantage_twoKey_eq_zero_of_zero_cipher (adversary : EvenMansourDistinguisher)
    (n p : ℕ) (hcall : IsWordCallBounded (adversary n []) 0 p) :
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adversary n))
      (ProbComp.eval (evenMansourWordIdealGame adversary n)) = 0 :=
  le_antisymm
    (by simpa using indistinguishableWithin_twoKey_callBudgets n (0, p) adversary hcall)
    zero_le

/-- A distinguisher making zero primitive permutation queries has exact advantage `0` against
two-key Even–Mansour. -/
theorem advantage_twoKey_eq_zero_of_zero_perm (adversary : EvenMansourDistinguisher)
    (n q : ℕ) (hcall : IsWordCallBounded (adversary n []) q 0) :
    Game.advantage (ProbComp.eval (evenMansourWordRealGame adversary n))
      (ProbComp.eval (evenMansourWordIdealGame adversary n)) = 0 :=
  le_antisymm
    (by simpa using indistinguishableWithin_twoKey_callBudgets n (q, 0) adversary hcall)
    zero_le

/-! ### Concrete-to-asymptotic recovery -/

/-- For any polynomially bounded cipher and primitive query schedules `Q_e, Q_π : ℕ → ℕ`, the
concrete Even–Mansour error surface `evenMansourBound n (Q_e n, Q_π n)` is negligible. -/
theorem negligible_evenMansourBound {Q_e Q_π : ℕ → ℕ}
    (hQ_e : PolynomiallyBounded Q_e) (hQ_π : PolynomiallyBounded Q_π) :
    Negligible (fun n => evenMansourBound n (Q_e n, Q_π n)) := by
  have hle : ∀ n, ((evenMansourBound n (Q_e n, Q_π n) : ℝ≥0) : ℝ) ≤
      2 * (Q_e n : ℝ) * (Q_π n : ℝ) / (2 : ℝ) ^ n := fun n => by
    simp [evenMansourBound]
  negligible using hle

/-- Recover asymptotic `IsOraclePPT` indistinguishability of any Even–Mansour game pair directly
from a concrete `WithinCallBudgets` bound that is negligible along every polynomial query-budget
schedule. -/
theorem indistinguishable_of_withinCallBudgets
    {real ideal : EvenMansourDistinguisher → ℕ → Game} {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hconc : Game.IndistinguishableWithin real ideal WithinCallBudgets ε)
    (hneg : ∀ Q_e Q_π : ℕ → ℕ, PolynomiallyBounded Q_e → PolynomiallyBounded Q_π →
      Negligible (fun n => ε n (Q_e n, Q_π n))) :
    Game.Indistinguishable real ideal (IsOraclePPT encBool) :=
  Game.Indistinguishable.of_queryBounded (fun n Q => ε n (Q, Q))
    (fun n Q adversary hQ => hconc n (Q, Q) adversary (IsWordCallBounded.of_isQueryBounded hQ))
    (fun Q hQ => hneg Q Q hQ hQ)

/-! ### Concrete numerical parameter instantiations -/

/-- **128-bit single-key Even–Mansour concrete bound (asymmetric budget)**: with at most `2 ^ 40`
cipher queries and `2 ^ 60` primitive permutation queries on 128-bit blocks, the SPRP advantage is
at most `1 / 2 ^ 27`. -/
theorem singleKey_128bit_bound (adversary : EvenMansourDistinguisher)
    (hcall : IsWordCallBounded (adversary 128 []) (2 ^ 40) (2 ^ 60)) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adversary 128))
      (ProbComp.eval (evenMansourWordIdealGame adversary 128)) ≤ 1 / (2 : ℝ≥0) ^ 27 := by
  have h := indistinguishableWithin_singleKey_callBudgets 128 (2 ^ 40, 2 ^ 60) adversary hcall
  rwa [evenMansourBound_two_pow (by omega : 40 + 60 + 1 ≤ 128)] at h

/-- **128-bit single-key Even–Mansour concrete bound (balanced budget)**: with at most `2 ^ 48`
cipher queries and `2 ^ 48` primitive permutation queries on 128-bit blocks, the SPRP advantage is
at most `1 / 2 ^ 31`. -/
theorem singleKey_128bit_balanced_bound (adversary : EvenMansourDistinguisher)
    (hcall : IsWordCallBounded (adversary 128 []) (2 ^ 48) (2 ^ 48)) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adversary 128))
      (ProbComp.eval (evenMansourWordIdealGame adversary 128)) ≤ 1 / (2 : ℝ≥0) ^ 31 := by
  have h := indistinguishableWithin_singleKey_callBudgets 128 (2 ^ 48, 2 ^ 48) adversary hcall
  rwa [evenMansourBound_two_pow (by omega : 48 + 48 + 1 ≤ 128)] at h

/-- **256-bit single-key Even–Mansour concrete bound**: with at most `2 ^ 64` cipher queries and
`2 ^ 128` primitive permutation queries on 256-bit blocks, the SPRP advantage is at most
`1 / 2 ^ 63`. -/
theorem singleKey_256bit_bound (adversary : EvenMansourDistinguisher)
    (hcall : IsWordCallBounded (adversary 256 []) (2 ^ 64) (2 ^ 128)) :
    Game.advantage (ProbComp.eval (singleKeyEvenMansourWordRealGame adversary 256))
      (ProbComp.eval (evenMansourWordIdealGame adversary 256)) ≤ 1 / (2 : ℝ≥0) ^ 63 := by
  have h := indistinguishableWithin_singleKey_callBudgets 256 (2 ^ 64, 2 ^ 128) adversary hcall
  rwa [evenMansourBound_two_pow (by omega : 64 + 128 + 1 ≤ 256)] at h

/-! ### Non-vacuity and concrete `(1, 1)`-query separation witnesses -/

/-- Explicit `(1, 1)`-query word-oracle distinguisher querying the all-zero `n`-bit block on the
forward cipher and forward primitive permutation channels and testing equality of the two `n`-bit
replies. -/
@[expose] noncomputable def singleKeyOneBitDistinguisher : EvenMansourDistinguisher :=
  fun n _ => do
    let zero := List.replicate n false
    let yE ← List.take n <$>
      ProbOracleComp.query (spec := fun _ : (Bool × Bool) × List Bool => List Bool)
        ((false, false), zero)
    let yP ← List.take n <$>
      ProbOracleComp.query (spec := fun _ : (Bool × Bool) × List Bool => List Bool)
        ((true, false), zero)
    pure (decide (yE = yP))

/-- `singleKeyOneBitDistinguisher` makes at most `1` cipher query and `1` primitive permutation
query at every parameter `n`. -/
theorem isWordCallBounded_singleKeyOneBitDistinguisher (n : ℕ) :
    IsWordCallBounded (singleKeyOneBitDistinguisher n []) 1 1 := by
  have hcost (c : (Bool × Bool) × List Bool → ℕ) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) (singleKeyOneBitDistinguisher n [])
        (c ((false, false), List.replicate n false) +
          c ((true, false), List.replicate n false)) := by
    unfold singleKeyOneBitDistinguisher
    have hq (channel : Bool) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
        (List.take n <$> ProbOracleComp.query
          (spec := fun _ : (Bool × Bool) × List Bool => List Bool)
          ((channel, false), List.replicate n false))
        (c ((channel, false), List.replicate n false)) := by
      simpa only [map_eq_bind_pure_comp, Function.comp_def, Nat.add_zero] using
        (ProbOracleComp.isCostBounded_query c ((channel, false), List.replicate n false)).bind
          fun _ => .pure _ 0
    refine (hq false).bind fun yE => ?_
    simpa only [Nat.add_zero] using (hq true).bind fun yP => .pure (decide (yE = yP)) 0
  exact ⟨by simpa [wordCipherCost] using hcost wordCipherCost,
    by simpa [wordPermCost] using hcost wordPermCost⟩

/-- `singleKeyOneBitDistinguisher` is uniform strict oracle-PPT. -/
theorem isOraclePPT_singleKeyOneBitDistinguisher :
    IsOraclePPT encBool singleKeyOneBitDistinguisher := by
  let EIn := encProd encUnary encBits
  have hzero : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      EIn encBits := by
    change ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
      (encProd encUnary encBits) encBits
    fun_prop
  have hq₁ : IsOraclePPTOn EIn encBits (fun p : ℕ × List Bool =>
      List.take p.1 <$> ProbOracleComp.query
        (spec := fun _ : (Bool × Bool) × List Bool => List Bool)
        ((false, false), List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take (false, false) hzero (by fun_prop)
  have hq₂ : IsOraclePPTOn (encProd EIn encBits) encBits (fun p : (ℕ × List Bool) × List Bool =>
      List.take p.1.1 <$> ProbOracleComp.query
        (spec := fun _ : (Bool × Bool) × List Bool => List Bool)
        ((true, false), List.replicate p.1.1 false)) :=
    IsOraclePPTOn.query_take (true, false)
      (hzero.comp (ComputableInPolyTime.fst EIn encBits)) (by fun_prop)
  have hcmp : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      decide (p.1.2 = p.2)) (encProd (encProd EIn encBits) encBits) encBool :=
    .decide_eq' ((ComputableInPolyTime.snd EIn encBits).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  unfold singleKeyOneBitDistinguisher
  refine (hq₁.bind_with
    (second := fun p yE => (fun yP => decide (yE = yP)) <$>
      (List.take p.1 <$> ProbOracleComp.query
        (spec := fun _ : (Bool × Bool) × List Bool => List Bool)
        ((true, false), List.replicate p.1 false)))
    (hq₂.map_with hcmp)).congr (fun p => ?_) |>.isOraclePPT
  simp [bind_pure_comp]

/-- On 1-bit blocks (`BitString 1`), every permutation commutes with XOR, so single-key
Even–Mansour collapses to the underlying permutation `π`. -/
theorem singleKeyEvenMansourEquiv_bitString_one (π : Equiv.Perm (BitString 1))
    (k x : BitString 1) :
    singleKeyEvenMansourEquiv π k x = π x := by
  funext i
  rw [Subsingleton.elim i 0]
  have hneq : ∀ a b : BitString 1, a ≠ b ↔ a 0 ≠ b 0 := by
    intro a b
    constructor
    · intro hab h0; apply hab; funext j; rw [Subsingleton.elim j 0]; exact h0
    · intro h0 hab; exact h0 (congrFun hab 0)
  simp only [singleKeyEvenMansourEquiv, evenMansourEquiv_apply, Pi.add_apply, Bool.add_eq_xor]
  by_cases hk : k 0 = false
  · have hkx : x + k = x := by
      funext j; rw [Subsingleton.elim j 0]; simp [hk, Bool.add_eq_xor]
    simp [hk, hkx]
  · have hne : x + k ≠ x := (hneq _ _).mpr (by
      cases hx : x 0 <;> simp [hk, hx, Bool.add_eq_xor])
    have hπne : π (x + k) 0 ≠ π x 0 := (hneq _ _).mp (π.injective.ne hne)
    cases hk' : k 0 <;> cases h1 : π (x + k) 0 <;> cases h2 : π x 0 <;> simp_all

/-- Explicit `(1, 1)`-query typed randomized distinguisher comparing `E(0)` and `π(0)`. -/
@[expose] noncomputable def singleKeyOneBitProbDistinguisher (n : ℕ) :
    ProbOracleComp (EvenMansourSpec (BitString n)) Bool := do
  let yE ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inl (.forward 0))
  let yP ← ProbOracleComp.query (spec := EvenMansourSpec (BitString n)) (Sum.inr (.forward 0))
  pure (decide (yE = yP))

/-- `singleKeyOneBitProbDistinguisher` makes at most `1` cipher query and `1` primitive
permutation query at every parameter `n`. -/
theorem isProbCallBounded_singleKeyOneBitProbDistinguisher (n : ℕ) :
    IsProbCallBounded (singleKeyOneBitProbDistinguisher n) 1 1 := by
  have hcost (c : RandomPermutation.PermQuery (BitString n) ⊕
      RandomPermutation.PermQuery (BitString n) → ℕ) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) (singleKeyOneBitProbDistinguisher n)
        (c (Sum.inl (.forward 0)) + c (Sum.inr (.forward 0))) := by
    unfold singleKeyOneBitProbDistinguisher
    refine (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
      (Sum.inl (.forward 0))).bind fun yE => ?_
    simpa only [Nat.add_zero] using
      (ProbOracleComp.isCostBounded_query (spec := EvenMansourSpec (BitString n)) c
        (Sum.inr (.forward 0))).bind fun yP => .pure (decide (yE = yP)) 0
  exact ⟨by simpa [cipherCost] using hcost cipherCost,
    by simpa [permCost] using hcost permCost⟩

private theorem eval_perm_apply_uniform {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (x : G) :
    (PMF.uniformOfFintype (Equiv.Perm G)).map (fun π => π x) = PMF.uniformOfFintype G := by
  ext y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun π : Equiv.Perm G => y = π x)).card * Fintype.card G =
      Fintype.card (Equiv.Perm G) := by
    let fiber (z : G) := Finset.univ.filter (fun π : Equiv.Perm G => z = π x)
    have heq (z : G) : (fiber z).card = (fiber y).card := by
      refine Finset.card_bij (fun π _ => Equiv.swap z y * π) ?_ ?_ ?_
      · intro π hπ
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [← hπ]
      · intro π₁ _ π₂ _ h; exact mul_left_cancel h
      · intro π hπ
        refine ⟨Equiv.swap z y * π, ?_, by simp [← mul_assoc]⟩
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [← hπ]
    have hsum : ∑ z : G, (fiber z).card = Fintype.card (Equiv.Perm G) := by
      simp_rw [fiber, Finset.card_filter]
      rw [Finset.sum_comm]
      simp [Finset.card_univ]
    simpa [Finset.sum_const, smul_eq_mul, mul_comm, heq] using hsum
  have hpos : (Fintype.card (Equiv.Perm G) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm G)
  have htop : (Fintype.card (Equiv.Perm G) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hG0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  have hGtop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcast : ((Finset.univ.filter (fun π : Equiv.Perm G => y = π x)).card : ℝ≥0∞) *
      (Fintype.card G : ℝ≥0∞) = (Fintype.card (Equiv.Perm G) : ℝ≥0∞) := by
    exact_mod_cast hcard
  calc ((Finset.univ.filter (fun π : Equiv.Perm G => y = π x)).card : ℝ≥0∞) *
        (Fintype.card (Equiv.Perm G) : ℝ≥0∞)⁻¹
      = ((Finset.univ.filter (fun π : Equiv.Perm G => y = π x)).card : ℝ≥0∞) *
          ((Fintype.card G : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹) *
          (Fintype.card (Equiv.Perm G) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hG0 hGtop, mul_one]
    _ = (((Finset.univ.filter (fun π : Equiv.Perm G => y = π x)).card : ℝ≥0∞) *
          (Fintype.card G : ℝ≥0∞)) * (Fintype.card (Equiv.Perm G) : ℝ≥0∞)⁻¹ *
          (Fintype.card G : ℝ≥0∞)⁻¹ := by ring
    _ = (Fintype.card G : ℝ≥0∞)⁻¹ := by
        rw [hcast, ENNReal.mul_inv_cancel hpos htop, one_mul]

private theorem eval_singleKeyOneBitProbDistinguisher_real_one :
    singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1) = PMF.pure true := by
  simp only [pmf_norm, singleKeyEvenMansourProbRealGame, singleKeyOneBitProbDistinguisher,
    evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm,
    singleKeyEvenMansourEquiv_bitString_one, decide_true, PMF.bind_const]

private theorem eval_singleKeyOneBitProbDistinguisher_ideal_one :
    (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) true = 2⁻¹ := by
  have hstep : evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1) =
      (PMF.uniformOfFintype (BitString 1)).bind fun a =>
        (PMF.uniformOfFintype (BitString 1)).bind fun b =>
          PMF.pure (decide (a = b)) := by
    simp only [pmf_norm, evenMansourProbIdealGame, singleKeyOneBitProbDistinguisher,
      evalProbTwoPerms, OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, evalTwoPermsQuery, RandomPermutation.evalPerm]
    rw [← eval_perm_apply_uniform (0 : BitString 1), PMF.bind_map]
    congr 1 with E : 1
    simp only [Function.comp_apply, PMF.bind_map]
    rfl
  rw [hstep, PMF.bind_apply]
  have hinner (a : BitString 1) :
      ((PMF.uniformOfFintype (BitString 1)).bind fun b => PMF.pure (decide (a = b))) true =
        (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.uniformOfFintype_bind_decide_eq_apply_true (α := BitString 1) a]
    simp [BitString]
  simp only [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Concrete `(1, 1)`-query non-vacuity separation**: at `n = 1`,
`singleKeyOneBitProbDistinguisher` achieves exact distinguishing advantage `1 / 2` between
`singleKeyEvenMansourProbRealGame` and `evenMansourProbIdealGame`. -/
theorem advantage_singleKeyOneBitProbDistinguisher_one :
    Game.advantage (singleKeyEvenMansourProbRealGame (singleKeyOneBitProbDistinguisher 1))
      (evenMansourProbIdealGame (singleKeyOneBitProbDistinguisher 1)) = 1 / 2 := by
  apply NNReal.eq
  rw [Game.coe_advantage]
  unfold Game.succProbability
  rw [eval_singleKeyOneBitProbDistinguisher_real_one, PMF.pure_apply_self, ENNReal.toNNReal_one,
    eval_singleKeyOneBitProbDistinguisher_ideal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  norm_num

/-- Any concrete `(q, p)` security bound for typed single-key Even–Mansour with
`ε 1 (1, 1) < 1 / 2` is false, witnessed by `singleKeyOneBitProbDistinguisher`. -/
theorem not_indistinguishableWithin_singleKeyProb_of_lt_half {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hε : ε 1 (1, 1) < 1 / 2) :
    ¬ Game.IndistinguishableWithin
        (fun program n => singleKeyEvenMansourProbRealGame (program n))
        (fun program n => evenMansourProbIdealGame (program n))
        WithinProbCallBudgets ε := by
  intro h
  have hle := h 1 (1, 1) singleKeyOneBitProbDistinguisher
    (isProbCallBounded_singleKeyOneBitProbDistinguisher 1)
  rw [advantage_singleKeyOneBitProbDistinguisher_one] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.EvenMansour
