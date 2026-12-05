/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.MAC.VerificationQueries
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete resource transfers for PRF-based MACs and verification queries

This module provides finite `(q, ε)` query-budget transfers and conditional reduction-side
time-and-query helper steps over `Cslib.Crypto.Game.SuccWithin` and
`Cslib.Crypto.Game.IndistinguishableWithin` for `prfMACOver`, `prfMAC`, and `MACScheme.SUFCMAVq`.

**Finite-transfer scope (`#5285`, `#11120`):** The `…_queries` theorems bound only external oracle
queries with unbounded finite control / runtime. Because a length-preserving PRF with `n`-bit keys
has distinguishing error at least `1 - 2 ^ (-n)` at `2` queries under query-only budgets, the
computational `hPRF` premises can only hold with non-negligible `ε` (`≥ 1 - 2 ^ (-n)`, making the
MAC bound `≥ 1` for `q ≥ 1`) until the shared description-budget infrastructure (`#5285`) exists.
They are therefore finite conditional resource transfers rather than standalone concrete
computational security theorems; genuine unconditional instantiations come from
information-theoretic primitives (truly random functions or zero-signing-query `secretKeyTagMAC`).

Genuine query-budget transfer theorems bound the outer forger's external query count
(`IsQueryBounded` or `WithinVqQueries`), tracking exact query overheads (`q + 1` for the final PRF
tag check in `macToPrfOnDistinguisher` / `macToPrfDistinguisher`, `q.signQueries` for
`vqToSufForger`, and `q.signQueries + q.verifyQueries` for `vqMacToPrfDistinguisher`).

The time-and-query helper lemmas (`…_of_reduction_le`) take an explicit `Game.WithinOracleTime`
bound on the constructed reduction (`PrfMacOverWithinReduction`, `PrfMacWithinReduction`,
`VqSufWithinReduction`, `VqPrfMacWithinReduction`), using named resource-budget structures
`TimeQueryBudget`, `VqQueryBudget`, and `VqReductionBudget`. Because that predicate lives inside
the admitted class, they are conditional algebraic reduction steps rather than standalone security
theorems (`#11131`); for uniform asymptotic `IsOraclePPT` security, use
`CslibFrontier.Crypto.Computational.MAC` and
`CslibFrontier.Crypto.Computational.MAC.VerificationQueries`.

## Main definitions

* `Cslib.Crypto.TimeQueryBudget`, `Cslib.Crypto.VqQueryBudget`,
  `Cslib.Crypto.VqReductionBudget`: named concrete query and reduction-time resource records.
* `Cslib.Crypto.WithinVqQueries`: separate signing-query and verification-query budgets for
  `VqForger`.
* `Cslib.Crypto.PrfMacOverWithinReduction`, `Cslib.Crypto.PrfMacWithinReduction`,
  `Cslib.Crypto.VqSufWithinReduction`, `Cslib.Crypto.VqPrfMacWithinReduction`: reduction-side
  resource predicates bounding the constructed reduction's oracle runtime together with the outer
  forger's queries.

## Main results

* `Cslib.Crypto.sufCma_prfMACOver_succWithin_queries`,
  `Cslib.Crypto.eufCma_prfMACOver_succWithin_queries`: query-bounded concrete `SUFCMA` and
  `EUFCMA` bounds for `prfMACOver` (`ε_PRF n (q + 1) + 1 / 2 ^ outLen n`).
* `Cslib.Crypto.sufCma_prfMAC_succWithin_queries`,
  `Cslib.Crypto.eufCma_prfMAC_succWithin_queries`: query-bounded concrete `SUFCMA` and `EUFCMA`
  bounds for `prfMAC` (`ε_PRF n (q + 1) + 1 / 2 ^ n`).
* `Cslib.Crypto.eufCma_succWithin_of_sufCma`,
  `Cslib.Crypto.sufCma_succWithin_iff_eufCma_of_unique_tag`,
  `Cslib.Crypto.sufCma_prfMAC_succWithin_iff_eufCma`: resource-parametric `EUFCMA`/`SUFCMA`
  equivalences.
* `Cslib.Crypto.sufCmaVq_succWithin_withinQueries_add`,
  `Cslib.Crypto.sufCmaVq_succWithin_withinQueries`: query-bounded `SUFCMAVq`-to-`SUFCMA` transfers
  with `q.verifyQueries * ε_SUF + q.verifyQueries / 2 ^ width n` and exact divisibility.
* `Cslib.Crypto.sufCmaVq_prfMAC_succWithin_queries`: tight query-bounded `SUFCMAVq` bound for
  `prfMAC` (`ε_PRF n (q.signQueries + q.verifyQueries) + q.verifyQueries / 2 ^ n`).
* `Cslib.Crypto.sufCma_prfMACOver_succWithin_of_reduction_le`,
  `Cslib.Crypto.eufCma_prfMACOver_succWithin_of_reduction_le`,
  `Cslib.Crypto.sufCma_prfMAC_succWithin_of_reduction_le`,
  `Cslib.Crypto.eufCma_prfMAC_succWithin_of_reduction_le`,
  `Cslib.Crypto.sufCmaVq_succWithin_add_of_reduction_le`,
  `Cslib.Crypto.sufCmaVq_succWithin_of_reduction_le`,
  `Cslib.Crypto.sufCmaVq_prfMAC_succWithin_of_reduction_le`: conditional reduction-side time-and-
  query helper steps.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.2 (Theorem 6.1, pp. 220–223), Section 6.3 (Theorem 6.2, p. 224), and Section 6.14
  (Exercise 6.2, p. 246).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Named concrete resource budgets and reduction predicates -/

/-- Named concrete resource budget tracking the constructed reduction's oracle halting step bound
`redTime` together with the outer forger's external query limit `queries`. -/
structure TimeQueryBudget where
  /-- Oracle halting step bound on the constructed reduction. -/
  redTime : ℕ
  /-- Query limit on the outer forger. -/
  queries : ℕ

/-- Named concrete query budget separating signing queries and verification queries for a
`VqForger`. -/
structure VqQueryBudget where
  /-- Signing-query limit `(false, msg)`. -/
  signQueries : ℕ
  /-- Verification-query limit `(true, raw)`. -/
  verifyQueries : ℕ

/-- Named concrete resource budget tracking the constructed reduction's oracle halting step bound
`redTime` together with separate signing and verification query limits for a `VqForger`. -/
structure VqReductionBudget where
  /-- Oracle halting step bound on the constructed reduction. -/
  redTime : ℕ
  /-- Signing-query limit `(false, msg)` on the outer `VqForger`. -/
  signQueries : ℕ
  /-- Verification-query limit `(true, raw)` on the outer `VqForger`. -/
  verifyQueries : ℕ

/-- Concrete signing- and verification-query budget on `adversary n []`. -/
@[expose] def WithinVqQueries (n : ℕ) (q : VqQueryBudget) (adversary : VqForger) : Prop :=
  IsWordSigningQueryBounded (adversary n []) q.signQueries ∧
    IsWordVerificationQueryBounded (adversary n []) q.verifyQueries

/-- A combined total query budget `q` on `adversary n []` induces `WithinVqQueries n ⟨q, q⟩`. -/
theorem WithinVqQueries.of_isQueryBounded {adversary : VqForger} {n q : ℕ}
    (hQ : (adversary n []).IsQueryBounded q) : WithinVqQueries n ⟨q, q⟩ adversary :=
  ⟨IsWordSigningQueryBounded.of_isQueryBounded hQ,
    IsWordVerificationQueryBounded.of_isQueryBounded hQ⟩

/-- Reduction-side `(redTime, queries)` predicate for `prfMACOver`: bounds `Game.WithinOracleTime`
of the constructed PRF distinguisher `macToPrfOnDistinguisher` by `r.redTime` and the outer
forger's signing queries by `r.queries`. -/
@[expose] def PrfMacOverWithinReduction (inLen outLen : ℕ → ℕ) (n : ℕ) (r : TimeQueryBudget)
    (adversary : Forger) : Prop :=
  Game.WithinOracleTime encBool n r.redTime
      (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary) ∧
    (adversary n []).IsQueryBounded r.queries

/-- Reduction-side `(redTime, queries)` predicate for `prfMAC`: bounds `Game.WithinOracleTime` of
the constructed PRF distinguisher `macToPrfDistinguisher` by `r.redTime` and the outer forger's
signing queries by `r.queries`. -/
@[expose] def PrfMacWithinReduction (n : ℕ) (r : TimeQueryBudget) (adversary : Forger) : Prop :=
  Game.WithinOracleTime encBool n r.redTime (macToPrfDistinguisher adversary) ∧
    (adversary n []).IsQueryBounded r.queries

/-- Reduction-side resource predicate for `MACScheme.vqToSufForger`: bounds
`Game.WithinOracleTime` of `M.vqToSufForger tagBound width Qv adversary` by `r.redTime` and the
outer `VqForger`'s signing/verification queries by `r.signQueries` and `r.verifyQueries`. -/
@[expose] def VqSufWithinReduction (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    (n : ℕ) (r : VqReductionBudget) (adversary : VqForger) : Prop :=
  Game.WithinOracleTime (encProd encBits encBits) n r.redTime
      (M.vqToSufForger tagBound width Qv adversary) ∧
    IsWordSigningQueryBounded (adversary n []) r.signQueries ∧
    IsWordVerificationQueryBounded (adversary n []) r.verifyQueries

/-- Reduction-side resource predicate for `vqMacToPrfDistinguisher`: bounds
`Game.WithinOracleTime` of `vqMacToPrfDistinguisher adversary` by `r.redTime` and the outer
`VqForger`'s signing/verification queries by `r.signQueries` and `r.verifyQueries`. -/
@[expose] def VqPrfMacWithinReduction (n : ℕ) (r : VqReductionBudget)
    (adversary : VqForger) : Prop :=
  Game.WithinOracleTime encBool n r.redTime (vqMacToPrfDistinguisher adversary) ∧
    IsWordSigningQueryBounded (adversary n []) r.signQueries ∧
    IsWordVerificationQueryBounded (adversary n []) r.verifyQueries

/-! ### Section 1: Concrete security for `prfMACOver` (`macToPrfOnDistinguisher`) -/

/-- Finite query-budget `SUFCMA` transfer for `prfMACOver`: a forger making at most `q` signing
queries reduces to `macToPrfOnDistinguisher` making at most `q + 1` PRF queries (`+ 1` for the
final candidate-tag verification), giving `ε_PRF n (q + 1) + 1 / 2 ^ outLen n`. Note (`#5285`,
`#11120`): under query-only budgets with unbounded runtime, a length-preserving keyed PRF has error
`≥ 1 - 2 ^ (-n)` at `2` queries, so this is a finite query transfer until description budgets
exist. -/
theorem sufCma_prfMACOver_succWithin_queries {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hinLen : Turing.MultiTapeTM.ComputableInPolyTime inLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame inLen family D n).eval)
      (fun D n => (prfIdealGame inLen outLen D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMACOver inLen hinLen family hpoly).sufCmaGame adversary n).eval)
      (fun n q adversary => (adversary n []).IsQueryBounded q)
      (fun n q => ε n (q + 1) + 1 / 2 ^ outLen n) := by
  intro n q adversary hQ
  have hRed := hPRF n (q + 1)
    (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary)
    (isQueryBounded_macToPrfOnDistinguisher _ outLen adversary hQ)
  exact (succProbability_sufCmaGame_prfMACOver_le hinLen hpoly hlen adversary n).trans
    (by dsimp only; gcongr)

/-- Finite query-budget `EUFCMA` transfer for `prfMACOver` (`ε_PRF n (q + 1) + 1 / 2 ^ outLen n`),
with the same query-only unbounded-runtime caveat (`#5285`, `#11120`) as
`sufCma_prfMACOver_succWithin_queries`. -/
theorem eufCma_prfMACOver_succWithin_queries {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hinLen : Turing.MultiTapeTM.ComputableInPolyTime inLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame inLen family D n).eval)
      (fun D n => (prfIdealGame inLen outLen D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMACOver inLen hinLen family hpoly).eufCmaGame adversary n).eval)
      (fun n q adversary => (adversary n []).IsQueryBounded q)
      (fun n q => ε n (q + 1) + 1 / 2 ^ outLen n) :=
  fun n q adversary hQ =>
    ((prfMACOver inLen hinLen family hpoly).succProbability_eufCmaGame_le_sufCmaGame
      adversary n).trans
      (sufCma_prfMACOver_succWithin_queries hinLen hpoly hlen hPRF n q adversary hQ)

/-- Conditional reduction step (helper, not a security theorem): given `PrfMacOverWithinReduction`
(bounding `macToPrfOnDistinguisher`'s oracle runtime by `r.redTime` and the forger's queries by
`r.queries`), transfers a concrete `(Game.WithinTimeAndQueries, ε)` PRF bound to
`prfMACOver.sufCmaGame`. For uniform asymptotic `IsOraclePPT` security, use
`PseudorandomFunctionOver.sufCma_prfMACOver` in `CslibFrontier/Crypto/Computational/MAC.lean`. -/
theorem sufCma_prfMACOver_succWithin_of_reduction_le {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hinLen : Turing.MultiTapeTM.ComputableInPolyTime inLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame inLen family D n).eval)
      (fun D n => (prfIdealGame inLen outLen D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMACOver inLen hinLen family hpoly).sufCmaGame adversary n).eval)
      (PrfMacOverWithinReduction inLen outLen)
      (fun n r => ε n (r.redTime, r.queries + 1) + 1 / 2 ^ outLen n) := by
  intro n r adversary ⟨hT, hQ⟩
  have hRed := hPRF n (r.redTime, r.queries + 1)
    (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary)
    ⟨hT, isQueryBounded_macToPrfOnDistinguisher _ outLen adversary hQ⟩
  exact (succProbability_sufCmaGame_prfMACOver_le hinLen hpoly hlen adversary n).trans
    (by dsimp only; gcongr)

/-- Conditional reduction step (helper, not a security theorem): `EUFCMA` corollary of
`sufCma_prfMACOver_succWithin_of_reduction_le` over `PrfMacOverWithinReduction`. -/
theorem eufCma_prfMACOver_succWithin_of_reduction_le {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hinLen : Turing.MultiTapeTM.ComputableInPolyTime inLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = inLen key.length →
      (family key query).length = outLen key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame inLen family D n).eval)
      (fun D n => (prfIdealGame inLen outLen D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMACOver inLen hinLen family hpoly).eufCmaGame adversary n).eval)
      (PrfMacOverWithinReduction inLen outLen)
      (fun n r => ε n (r.redTime, r.queries + 1) + 1 / 2 ^ outLen n) :=
  fun n r adversary hW =>
    ((prfMACOver inLen hinLen family hpoly).succProbability_eufCmaGame_le_sufCmaGame
      adversary n).trans
      (sufCma_prfMACOver_succWithin_of_reduction_le hinLen hpoly hlen hPRF n r adversary hW)

/-! ### Section 2: Concrete security for `prfMAC` and general `MACScheme` bridges -/

/-- Finite query-budget `SUFCMA` transfer for `prfMAC`: a forger making at most `q` signing queries
reduces to `macToPrfDistinguisher` making at most `q + 1` PRF queries (`+ 1` for the final
candidate-tag check), giving `ε_PRF n (q + 1) + 1 / 2 ^ n`. Note (`#5285`, `#11120`): under
query-only budgets with unbounded runtime, a length-preserving keyed PRF has error `≥ 1 - 2 ^ (-n)`
at `2` queries, so this is a finite query transfer until description budgets exist. -/
theorem sufCma_prfMAC_succWithin_queries {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMAC family hpoly).sufCmaGame adversary n).eval)
      (fun n q adversary => (adversary n []).IsQueryBounded q)
      (fun n q => ε n (q + 1) + 1 / 2 ^ n) := by
  intro n q adversary hQ
  have hRed := hPRF n (q + 1) (macToPrfDistinguisher adversary)
    (isQueryBounded_macToPrfDistinguisher hQ)
  exact (succProbability_sufCmaGame_prfMAC_le hpoly hlen adversary n).trans (by dsimp only; gcongr)

/-- Finite query-budget `EUFCMA` transfer for `prfMAC` (`ε_PRF n (q + 1) + 1 / 2 ^ n`), with the
same query-only unbounded-runtime caveat (`#5285`, `#11120`) as
`sufCma_prfMAC_succWithin_queries`. -/
theorem eufCma_prfMAC_succWithin_queries {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMAC family hpoly).eufCmaGame adversary n).eval)
      (fun n q adversary => (adversary n []).IsQueryBounded q)
      (fun n q => ε n (q + 1) + 1 / 2 ^ n) := by
  intro n q adversary hQ
  dsimp only
  rw [← eval_sufCmaGame_prfMAC hpoly adversary n]
  exact sufCma_prfMAC_succWithin_queries hpoly hlen hPRF n q adversary hQ

/-- Conditional reduction step (helper, not a security theorem): given `PrfMacWithinReduction`
(bounding `macToPrfDistinguisher`'s oracle runtime by `r.redTime` and the forger's queries by
`r.queries`), transfers a concrete `(Game.WithinTimeAndQueries, ε)` PRF bound to
`prfMAC.sufCmaGame`. For uniform asymptotic `IsOraclePPT` security, use
`PseudorandomFunction.sufCma_prfMAC` in `CslibFrontier/Crypto/Computational/MAC.lean`. -/
theorem sufCma_prfMAC_succWithin_of_reduction_le {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMAC family hpoly).sufCmaGame adversary n).eval)
      PrfMacWithinReduction
      (fun n r => ε n (r.redTime, r.queries + 1) + 1 / 2 ^ n) := by
  intro n r adversary ⟨hT, hQ⟩
  have hRed := hPRF n (r.redTime, r.queries + 1) (macToPrfDistinguisher adversary)
    ⟨hT, isQueryBounded_macToPrfDistinguisher hQ⟩
  exact (succProbability_sufCmaGame_prfMAC_le hpoly hlen adversary n).trans (by dsimp only; gcongr)

/-- Conditional reduction step (helper, not a security theorem): `EUFCMA` corollary of
`sufCma_prfMAC_succWithin_of_reduction_le` over `PrfMacWithinReduction`. -/
theorem eufCma_prfMAC_succWithin_of_reduction_le {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMAC family hpoly).eufCmaGame adversary n).eval)
      PrfMacWithinReduction
      (fun n r => ε n (r.redTime, r.queries + 1) + 1 / 2 ^ n) := by
  intro n r adversary hW
  dsimp only
  rw [← eval_sufCmaGame_prfMAC hpoly adversary n]
  exact sufCma_prfMAC_succWithin_of_reduction_le hpoly hlen hPRF n r adversary hW

/-- Any concrete `SUFCMA` bound (`Game.SuccWithin`) on a `MACScheme` transfers directly to a
concrete `EUFCMA` bound with zero overhead. -/
theorem eufCma_succWithin_of_sufCma (M : MACScheme) {Resource : Type*}
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (hSUF : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval) Within ε) :
    Game.SuccWithin (fun adversary n => (M.eufCmaGame adversary n).eval) Within ε :=
  fun n r adversary hW =>
    (M.succProbability_eufCmaGame_le_sufCmaGame adversary n).trans (hSUF n r adversary hW)

/-- For any `MACScheme` with unique valid tags per `(sk, msg)`, concrete `SUFCMA`
(`Game.SuccWithin`) is equivalent to concrete `EUFCMA`. -/
theorem sufCma_succWithin_iff_eufCma_of_unique_tag (M : MACScheme)
    (huniq : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag tag' : List Bool,
      M.verify sk msg tag = true → tag' ∈ (M.sign sk msg).eval.support → tag' = tag)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} :
    Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval) Within ε ↔
      Game.SuccWithin (fun adversary n => (M.eufCmaGame adversary n).eval) Within ε := by
  constructor
  · exact eufCma_succWithin_of_sufCma M
  · intro hEUF n r adversary hW
    rw [M.succProbability_sufCmaGame_eq_eufCmaGame_of_unique_tag huniq adversary n]
    exact hEUF n r adversary hW

/-- For `prfMAC`, concrete `SUFCMA` and concrete `EUFCMA` over `Game.SuccWithin` are identical. -/
theorem sufCma_prfMAC_succWithin_iff_eufCma
    {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    {Resource : Type*} {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0} :
    Game.SuccWithin (fun adversary n => ((prfMAC family hpoly).sufCmaGame adversary n).eval)
        Within ε ↔
      Game.SuccWithin (fun adversary n => ((prfMAC family hpoly).eufCmaGame adversary n).eval)
        Within ε := by
  refine forall_congr' fun n => forall_congr' fun r => forall_congr' fun adversary =>
    forall_congr' fun _ => ?_
  dsimp only
  rw [eval_sufCmaGame_prfMAC]

/-! ### Section 3: Concrete `SUFCMAVq` bounds (Theorem 6.1 and Exercise 6.2) -/

/-- Query-bounded concrete `SUFCMAVq` reduction from `SUFCMA` ([BonehShoup2023], Theorem 6.1,
pp. 221–223) with fair-coin residue bias `q.verifyQueries / 2 ^ width n`: `M.vqToSufForger`
makes at most `q.signQueries` signing queries and achieves
`q.verifyQueries * ε_SUF n q.signQueries + q.verifyQueries / 2 ^ width n`. -/
theorem sufCmaVq_succWithin_withinQueries_add (M : MACScheme) (tagBound width : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun F n => (M.sufCmaGame F n).eval)
      (fun n q F => (F n []).IsQueryBounded q) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      WithinVqQueries
      (fun n q => q.verifyQueries * ε n q.signQueries + q.verifyQueries / 2 ^ width n) := by
  intro n q adversary ⟨hs, hv⟩
  have hRed := hSUF n q.signQueries (M.vqToSufForger tagBound width (fun _ => q.verifyQueries)
    adversary) (M.isQueryBounded_vqToSufForger tagBound width (fun _ => q.verifyQueries) hs)
  exact (M.succProbability_sufCmaVqGame_le_mul_add width (fun _ => q.verifyQueries) (htag n)
    hv).trans (by dsimp only; gcongr)

/-- Query-bounded concrete `SUFCMAVq` reduction from `SUFCMA` without additive residue bias
when `q.verifyQueries = 0 ∨ q.verifyQueries ∣ 2 ^ width n` ([BonehShoup2023], Theorem 6.1). -/
theorem sufCmaVq_succWithin_withinQueries (M : MACScheme) (tagBound width : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun F n => (M.sufCmaGame F n).eval)
      (fun n q F => (F n []).IsQueryBounded q) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      (fun n q adversary => WithinVqQueries n q adversary ∧
        (q.verifyQueries = 0 ∨ q.verifyQueries ∣ 2 ^ width n))
      (fun n q => q.verifyQueries * ε n q.signQueries) := by
  intro n q adversary ⟨⟨hs, hv⟩, hdvd⟩
  have hRed := hSUF n q.signQueries (M.vqToSufForger tagBound width (fun _ => q.verifyQueries)
    adversary) (M.isQueryBounded_vqToSufForger tagBound width (fun _ => q.verifyQueries) hs)
  exact (M.succProbability_sufCmaVqGame_le_mul width (fun _ => q.verifyQueries) (htag n)
    hdvd hv).trans (mul_le_mul_of_nonneg_left hRed zero_le)

/-- Conditional reduction step (helper, not a security theorem): given `VqSufWithinReduction`
(bounding `M.vqToSufForger`'s oracle runtime by `r.redTime` and the outer `VqForger`'s queries
by `r.signQueries`, `r.verifyQueries`), transfers a `(Game.WithinTimeAndQueries, ε)` `SUFCMA`
bound to `M.sufCmaVqGame` with fair-coin residue bias `r.verifyQueries / 2 ^ width n`. For
uniform asymptotic `IsOraclePPT` security, use `MACScheme.SUFCMA.sufCmaVq` in
`CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean`. -/
theorem sufCmaVq_succWithin_add_of_reduction_le (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ tagBound n)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun F n => (M.sufCmaGame F n).eval)
      (Game.WithinTimeAndQueries (Encoding.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits)) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      (fun n r adversary =>
        VqSufWithinReduction M tagBound width Qv n r adversary ∧ r.verifyQueries ≤ Qv n)
      (fun n r => Qv n * ε n (r.redTime, r.signQueries) + Qv n / 2 ^ width n) := by
  intro n r adversary ⟨⟨hT, hs, hv⟩, hle⟩
  have hRed := hSUF n (r.redTime, r.signQueries)
    (M.vqToSufForger tagBound width Qv adversary)
    ⟨hT, M.isQueryBounded_vqToSufForger tagBound width Qv hs⟩
  have hQv : IsWordVerificationQueryBounded (adversary n []) (Qv n) := hv.mono hle
  exact (M.succProbability_sufCmaVqGame_le_mul_add width Qv (htag n) hQv).trans
    (by dsimp only; gcongr)

/-- Conditional reduction step (helper, not a security theorem): exact-divisibility variant of
`sufCmaVq_succWithin_add_of_reduction_le` when `Qv n = 0 ∨ Qv n ∣ 2 ^ width n`. -/
theorem sufCmaVq_succWithin_of_reduction_le (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n →
      ∀ tag ∈ (M.sign sk msg).eval.support, tag.length ≤ tagBound n)
    (hdvd : ∀ n, Qv n = 0 ∨ Qv n ∣ 2 ^ width n)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun F n => (M.sufCmaGame F n).eval)
      (Game.WithinTimeAndQueries (Encoding.encProd Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits)) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      (fun n r adversary =>
        VqSufWithinReduction M tagBound width Qv n r adversary ∧ r.verifyQueries ≤ Qv n)
      (fun n r => Qv n * ε n (r.redTime, r.signQueries)) := by
  intro n r adversary ⟨⟨hT, hs, hv⟩, hle⟩
  have hRed := hSUF n (r.redTime, r.signQueries)
    (M.vqToSufForger tagBound width Qv adversary)
    ⟨hT, M.isQueryBounded_vqToSufForger tagBound width Qv hs⟩
  have hQv : IsWordVerificationQueryBounded (adversary n []) (Qv n) := hv.mono hle
  exact (M.succProbability_sufCmaVqGame_le_mul width Qv (htag n) (hdvd n) hQv).trans
    (mul_le_mul_of_nonneg_left hRed zero_le)

/-- Tight finite query-budget `SUFCMAVq` transfer for `prfMAC` ([BonehShoup2023], Exercise 6.2,
p. 246): `vqMacToPrfDistinguisher` makes at most `q.signQueries + q.verifyQueries` PRF queries and
avoids any `q.verifyQueries` factor on `ε_PRF`. As with `sufCma_prfMAC_succWithin_queries`, this is
a finite query-budget transfer whose query-only `hPRF` premise can only hold with non-negligible
error under unbounded runtime until `#5285` description budgets land. -/
theorem sufCmaVq_prfMAC_succWithin_queries {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (fun n q D => (D n []).IsQueryBounded q) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMAC family hpoly).sufCmaVqGame adversary n).eval)
      WithinVqQueries
      (fun n q => ε n (q.signQueries + q.verifyQueries) + q.verifyQueries / 2 ^ n) := by
  intro n q adversary ⟨hs, hv⟩
  have hRed := hPRF n (q.signQueries + q.verifyQueries) (vqMacToPrfDistinguisher adversary)
    (isQueryBounded_vqMacToPrfDistinguisher hs hv)
  exact (succProbability_sufCmaVqGame_prfMAC_le hpoly hlen hv).trans (by dsimp only; gcongr)

/-- Conditional reduction step (helper, not a security theorem): given `VqPrfMacWithinReduction`
(bounding `vqMacToPrfDistinguisher`'s oracle runtime by `r.redTime` and the outer `VqForger`'s
signing/verification queries by `r.signQueries`, `r.verifyQueries`), transfers a
`(Game.WithinTimeAndQueries, ε)` PRF bound to `(prfMAC family hpoly).sufCmaVqGame` without a
`q_v * ε_PRF` factor. For uniform asymptotic `IsOraclePPT` security, use
`PseudorandomFunction.sufCmaVq_prfMAC` in
`CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean`. -/
theorem sufCmaVq_prfMAC_succWithin_of_reduction_le {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMAC family hpoly).sufCmaVqGame adversary n).eval)
      VqPrfMacWithinReduction
      (fun n r => ε n (r.redTime, r.signQueries + r.verifyQueries) + r.verifyQueries / 2 ^ n) := by
  intro n r adversary ⟨hT, hs, hv⟩
  have hRed := hPRF n (r.redTime, r.signQueries + r.verifyQueries)
    (vqMacToPrfDistinguisher adversary) ⟨hT, isQueryBounded_vqMacToPrfDistinguisher hs hv⟩
  exact (succProbability_sufCmaVqGame_prfMAC_le hpoly hlen hv).trans (by dsimp only; gcongr)

end Cslib.Crypto
