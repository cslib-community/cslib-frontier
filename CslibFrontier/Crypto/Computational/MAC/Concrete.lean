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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security for PRF-based MACs and verification queries

This module provides explicit `(t, q, ε)` concrete security bounds directly over
`Cslib.Crypto.Game.SuccWithin` and `Cslib.Crypto.Game.IndistinguishableWithin` for the PRF-to-MAC
and verification-query reductions in `CslibFrontier/Crypto/Computational/MAC.lean` and
`CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean`, together with concrete-to-
asymptotic recovery theorems for `EUFCMA`, `SUFCMA`, and `SUFCMAVq`:

* **`prfMACOver` (`macToPrfOnDistinguisher`):** concrete `EUFCMA` and `SUFCMA` bounds
  `ε_PRF (t, q + 1) + 1 / 2 ^ outLen n` for arbitrary input/output widths `(inLen, outLen)`.
* **`prfMAC` (`macToPrfDistinguisher`):** concrete `EUFCMA` and `SUFCMA` bounds
  `ε_PRF (t, q + 1) + 1 / 2 ^ n`, plus general `MACScheme` concrete `EUFCMA` vs `SUFCMA` bridges
  under unique valid tags.
* **Generic VQ-to-SUF transfer (`MACScheme.vqToSufForger`):** query-bounded `WithinVqQueries` and
  time-and-query `VqSufWithinTimeAndQueries` concrete reductions from `sufCmaVqGame` to `sufCmaGame`
  with explicit `q_v * ε_SUF (t, q_s) + q_v / 2 ^ width n` (and exact `q_v * ε_SUF (t, q_s)` when
  `q_v = 0` or `q_v ∣ 2 ^ width n`).
* **Tight PRF-to-MAC VQ bound (`vqMacToPrfDistinguisher`):** concrete `sufCmaVqGame` bound
  `ε_PRF (t, q_s + q_v) + q_v / 2 ^ n`, avoiding the generic `q_v * ε` loss.

## Main definitions

* `Cslib.Crypto.WithinVqQueries`: concrete `(q_s, q_v)` signing and verification query budget for
  `VqForger`.
* `Cslib.Crypto.PrfMacOverWithinTimeAndQueries`, `Cslib.Crypto.PrfMacWithinTimeAndQueries`:
  concrete `(t, q)` resource predicates combining `Game.WithinOracleTime` on the PRF reduction with
  forger query budget `q`.
* `Cslib.Crypto.VqSufWithinTimeAndQueries`, `Cslib.Crypto.VqPrfMacWithinTimeAndQueries`:
  concrete `(t, q)` resource predicates for verification-query MAC forgers.

## Main results

* `Cslib.Crypto.sufCma_prfMACOver_succWithin_queries`,
  `Cslib.Crypto.sufCma_prfMACOver_succWithin`: concrete query-bounded and `(t, q)` `SUFCMA` bounds
  for `prfMACOver`.
* `Cslib.Crypto.eufCma_prfMACOver_succWithin_queries`,
  `Cslib.Crypto.eufCma_prfMACOver_succWithin`: concrete `EUFCMA` bounds for `prfMACOver`.
* `Cslib.Crypto.sufCma_prfMAC_succWithin_queries`, `Cslib.Crypto.sufCma_prfMAC_succWithin`,
  `Cslib.Crypto.eufCma_prfMAC_succWithin_queries`, `Cslib.Crypto.eufCma_prfMAC_succWithin`:
  concrete `SUFCMA` and `EUFCMA` bounds for `prfMAC`.
* `Cslib.Crypto.eufCma_succWithin_of_sufCma`,
  `Cslib.Crypto.sufCma_succWithin_iff_eufCma_of_unique_tag`: general `MACScheme` concrete `EUFCMA`
  vs `SUFCMA` bridges.
* `Cslib.Crypto.sufCmaVq_succWithin_withinQueries_add`,
  `Cslib.Crypto.sufCmaVq_succWithin_withinQueries`, `Cslib.Crypto.sufCmaVq_succWithin_add`,
  `Cslib.Crypto.sufCmaVq_succWithin`: generic concrete VQ-to-SUF `Game.SuccWithin` reductions.
* `Cslib.Crypto.sufCmaVq_prfMAC_succWithin_queries`, `Cslib.Crypto.sufCmaVq_prfMAC_succWithin`:
  tight concrete `SUFCMAVq` bounds for `prfMAC` without the `q_v * ε` factor.
* `Cslib.Crypto.sufCma_prfMACOver_of_concrete`, `Cslib.Crypto.eufCma_prfMACOver_of_concrete`,
  `Cslib.Crypto.sufCma_prfMAC_of_concrete`, `Cslib.Crypto.eufCma_prfMAC_of_concrete`,
  `Cslib.Crypto.sufCmaVq_of_concrete`, `Cslib.Crypto.sufCmaVq_prfMAC_of_concrete`: asymptotic
  security recovery theorems from concrete bounds.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability ProbOracleComp
open scoped NNReal

private theorem exists_withinOracleTime_of_isOraclePPT {Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {program : ℕ → List Bool → WordOracleComp Operation β}
    (hPPT : IsOraclePPT output program) :
    ∃ t : ℕ → ℕ, PolynomiallyBounded t ∧
      ∀ n, Game.WithinOracleTime output n (t n) program := by
  obtain ⟨T, hTPb, hT⟩ := isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hPPT
  obtain ⟨c, d, hc⟩ := hTPb.exists_le
  refine ⟨fun n => c * (n + 1) ^ d, by growth_poly, fun n => ⟨T, fun m hm => ?_, hT⟩⟩
  dsimp only at hm
  exact (hc (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))

private theorem exists_queryBound_of_isOraclePPT {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool} {program : ℕ → List Bool → WordOracleComp Operation β}
    (hPPT : IsOraclePPT output program) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, (program n []).IsQueryBounded (Q n) := by
  obtain ⟨Q, _, hQPb, hQ⟩ := hPPT.exists_computable_queryBound
  exact ⟨Q, hQPb, fun n => by simpa only [List.length_nil, Nat.add_zero] using (hQ n []).1⟩

private theorem exists_computableQueryBound_of_isOraclePPT {Operation β : Type}
    [DecidableEq Operation] {output : β ↪ List Bool}
    {program : ℕ → List Bool → WordOracleComp Operation β}
    (hPPT : IsOraclePPT output program) :
    ∃ Q : ℕ → ℕ,
      Turing.MultiTapeTM.ComputableInPolyTime Q Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary ∧
      PolynomiallyBounded Q ∧ ∀ n, (program n []).IsQueryBounded (Q n) := by
  obtain ⟨Q, hQPoly, hQPb, hQ⟩ := hPPT.exists_computable_queryBound
  exact ⟨Q, hQPoly, hQPb, fun n => by
    simpa only [List.length_nil, Nat.add_zero] using (hQ n []).1⟩

/-! ### Query-budget and `(t, q)` resource predicates -/

/-- Concrete `(q_s, q_v)` signing and verification query budget for `VqForger`: at security
parameter `n` on empty auxiliary input `[]`, the forger makes at most `q.1` signing queries and at
most `q.2` verification queries. -/
def WithinVqQueries (n : ℕ) (q : ℕ × ℕ) (adversary : VqForger) : Prop :=
  IsWordSigningQueryBounded (adversary n []) q.1 ∧
    IsWordVerificationQueryBounded (adversary n []) q.2

/-- Total query budget `(adversary n []).IsQueryBounded q` yields `WithinVqQueries n (q, q)`. -/
theorem WithinVqQueries.of_isQueryBounded {adversary : VqForger} {n q : ℕ}
    (hQ : (adversary n []).IsQueryBounded q) :
    WithinVqQueries n (q, q) adversary :=
  ⟨IsWordSigningQueryBounded.of_isQueryBounded hQ,
    IsWordVerificationQueryBounded.of_isQueryBounded hQ⟩

/-- Concrete `(t, q)` resource predicate for `prfMACOver` forgers combining `Game.WithinOracleTime`
on `macToPrfOnDistinguisher` with forger query budget `r.2`. -/
def PrfMacOverWithinTimeAndQueries (inLen outLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ)
    (adversary : Forger) : Prop :=
  Game.WithinOracleTime Turing.MultiTapeTM.encBool n r.1
      (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary) ∧
    (adversary n []).IsQueryBounded r.2

/-- Every oracle-PPT `Forger` admits polynomially bounded `(t, q)` schedules satisfying
`PrfMacOverWithinTimeAndQueries`. -/
theorem exists_prfMacOverWithinTimeAndQueries_of_isOraclePPT {inLen outLen : ℕ → ℕ}
    (hinLen : Turing.MultiTapeTM.ComputableInPolyTime inLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (houtLen : Turing.MultiTapeTM.ComputableInPolyTime outLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    {adversary : Forger}
    (hAdv : IsOraclePPT (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      adversary) :
    ∃ t q : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded q ∧
      ∀ n, PrfMacOverWithinTimeAndQueries inLen outLen n (t n, q n) adversary := by
  have hvalid : Turing.MultiTapeTM.ComputableInPolyTime
      (fun (m, msg) => msg.length == inLen m)
      (Encoding.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Encoding.encBool := by
    change Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ℕ × List Bool => x.2.length == inLen x.1) _ _
    fun_prop
  obtain ⟨t, ht, hWt⟩ := exists_withinOracleTime_of_isOraclePPT
    (isOraclePPT_macToPrfOnDistinguisher (valid := fun m msg => msg.length == inLen m)
      hvalid houtLen hAdv)
  obtain ⟨q, hq, hWq⟩ := exists_queryBound_of_isOraclePPT hAdv
  exact ⟨t, q, ht, hq, fun n => ⟨hWt n, hWq n⟩⟩

/-- Concrete `(t, q)` resource predicate for `prfMAC` forgers combining `Game.WithinOracleTime` on
`macToPrfDistinguisher` with forger query budget `r.2`. -/
def PrfMacWithinTimeAndQueries (n : ℕ) (r : ℕ × ℕ) (adversary : Forger) : Prop :=
  Game.WithinOracleTime Turing.MultiTapeTM.encBool n r.1 (macToPrfDistinguisher adversary) ∧
    (adversary n []).IsQueryBounded r.2

/-- Every oracle-PPT `Forger` admits polynomially bounded `(t, q)` schedules satisfying
`PrfMacWithinTimeAndQueries`. -/
theorem exists_prfMacWithinTimeAndQueries_of_isOraclePPT {adversary : Forger}
    (hAdv : IsOraclePPT (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      adversary) :
    ∃ t q : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded q ∧
      ∀ n, PrfMacWithinTimeAndQueries n (t n, q n) adversary := by
  obtain ⟨t, ht, hWt⟩ := exists_withinOracleTime_of_isOraclePPT
    (isOraclePPT_macToPrfDistinguisher hAdv)
  obtain ⟨q, hq, hWq⟩ := exists_queryBound_of_isOraclePPT hAdv
  exact ⟨t, q, ht, hq, fun n => ⟨hWt n, hWq n⟩⟩

/-- Concrete `(t, q_s)` resource predicate for `VqForger` under `MACScheme.vqToSufForger` at
verification-query budget `Qv`. -/
def VqSufWithinTimeAndQueries (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    (n : ℕ) (r : ℕ × ℕ) (adversary : VqForger) : Prop :=
  Game.WithinOracleTime
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) n r.1
      (M.vqToSufForger tagBound width Qv adversary) ∧
    WithinVqQueries n (r.2, Qv n) adversary

/-- Every oracle-PPT `VqForger` admits polynomially bounded `(t, q_s, Qv)` schedules with
polynomial-time `Qv` satisfying `VqSufWithinTimeAndQueries`. -/
theorem exists_vqSufWithinTimeAndQueries_of_isOraclePPT (M : MACScheme)
    {tagBound width : ℕ → ℕ}
    (htagBound : Turing.MultiTapeTM.ComputableInPolyTime tagBound Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (hwidth : Turing.MultiTapeTM.ComputableInPolyTime width Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    {adversary : VqForger}
    (hAdv : IsOraclePPT (Turing.MultiTapeTM.encFinEnum Unit) adversary) :
    ∃ t qs Qv : ℕ → ℕ,
      Turing.MultiTapeTM.ComputableInPolyTime Qv Turing.MultiTapeTM.encUnary
        Turing.MultiTapeTM.encUnary ∧
      PolynomiallyBounded t ∧ PolynomiallyBounded qs ∧ PolynomiallyBounded Qv ∧
      ∀ n, VqSufWithinTimeAndQueries M tagBound width Qv n (t n, qs n) adversary := by
  obtain ⟨Q, hQPoly, hQPb, hQ⟩ := exists_computableQueryBound_of_isOraclePPT hAdv
  obtain ⟨t, ht, hWt⟩ := exists_withinOracleTime_of_isOraclePPT
    (M.isOraclePPT_vqToSufForger htagBound hwidth hQPoly hAdv)
  exact ⟨t, Q, Q, hQPoly, ht, hQPb, hQPb, fun n =>
    ⟨hWt n, WithinVqQueries.of_isQueryBounded (hQ n)⟩⟩

/-- Concrete `(t, (q_s, q_v))` resource predicate for `VqForger` combining
`Game.WithinOracleTime` on `vqMacToPrfDistinguisher` with `WithinVqQueries`. -/
def VqPrfMacWithinTimeAndQueries (n : ℕ) (r : ℕ × (ℕ × ℕ)) (adversary : VqForger) : Prop :=
  Game.WithinOracleTime Turing.MultiTapeTM.encBool n r.1 (vqMacToPrfDistinguisher adversary) ∧
    WithinVqQueries n r.2 adversary

/-- Every oracle-PPT `VqForger` admits polynomially bounded `(t, q_s, q_v)` schedules satisfying
`VqPrfMacWithinTimeAndQueries`. -/
theorem exists_vqPrfMacWithinTimeAndQueries_of_isOraclePPT {adversary : VqForger}
    (hAdv : IsOraclePPT (Turing.MultiTapeTM.encFinEnum Unit) adversary) :
    ∃ t qs qv : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded qs ∧ PolynomiallyBounded qv ∧
      ∀ n, VqPrfMacWithinTimeAndQueries n (t n, (qs n, qv n)) adversary := by
  obtain ⟨t, ht, hWt⟩ := exists_withinOracleTime_of_isOraclePPT
    (isOraclePPT_vqMacToPrfDistinguisher hAdv)
  obtain ⟨Q, hq, hQ⟩ := exists_queryBound_of_isOraclePPT hAdv
  exact ⟨t, Q, Q, ht, hq, hq, fun n => ⟨hWt n, WithinVqQueries.of_isQueryBounded (hQ n)⟩⟩

/-! ### Section 1: Concrete security for `prfMACOver` (`macToPrfOnDistinguisher`) -/

/-- Query-bounded concrete `SUFCMA` bound for `prfMACOver` (`ε_PRF (q + 1) + 1 / 2 ^ outLen n`)
over `Game.SuccWithin`. -/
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

/-- Query-bounded concrete `EUFCMA` bound for `prfMACOver` (`ε_PRF (q + 1) + 1 / 2 ^ outLen n`)
over `Game.SuccWithin`. -/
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

/-- Time-and-query concrete `SUFCMA` bound for `prfMACOver` (`ε_PRF (r.1, r.2 + 1) +
1 / 2 ^ outLen n`) over `Game.SuccWithin`. -/
theorem sufCma_prfMACOver_succWithin {inLen outLen : ℕ → ℕ}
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
      (PrfMacOverWithinTimeAndQueries inLen outLen)
      (fun n r => ε n (r.1, r.2 + 1) + 1 / 2 ^ outLen n) := by
  intro n r adversary ⟨hT, hQ⟩
  have hRed := hPRF n (r.1, r.2 + 1)
    (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary)
    ⟨hT, isQueryBounded_macToPrfOnDistinguisher _ outLen adversary hQ⟩
  exact (succProbability_sufCmaGame_prfMACOver_le hinLen hpoly hlen adversary n).trans
    (by dsimp only; gcongr)

/-- Time-and-query concrete `EUFCMA` bound for `prfMACOver` (`ε_PRF (r.1, r.2 + 1) +
1 / 2 ^ outLen n`) over `Game.SuccWithin`. -/
theorem eufCma_prfMACOver_succWithin {inLen outLen : ℕ → ℕ}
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
      (PrfMacOverWithinTimeAndQueries inLen outLen)
      (fun n r => ε n (r.1, r.2 + 1) + 1 / 2 ^ outLen n) :=
  fun n r adversary hW =>
    ((prfMACOver inLen hinLen family hpoly).succProbability_eufCmaGame_le_sufCmaGame
      adversary n).trans
      (sufCma_prfMACOver_succWithin hinLen hpoly hlen hPRF n r adversary hW)

/-- Asymptotic `SUFCMA` recovery for `prfMACOver` from a concrete PRF bound over
`Game.WithinTimeAndQueries`. -/
theorem sufCma_prfMACOver_of_concrete {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hinLen : Turing.MultiTapeTM.ComputableInPolyTime inLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (houtLen : Turing.MultiTapeTM.ComputableInPolyTime outLen Turing.MultiTapeTM.encUnary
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
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε)
    (hnegl : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    (hguess : Negligible (fun n => (1 : ℝ≥0) / 2 ^ outLen n)) :
    (prfMACOver inLen hinLen family hpoly).SUFCMA := by
  refine Game.SuccWithin.indistinguishable_pure_false
    (PolyResource := fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (sufCma_prfMACOver_succWithin hinLen hpoly hlen hPRF)
    (fun adversary hAdv => ?_) (fun r ⟨ht, hq⟩ => ?_)
  · obtain ⟨t, q, ht, hq, hw⟩ :=
      exists_prfMacOverWithinTimeAndQueries_of_isOraclePPT hinLen houtLen hAdv
    exact ⟨fun n => (t n, q n), ⟨ht, hq⟩, hw⟩
  · have hqPlus : PolynomiallyBounded (fun n => (r n).2 + 1) := by growth_poly
    exact (hnegl ht hqPlus).add hguess

/-- Asymptotic `EUFCMA` recovery for `prfMACOver` from a concrete PRF bound over
`Game.WithinTimeAndQueries`. -/
theorem eufCma_prfMACOver_of_concrete {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    (hinLen : Turing.MultiTapeTM.ComputableInPolyTime inLen Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (houtLen : Turing.MultiTapeTM.ComputableInPolyTime outLen Turing.MultiTapeTM.encUnary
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
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε)
    (hnegl : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n)))
    (hguess : Negligible (fun n => (1 : ℝ≥0) / 2 ^ outLen n)) :
    (prfMACOver inLen hinLen family hpoly).EUFCMA :=
  (sufCma_prfMACOver_of_concrete hinLen houtLen hpoly hlen hPRF hnegl hguess).eufCma

/-! ### Section 2: Concrete security for `prfMAC` and general `MACScheme` bridges -/

/-- Query-bounded concrete `SUFCMA` bound for `prfMAC` (`ε_PRF (q + 1) + 1 / 2 ^ n`) over
`Game.SuccWithin`. -/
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

/-- Query-bounded concrete `EUFCMA` bound for `prfMAC` (`ε_PRF (q + 1) + 1 / 2 ^ n`) over
`Game.SuccWithin`. -/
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

/-- Time-and-query concrete `SUFCMA` bound for `prfMAC` (`ε_PRF (r.1, r.2 + 1) + 1 / 2 ^ n`)
over `Game.SuccWithin`. -/
theorem sufCma_prfMAC_succWithin {family : List Bool → List Bool → List Bool}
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
      PrfMacWithinTimeAndQueries
      (fun n r => ε n (r.1, r.2 + 1) + 1 / 2 ^ n) := by
  intro n r adversary ⟨hT, hQ⟩
  have hRed := hPRF n (r.1, r.2 + 1) (macToPrfDistinguisher adversary)
    ⟨hT, isQueryBounded_macToPrfDistinguisher hQ⟩
  exact (succProbability_sufCmaGame_prfMAC_le hpoly hlen adversary n).trans (by dsimp only; gcongr)

/-- Time-and-query concrete `EUFCMA` bound for `prfMAC` (`ε_PRF (r.1, r.2 + 1) + 1 / 2 ^ n`)
over `Game.SuccWithin`. -/
theorem eufCma_prfMAC_succWithin {family : List Bool → List Bool → List Bool}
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
      PrfMacWithinTimeAndQueries
      (fun n r => ε n (r.1, r.2 + 1) + 1 / 2 ^ n) := by
  intro n r adversary hW
  dsimp only
  rw [← eval_sufCmaGame_prfMAC hpoly adversary n]
  exact sufCma_prfMAC_succWithin hpoly hlen hPRF n r adversary hW

/-- Asymptotic `SUFCMA` recovery for `prfMAC` from a concrete PRF bound over
`Game.WithinTimeAndQueries`. -/
theorem sufCma_prfMAC_of_concrete {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε)
    (hnegl : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    (prfMAC family hpoly).SUFCMA := by
  refine Game.SuccWithin.indistinguishable_pure_false
    (PolyResource := fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    (sufCma_prfMAC_succWithin hpoly hlen hPRF)
    (fun adversary hAdv => ?_) (fun r ⟨ht, hq⟩ => ?_)
  · obtain ⟨t, q, ht, hq, hw⟩ := exists_prfMacWithinTimeAndQueries_of_isOraclePPT hAdv
    exact ⟨fun n => (t n, q n), ⟨ht, hq⟩, hw⟩
  · have hqPlus : PolynomiallyBounded (fun n => (r n).2 + 1) := by growth_poly
    have hinv : Negligible (fun n => (1 : ℝ≥0) / 2 ^ n) := by negligible
    exact (hnegl ht hqPlus).add hinv

/-- Asymptotic `EUFCMA` recovery for `prfMAC` from a concrete PRF bound over
`Game.WithinTimeAndQueries`. -/
theorem eufCma_prfMAC_of_concrete {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε)
    (hnegl : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    (prfMAC family hpoly).EUFCMA :=
  (sufCma_prfMAC_of_concrete hpoly hlen hPRF hnegl).eufCma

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
  constructor
  · exact eufCma_succWithin_of_sufCma (prfMAC family hpoly)
  · intro hEUF n r adversary hW
    dsimp only
    rw [eval_sufCmaGame_prfMAC hpoly adversary n]
    exact hEUF n r adversary hW

/-! ### Section 3: Verification-query concrete bounds (`vqToSufForger`, `vqMacToPrfDistinguisher`)
-/

/-- Query-bounded concrete `SUFCMAVq` bound (`q_v * ε_SUF q_s + q_v / 2 ^ width n`) via
`MACScheme.vqToSufForger`. -/
theorem sufCmaVq_succWithin_withinQueries_add (M : MACScheme) (tagBound width : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval)
      (fun n q adversary => (adversary n []).IsQueryBounded q) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      WithinVqQueries (fun n q => (q.2 : ℝ≥0) * ε n q.1 + (q.2 : ℝ≥0) / 2 ^ width n) := by
  intro n q adversary ⟨hQs, hQv⟩
  have hRed := hSUF n q.1 (M.vqToSufForger tagBound width (fun _ => q.2) adversary)
    (M.isQueryBounded_vqToSufForger tagBound width (fun _ => q.2) hQs)
  exact (M.succProbability_sufCmaVqGame_le_mul_add width (fun _ => q.2) (htag n) hQv).trans
    (by dsimp only; gcongr)

/-- Query-bounded concrete `SUFCMAVq` bound (`q_v * ε_SUF q_s`) when `q_v = 0` or
`q_v ∣ 2 ^ width n`, eliminating the additive division term. -/
theorem sufCmaVq_succWithin_withinQueries (M : MACScheme) (tagBound width : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval)
      (fun n q adversary => (adversary n []).IsQueryBounded q) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      (fun n q adversary => WithinVqQueries n q adversary ∧ (q.2 = 0 ∨ q.2 ∣ 2 ^ width n))
      (fun n q => (q.2 : ℝ≥0) * ε n q.1) := by
  intro n q adversary ⟨⟨hQs, hQv⟩, hdiv⟩
  have hRed := hSUF n q.1 (M.vqToSufForger tagBound width (fun _ => q.2) adversary)
    (M.isQueryBounded_vqToSufForger tagBound width (fun _ => q.2) hQs)
  exact (M.succProbability_sufCmaVqGame_le_mul width (fun _ => q.2) (htag n) hdiv hQv).trans
    (by dsimp only; gcongr)

/-- Time-and-query concrete `SUFCMAVq` bound (`Qv n * ε_SUF (r.1, r.2) + Qv n / 2 ^ width n`)
over `Game.SuccWithin` and `VqSufWithinTimeAndQueries`. -/
theorem sufCmaVq_succWithin_add (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval)
      (Game.WithinTimeAndQueries
        (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      (VqSufWithinTimeAndQueries M tagBound width Qv)
      (fun n r => (Qv n : ℝ≥0) * ε n (r.1, r.2) + (Qv n : ℝ≥0) / 2 ^ width n) := by
  intro n r adversary ⟨hT, hQs, hQv⟩
  have hRed := hSUF n (r.1, r.2) (M.vqToSufForger tagBound width Qv adversary)
    ⟨hT, M.isQueryBounded_vqToSufForger tagBound width Qv hQs⟩
  exact (M.succProbability_sufCmaVqGame_le_mul_add width Qv (htag n) hQv).trans
    (by dsimp only; gcongr)

/-- Exact multiplicative time-and-query concrete `SUFCMAVq` bound (`Qv n * ε_SUF (r.1, r.2)`)
when `Qv n = 0` or `Qv n ∣ 2 ^ width n` for every `n`. -/
theorem sufCmaVq_succWithin (M : MACScheme) (tagBound width Qv : ℕ → ℕ)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    (hdiv : ∀ n, Qv n = 0 ∨ Qv n ∣ 2 ^ width n)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval)
      (Game.WithinTimeAndQueries
        (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      (VqSufWithinTimeAndQueries M tagBound width Qv)
      (fun n r => (Qv n : ℝ≥0) * ε n (r.1, r.2)) := by
  intro n r adversary ⟨hT, hQs, hQv⟩
  have hRed := hSUF n (r.1, r.2) (M.vqToSufForger tagBound width Qv adversary)
    ⟨hT, M.isQueryBounded_vqToSufForger tagBound width Qv hQs⟩
  exact (M.succProbability_sufCmaVqGame_le_mul width Qv (htag n) (hdiv n) hQv).trans
    (by dsimp only; gcongr)

/-- Asymptotic `SUFCMAVq` recovery from concrete `SUFCMA` (`Game.SuccWithin` over
`Game.WithinTimeAndQueries`). -/
theorem sufCmaVq_of_concrete (M : MACScheme) (tagBound : ℕ → ℕ)
    (htagBound : Turing.MultiTapeTM.ComputableInPolyTime tagBound Turing.MultiTapeTM.encUnary
      Turing.MultiTapeTM.encUnary)
    (htag : ∀ n, ∀ sk ∈ (M.keyGen n).eval.support,
      ∀ msg : List Bool, msg.length = M.msgLen n → ∀ tag ∈ (M.sign sk msg).eval.support,
      tag.length ≤ tagBound n)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun adversary n => (M.sufCmaGame adversary n).eval)
      (Game.WithinTimeAndQueries
        (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)) ε)
    (hnegl : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    M.SUFCMAVq := by
  refine MACScheme.SUFCMAVq.of_negligible fun adversary hAdv => ?_
  obtain ⟨t, qs, Qv, hQvPoly, ht, hqs, hQvPb, hw⟩ :=
    exists_vqSufWithinTimeAndQueries_of_isOraclePPT M htagBound
      Turing.MultiTapeTM.ComputableInPolyTime.id' hAdv
  have hConc := sufCmaVq_succWithin_add M tagBound id Qv htag hSUF
  have hmain : Negligible (fun n => (Qv n : ℝ≥0) * ε n (t n, qs n)) := by
    simpa only [mul_comm] using (hnegl ht hqs).mul_polynomiallyBounded hQvPb
  have hdiv : Negligible (fun n => (Qv n : ℝ≥0) / 2 ^ (id n)) := by
    obtain ⟨d, hEv⟩ := hQvPb
    have hbound : ∀ᶠ n in Filter.atTop, (Qv n : ℝ≥0) / 2 ^ n ≤ (n : ℝ≥0) ^ d / 2 ^ n :=
      hEv.mono fun n hn => by gcongr; exact_mod_cast hn
    negligible eventually hbound
  have hsum : Negligible
      (fun n => (Qv n : ℝ≥0) * ε n (t n, qs n) + (Qv n : ℝ≥0) / 2 ^ (id n)) := hmain.add hdiv
  exact negligible_of_le hsum fun n => hConc n (t n, qs n) adversary (hw n)

/-- Tight query-bounded concrete `SUFCMAVq` bound for `prfMAC` (`ε_PRF (q_s + q_v) + q_v / 2 ^ n`)
via `vqMacToPrfDistinguisher`, avoiding the generic `q_v * ε` multiplication loss. -/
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
    Game.SuccWithin (fun adversary n => ((prfMAC family hpoly).sufCmaVqGame adversary n).eval)
      WithinVqQueries (fun n q => ε n (q.1 + q.2) + (q.2 : ℝ≥0) / 2 ^ n) := by
  intro n q adversary ⟨hQs, hQv⟩
  have hRed := hPRF n (q.1 + q.2) (vqMacToPrfDistinguisher adversary)
    (isQueryBounded_vqMacToPrfDistinguisher hQs hQv)
  exact (succProbability_sufCmaVqGame_prfMAC_le hpoly hlen hQv).trans (by dsimp only; gcongr)

/-- Tight time-and-query concrete `SUFCMAVq` bound for `prfMAC` (`ε_PRF (r.1, r.2.1 + r.2.2) +
r.2.2 / 2 ^ n`) over `Game.SuccWithin` and `VqPrfMacWithinTimeAndQueries`. -/
theorem sufCmaVq_prfMAC_succWithin {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε) :
    Game.SuccWithin (fun adversary n => ((prfMAC family hpoly).sufCmaVqGame adversary n).eval)
      VqPrfMacWithinTimeAndQueries
      (fun n (t, qs, qv) => ε n (t, qs + qv) + (qv : ℝ≥0) / 2 ^ n) := by
  intro n ⟨t, qs, qv⟩ adversary ⟨hT, hQs, hQv⟩
  have hRed := hPRF n (t, qs + qv) (vqMacToPrfDistinguisher adversary)
    ⟨hT, isQueryBounded_vqMacToPrfDistinguisher hQs hQv⟩
  exact (succProbability_sufCmaVqGame_prfMAC_le hpoly hlen hQv).trans (by dsimp only; gcongr)

/-- Tight asymptotic `SUFCMAVq` recovery for `prfMAC` from a concrete PRF bound over
`Game.WithinTimeAndQueries`. -/
theorem sufCmaVq_prfMAC_of_concrete {family : List Bool → List Bool → List Bool}
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id family D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      (Game.WithinTimeAndQueries Turing.MultiTapeTM.encBool) ε)
    (hnegl : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    (prfMAC family hpoly).SUFCMAVq := by
  refine MACScheme.SUFCMAVq.of_negligible fun adversary hAdv => ?_
  obtain ⟨t, qs, qv, ht, hqs, hqv, hw⟩ :=
    exists_vqPrfMacWithinTimeAndQueries_of_isOraclePPT hAdv
  have hConc := sufCmaVq_prfMAC_succWithin hpoly hlen hPRF
  have hqSum : PolynomiallyBounded (fun n => qs n + qv n) := by growth_poly
  have hdiv : Negligible (fun n => (qv n : ℝ≥0) / 2 ^ n) := by
    obtain ⟨d, hEv⟩ := hqv
    have hbound : ∀ᶠ n in Filter.atTop, (qv n : ℝ≥0) / 2 ^ n ≤ (n : ℝ≥0) ^ d / 2 ^ n :=
      hEv.mono fun n hn => by gcongr; exact_mod_cast hn
    negligible eventually hbound
  have hsum : Negligible (fun n => ε n (t n, qs n + qv n) + (qv n : ℝ≥0) / 2 ^ n) :=
    (hnegl ht hqSum).add hdiv
  exact negligible_of_le hsum fun n => hConc n (t n, (qs n, qv n)) adversary (hw n)

end Cslib.Crypto
