/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC.VerificationQueries
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete query-budget transfers for PRF-based MACs and verification queries

This module packages concrete query-budget transfers over `Cslib.Crypto.Game.SuccWithin` and
`Cslib.Crypto.Game.IndistinguishableWithin` using `Game.WithinQueries` and `WithinVqQueries` for
`prfMACOver`, general `MACScheme` strong/existential equivalences, and `MACScheme.SUFCMAVq`:

* **PRF-to-MAC query transfer (`sufCma_prfMACOver_succWithin_queries`)**: reduces a `q`-query
  `prfMACOver` forger to a `(q + 1)`-query PRF distinguisher (`+ 1` for the final candidate-tag
  verification), giving `ε_PRF n (q + 1) + 1 / 2 ^ outLen n`. Because `Game.WithinQueries` leaves
  finite control and runtime unbounded, any length-preserving (`outLen n = n`) PRF with `n`-bit
  keys has distinguishing error `≥ 1 - 2 ^ (-n)` at `2` queries; the non-trivial regime here is
  information-theoretic `(q + 1)`-wise-independent / bounded-output families with
  `(q + 1) * outLen n ≤ n`. For uniform computational `IsOraclePPT` MAC security, see
  `CslibFrontier/Crypto/Computational/MAC.lean`.
* **Verification-query transfer (`sufCmaVq_succWithin_withinQueries`)**: eliminates both explicit
  `tagBound` hypotheses (via `MACScheme.exists_tag_length_bound_of_length_eq`) and fair-coin residue
  terms (taking `width → ∞` in `MACScheme.succProbability_sufCmaVqGame_le_mul_add`) to obtain the
  unconditional query-bounded `[BonehShoup2023]` Theorem 6.1 transfer
  `q.verifyQueries * ε n q.signQueries` under `WithinVqQueries`.

## Main definitions

* `Cslib.Crypto.VqQueryBudget`: concrete signing-query and verification-query limits for a
  `VqForger`.
* `Cslib.Crypto.WithinVqQueries`, `Cslib.Crypto.WithinVqQueries.of_isQueryBounded`: separated
  signing- and verification-query admissibility predicate on `adversary n []`.

## Main results

* `Cslib.Crypto.sufCma_prfMACOver_succWithin_queries`: query-bounded `SUFCMA` transfer for
  `prfMACOver` (`ε_PRF n (q + 1) + 1 / 2 ^ outLen n`).
* `Cslib.Crypto.eufCma_succWithin_of_sufCma`,
  `Cslib.Crypto.sufCma_succWithin_iff_eufCma_of_unique_tag`,
  `Cslib.Crypto.sufCma_prfMAC_succWithin_iff_eufCma`: resource-parametric `EUFCMA`/`SUFCMA`
  transfers and equivalences over `Game.SuccWithin`.
* `Cslib.Crypto.sufCmaVq_succWithin_withinQueries`: unconditional query-bounded
  `SUFCMAVq`-to-`SUFCMA` transfer (`q.verifyQueries * ε n q.signQueries`, [BonehShoup2023],
  Theorem 6.1).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.2 (Theorem 6.1, pp. 220–223) and Section 6.3 (Theorem 6.2, p. 224).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

/-! ### Query-budget records and predicates -/

/-- Named concrete query budget separating signing queries and verification queries for a
`VqForger`. -/
structure VqQueryBudget where
  /-- Signing-query limit `(false, msg)`. -/
  signQueries : ℕ
  /-- Verification-query limit `(true, raw)`. -/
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

/-! ### Query-bounded PRF-to-MAC transfer and resource-parametric `MACScheme` bridges -/

/-- Query-bounded `SUFCMA` transfer for `prfMACOver`: a forger making at most `q` signing queries
reduces to `macToPrfOnDistinguisher` making at most `q + 1` PRF queries (`+ 1` for the final
candidate-tag verification), giving `ε_PRF n (q + 1) + 1 / 2 ^ outLen n`. Non-trivial for
information-theoretic `(q + 1)`-wise-independent families (`(q + 1) * outLen n ≤ n`); under
`Game.WithinQueries` (unbounded runtime), length-preserving (`outLen n = n`) PRFs already have
distinguishing error `≥ 1 - 2 ^ (-n)` at `2` queries. -/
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
      Game.WithinQueries ε) :
    Game.SuccWithin
      (fun adversary n => ((prfMACOver inLen hinLen family hpoly).sufCmaGame adversary n).eval)
      Game.WithinQueries
      (fun n q => ε n (q + 1) + 1 / 2 ^ outLen n) := by
  intro n q adversary hQ
  have hRed := hPRF n (q + 1)
    (macToPrfOnDistinguisher (fun m msg => msg.length == inLen m) outLen adversary)
    (isQueryBounded_macToPrfOnDistinguisher _ outLen adversary hQ)
  exact (succProbability_sufCmaGame_prfMACOver_le hinLen hpoly hlen adversary n).trans
    (by dsimp only; gcongr)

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

/-! ### Unconditional verification-query `SUFCMAVq` transfer (Theorem 6.1) -/

/-- Query-bounded concrete `SUFCMAVq` reduction from `SUFCMA` ([BonehShoup2023], Section 6.2,
Theorem 6.1, pp. 221–223): every `MACScheme` admits a tag-length bound via
`MACScheme.exists_tag_length_bound_of_length_eq`, and taking `width → ∞` in
`MACScheme.succProbability_sufCmaVqGame_le_mul_add` removes all residue and divisibility
hypotheses, giving `q.verifyQueries * ε n q.signQueries` unconditionally under
`WithinVqQueries`. -/
theorem sufCmaVq_succWithin_withinQueries (M : MACScheme) {ε : ℕ → ℕ → ℝ≥0}
    (hSUF : Game.SuccWithin (fun F n => (M.sufCmaGame F n).eval) Game.WithinQueries ε) :
    Game.SuccWithin (fun adversary n => (M.sufCmaVqGame adversary n).eval)
      WithinVqQueries (fun n q => q.verifyQueries * ε n q.signQueries) := by
  intro n q adversary ⟨hs, hv⟩
  obtain ⟨tagBound, _, htag⟩ := M.exists_tag_length_bound_of_length_eq
  have hbound : ∀ w : ℕ,
      (Game.succProbability (M.sufCmaVqGame adversary n).eval : ℝ) ≤
        (q.verifyQueries : ℝ) * (ε n q.signQueries : ℝ) + (q.verifyQueries : ℝ) / (2 : ℝ) ^ w := by
    intro w
    have hRed := hSUF n q.signQueries
      (M.vqToSufForger tagBound (fun _ => w) (fun _ => q.verifyQueries) adversary)
      (M.isQueryBounded_vqToSufForger tagBound (fun _ => w) (fun _ => q.verifyQueries) hs)
    have hle : Game.succProbability (M.sufCmaVqGame adversary n).eval ≤
        q.verifyQueries * ε n q.signQueries + q.verifyQueries / 2 ^ w :=
      (M.succProbability_sufCmaVqGame_le_mul_add (fun _ => w) (fun _ => q.verifyQueries)
        (htag n) hv).trans (by gcongr)
    simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow]
      using NNReal.coe_le_coe.mpr hle
  have htend : Filter.Tendsto
      (fun w : ℕ => (q.verifyQueries : ℝ) * (ε n q.signQueries : ℝ) +
        (q.verifyQueries : ℝ) / (2 : ℝ) ^ w)
      Filter.atTop (nhds ((q.verifyQueries : ℝ) * (ε n q.signQueries : ℝ) + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [add_zero] at htend
  exact NNReal.coe_le_coe.mp (by
    simpa [NNReal.coe_mul, NNReal.coe_natCast] using
      ge_of_tendsto htend (Filter.Eventually.of_forall hbound))

end Cslib.Crypto
