/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC.VerificationQueries
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.XorConcrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete query-budget transfers for PRF-based MACs and verification queries

This module packages concrete query-budget transfers over `Cslib.Crypto.Game.SuccWithin` and
`Cslib.Crypto.Game.IndistinguishableWithin` using `Game.WithinQueries` and `WithinVqQueries` for
`prfMACOver`, general `MACScheme` strong/existential equivalences, and `MACScheme.sufCmaVqGame`:

* **PRF-to-MAC query transfer (`sufCma_prfMACOver_succWithin_queries`)**: reduces a `q`-query
  `prfMACOver` forger to a `(q + 1)`-query PRF distinguisher (`+ 1` for the final candidate-tag
  verification), giving `ε_PRF n (q + 1) + 1 / 2 ^ outLen n`. Because `Game.WithinQueries` leaves
  finite control and runtime unbounded, any length-preserving (`outLen n = n`) PRF with `n`-bit
  keys has distinguishing error `≥ 1 - 2 ^ (-n)` at `2` queries; the non-trivial regime here is
  information-theoretic `(q + 1)`-wise-independent / bounded-output families with
  `(q + 1) * outLen n ≤ n`. For uniform computational `IsOraclePPT` MAC security, see
  `CslibFrontier/Crypto/Computational/MAC.lean`.
* **Information-theoretic verification-query transfer (`sufCmaVq_succWithin_withinQueries`)**:
  an information-theoretic, query-only analogue (after [BonehShoup2023], Section 6.2, Theorem 6.1,
  pp. 221-223) on `MACScheme.sufCmaVqGame`, eliminating both explicit `tagBound` hypotheses (via
  `MACScheme.exists_tag_length_bound_of_length_eq`) and fair-coin residue terms (taking
  `width → ∞` in `MACScheme.succProbability_sufCmaVqGame_le_mul_add`) to obtain
  `q.verifyQueries * ε n q.signQueries` under `WithinVqQueries`. Because `Game.WithinQueries` and
  `WithinVqQueries` bound only oracle query counts on empty auxiliary input `[]` and leave runtime,
  control-state count, work-tape count, and coin width unbounded, the `hSUF` premise collapses past
  key entropy for computational MACs (for instance, `prfMAC` with `n`-bit keys already satisfies
  `ε n n > 1 / 2` for every `n ≥ 1`, making `q.verifyQueries * ε n q.signQueries > 1` trivial for
  `q.verifyQueries ≥ 2`), and taking `width → ∞` evaluates `hSUF` across `M.vqToSufForger`
  instances of unboundedly growing coin width and runtime rather than a single efficient fair-coin
  wrapper. The non-trivial regime here is information-theoretic `q_s`-time MACs (with `ε n q` small
  up to the query threshold and `1` above it). For the uniform computational `IsOraclePPT`
  Theorem 6.1, see `MACScheme.isOraclePPT_vqToSufForger`,
  `MACScheme.succProbability_sufCmaVqGame_le_mul_add`, `MACScheme.SUFCMA.sufCmaVq`, and
  `MACScheme.sufCmaVq_iff_sufCma` in
  `CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean` (registered in
  `CslibFrontierResults.Entries.MACVerificationQueries`).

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
* `Cslib.Crypto.sufCmaVq_succWithin_withinQueries`: information-theoretic query-only
  verification-query transfer on `MACScheme.sufCmaVqGame` (`q.verifyQueries * ε n q.signQueries`,
  after [BonehShoup2023], Theorem 6.1; computational Theorem 6.1 lives in
  `CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean`).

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

/-- Concrete signing- and verification-query budget on `adversary n []`.

Like `Game.WithinQueries`, this predicate bounds only external oracle query counts on empty
auxiliary input `[]` and leaves `adversary n z` (for `z ≠ []`), runtime, control-state count,
work-tape count, and coin width unbounded. Under `Game.SuccWithin`, computational MACs collapse
past key entropy; the non-trivial regime is information-theoretic query-bounded security. For
uniform computational `IsOraclePPT` verification-query security, see `MACScheme.SUFCMAVq` in
`CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean`. -/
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

/-! ### Information-theoretic query-only verification-query transfer (after Theorem 6.1) -/

/-- Information-theoretic, query-only verification-query transfer on `MACScheme.sufCmaVqGame`
(an unbounded-runtime analogue after [BonehShoup2023], Section 6.2, Theorem 6.1, pp. 221-223;
not the computational `MACScheme.SUFCMAVq` theorem): every `MACScheme` admits a tag-length bound
via `MACScheme.exists_tag_length_bound_of_length_eq`, and taking `width → ∞` in
`MACScheme.succProbability_sufCmaVqGame_le_mul_add` removes all residue and divisibility
hypotheses, giving `q.verifyQueries * ε n q.signQueries` under `WithinVqQueries`.

Warning: `Game.WithinQueries` and `WithinVqQueries` leave runtime, finite control, and coin width
unbounded, so `hSUF` collapses past key entropy for computational MACs (for example, `prfMAC` with
`n`-bit keys forces `ε n n > 1 / 2` for every `n ≥ 1`, making `q.verifyQueries * ε n q.signQueries
> 1` trivial for `q.verifyQueries ≥ 2`), and taking `width → ∞` applies `hSUF` across
`M.vqToSufForger` instances with unboundedly growing coin width and runtime rather than a single
efficient fair-coin wrapper. The non-trivial regime is information-theoretic `q_s`-time MACs (with
`ε n q` small up to the query threshold and `1` above it). For the uniform computational
`IsOraclePPT` Theorem 6.1, see `MACScheme.isOraclePPT_vqToSufForger`,
`MACScheme.succProbability_sufCmaVqGame_le_mul_add`, `MACScheme.SUFCMA.sufCmaVq`, and
`MACScheme.sufCmaVq_iff_sufCma` in
`CslibFrontier/Crypto/Computational/MAC/VerificationQueries.lean` (registered in
`CslibFrontierResults.Entries.MACVerificationQueries`). -/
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

/-! ### Non-vacuity and query-threshold witnesses -/

private noncomputable def xorWitnessMAC : MACScheme :=
  prfMAC (List.zipWith xor) (by realize_ppt)

-- Positive non-trivial witness (`q.verifyQueries * ε < 1`): `xorWitnessMAC` is `0`-signing-query
-- information-theoretically secure via `sufCma_prfMACOver_succWithin_queries`, so
-- `sufCmaVq_succWithin_withinQueries` yields `≤ 3 / 256 < 1` at `n = 8` and budget `⟨0, 3⟩`.
private example :
    let ε : ℕ → ℕ → ℝ≥0 := fun n q => if q = 0 then 1 / 2 ^ n else 1
    Game.SuccWithin (fun adv n => (xorWitnessMAC.sufCmaVqGame adv n).eval)
      WithinVqQueries (fun n q => q.verifyQueries * ε n q.signQueries) ∧
    (∀ adv, WithinVqQueries 8 ⟨0, 3⟩ adv →
      Game.succProbability (xorWitnessMAC.sufCmaVqGame adv 8).eval ≤ 3 / 256) ∧
    (3 / 256 : ℝ≥0) < 1 := by
  intro ε
  have hPRF : Game.IndistinguishableWithin
      (fun D n => (prfRealGame id (List.zipWith xor) D n).eval)
      (fun D n => (prfIdealGame id id D n).eval)
      Game.WithinQueries (fun _ q => if q ≤ 1 then 0 else 1) := by
    intro n q D hQ
    dsimp only
    split_ifs with hq
    · exact PRF.prf_zipWithXor_indistinguishableWithin_oneQuery id (fun _ => le_rfl)
        n q D ⟨hq, hQ⟩
    · exact Game.advantage_le_one _ _
  have hSUF0 := sufCma_prfMACOver_succWithin_queries (inLen := id) (outLen := id)
    Turing.MultiTapeTM.ComputableInPolyTime.id'
    (by realize_ppt : Turing.MultiTapeTM.ComputableInPolyTime
      (fun pair : List Bool × List Bool => List.zipWith xor pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits)
    (fun key query hq => by simp [hq]) hPRF
  have hSUF : Game.SuccWithin (fun F n => (xorWitnessMAC.sufCmaGame F n).eval)
      Game.WithinQueries ε := by
    intro n q F hQ
    dsimp only [ε]
    split_ifs with hq
    · subst hq
      have h0 := hSUF0 n 0 F hQ
      simpa only [xorWitnessMAC, prfMAC, id_eq, Nat.zero_add, le_refl, ↓reduceIte,
        zero_add] using h0
    · exact Game.succProbability_le_one _
  have hVq := sufCmaVq_succWithin_withinQueries xorWitnessMAC hSUF
  refine ⟨hVq, fun adv hW => ?_, by norm_num⟩
  have hle := hVq 8 ⟨0, 3⟩ adv hW
  dsimp only [ε] at hle
  norm_num at hle ⊢
  exact hle

-- Sharpness witness at the IT query threshold (`q_s = 1`): one signing query on `0^8` recovers
-- the key of `xorWitnessMAC`, so a `⟨1, 1⟩`-budget adaptive `VqForger` wins with probability `1`
-- and refutes any `WithinVqQueries` bound `< 1` at `⟨1, 1⟩`.
private example :
    let adv : VqForger := fun n _ => do
      let sk ← ProbOracleComp.query (false, List.replicate n false)
      let _ ← ProbOracleComp.query
        (true, Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
          (List.replicate n true, sk.map (!·)))
      return ()
    WithinVqQueries 8 ⟨1, 1⟩ adv ∧
    Game.succProbability (xorWitnessMAC.sufCmaVqGame adv 8).eval = 1 ∧
    ¬ Game.SuccWithin (fun f n => (xorWitnessMAC.sufCmaVqGame f n).eval)
      WithinVqQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro adv
  have hFit : WithinVqQueries 8 ⟨1, 1⟩ adv :=
    ⟨((IsWordSigningQueryBounded.query_sign _).bind fun _ =>
        (IsWordSigningQueryBounded.query_verify _).bind fun _ => .pure () 0).mono (by decide),
     ((IsWordVerificationQueryBounded.query_sign _).bind fun _ =>
        (IsWordVerificationQueryBounded.query_verify _).bind fun _ => .pure () 0).mono (by decide)⟩
  have hEval : (xorWitnessMAC.sufCmaVqGame adv 8).eval = PMF.pure true := by
    simp only [MACScheme.sufCmaVqGame, adv, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_).trans (PMF.bind_const _ _)
    have hsk' : sk ∈ (BitString.uniformList 8).support := by
      simpa [xorWitnessMAC, prfMAC, prfMACOver, BitString.eval_sampleList] using hsk
    have hlen : sk.length = 8 := BitString.length_of_mem_support_uniformList hsk'
    have hxor0 : List.zipWith xor sk (List.replicate 8 false) = sk :=
      List.ext_getElem (by simp [hlen]) fun i hi _ => by
        simp only [List.getElem_zipWith, List.getElem_replicate, Bool.xor_false]
    have hxor1 : List.zipWith xor sk (List.replicate 8 true) = sk.map (!·) :=
      List.ext_getElem (by simp [hlen]) fun i hi _ => by
        simp only [List.getElem_zipWith, List.getElem_replicate, List.getElem_map, Bool.xor_true]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure]
    dsimp only [xorWitnessMAC, MACScheme.sufCmaVqOracle, prfMAC, prfMACOver, prfOracle, StateT.run]
    simp only [hlen, List.length_replicate, beq_self_eq_true, ↓reduceIte, id_eq, hxor0,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, Bool.false_eq_true,
      Encoding.encProd_apply, Turing.MultiTapeTM.encBits_apply,
      Turing.MultiTapeTM.undelimit_delimit_append, Turing.MultiTapeTM.dropDelimited_delimit_append,
      hxor1, Bool.true_and, Bool.false_or, List.contains_eq_mem, List.mem_singleton, Prod.mk.injEq]
    simp
  have hProb : Game.succProbability (xorWitnessMAC.sufCmaVqGame adv 8).eval = 1 := by
    rw [hEval]
    simp [Game.succProbability]
  refine ⟨hFit, hProb, fun h => ?_⟩
  have hLe := h 8 ⟨1, 1⟩ adv hFit
  rw [hProb] at hLe
  exact absurd (NNReal.coe_le_coe.mpr hLe) (by norm_num)

end Cslib.Crypto
