/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NaorReingold.PRF
public import CslibFrontier.Crypto.Computational.NaorReingold.Security
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Concrete `(t, q, ε)` security of the Naor–Reingold pseudorandom function

This module lifts the certified lazy-sampling DDH reduction
`Cslib.Crypto.PrimeOrderGroupFamily.naorReingoldToDDHDistinguisher` and quantitative bounds of
`CslibFrontier.Crypto.Computational.NaorReingold.Security` into the concrete resource-indexed
framework of `CslibFrontier.Crypto.Game.Concrete` (`Game.IndistinguishableWithin`).

Key features:
* **Non-degenerate length bounds (no hardcoded-`0` auxiliary or input bounds):** DDH distinguisher
  budgets are parameterized either by full input-length schedules (`WithinDDHTime`) or by explicit
  upper bounds `maxLen : ℕ → ℕ` (`WithinDDHTimeUpTo`), with `ddhInputLenBound` bounding
  `(F.encDDHInput x).length` in terms of group-description and group-element bit lengths. PRF
  distinguisher budgets (`WithinPRFTimeAndQueries`) use `Game.WithinOracleTimeUpTo encBool auxLen`
  covering the encoded group description `F.encDesc d`.
* **Explicit concrete hybrid loss & sampling slack:** for input length `inLen n` and query count
  `q`, both the exact dyadic loss `dyadicSize (inLen n) * (ε_DDH + 2 * (inLen n + 2 * q) / 2 ^ n +
  E[1 / |G|])` and its explicit `2 * inLen n` linear-in-`n` form (for `0 < inLen n`) are proved for
  both ideal uniform keys (`naorReingoldWordRealGame`) and executable fair-coin keys
  (`naorReingoldProbRealGame`, adding `(inLen n + 1) / 2 ^ n`), together with exact `0`-advantage
  boundaries at `inLen n = 0` or `q = 0`.
* **Concrete inverse-order bound from concrete DDH:** a concrete DDH bound implies an explicit
  concrete upper bound `expectedInvOrder F setup n ≤ 2 * ε_DDH` without an external group-order
  assumption, while `expectedInvOrder_le_of_order_ge` supplies the sharp `qMin⁻¹` bound when a
  concrete prime lower bound `qMin` is available.
* **Concrete Leftover Hash Lemma hop & asymptotic recovery:** lifts
  `advantage_naorReingoldHashedIdeal_le` into `Game.IndistinguishableWithin` and recovers
  asymptotic `F.DDH setup`, group-PRF security (`naorReingoldProbRealGame`), and
  `PseudorandomFunction (F.naorReingoldSeededPRF ...)` directly from concrete DDH security.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.WithinDDHTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.WithinDDHTimeUpTo`: schedule and scalar concrete
  halting-step predicates for `F.DDHDistinguisher`.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.ddhInputLenBound`: explicit non-zero upper bound
  on `(F.encDDHInput x).length` from description-length and element-length bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.WithinPRFQueries`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.WithinPRFTimeAndQueries`: concrete query and
  `(t, q)` halting-time/query predicates for Naor–Reingold PRF adversaries.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.expectedInvOrder`: setup-averaged inverse group
  order `(∑' d, setup n d * (F.order d)⁻¹).toNNReal`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.length_encDDHInput_le`: verifies
  `ddhInputLenBound` on every `x : F.DDHInput`.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.expectedInvOrder_le_of_order_ge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.expectedInvOrder_le_of_withinDDHTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.expectedInvOrder_le_of_withinDDHTimeUpTo`:
  concrete upper bounds on `expectedInvOrder` from prime lower bounds or concrete DDH.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_wordRealGame_eq_zero_of_inLen_eq_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_wordRealGame_eq_zero_of_zero_queries`:
  degenerate zero-width and zero-query boundary identities.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_wordRealGame_le_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_probRealGame_le_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_probRealGame_le_two_mul_inLen`:
  concrete single-reduction hybrid bounds with explicit `dyadicSize (inLen n)` and `2 * inLen n`
  loss factors.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.exists_withinDDHTime_naorReingoldToDDH`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.exists_withinDDHTimeUpTo_naorReingoldToDDH`:
  monotone polynomial halting step schedules for `F.naorReingoldToDDHDistinguisher`.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_wordRealGame_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_probRealGame_of_ddh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_probRealGame_qMin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.advantage_probRealGame_le_of_ddhWithinTimeUpTo`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.indistinguishableWithin_hashedGroupIdeal_ideal`:
  concrete `(t, q, ε)` `Game.IndistinguishableWithin` security bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.ddh_of_withinDDHTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.indistinguishable_probRealGame_of_withinDDHTime`,
  `Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold.pseudorandomFunction_naorReingoldSeeded_of_ddh`:
  concrete-to-asymptotic recovery.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8) and Section 10.11
  (Exercises 10.4, 10.8, 10.11, pp. 424–426).
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Section 4.1 (Construction 4.1, Theorem 4.1, Lemma 4.2,
  Construction 4.2, Theorem 4.3).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold

open Probability Probability.PMF Turing.MultiTapeTM
open scoped NNReal ENNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Concrete DDH and Naor–Reingold resource predicates -/

/-- Length-schedule halting step predicate on `F.DDHDistinguisher`: `D` is realized by a uniform
halting fair-coin machine halting within `T (F.encDDHInput x).length` steps on every `x`. -/
@[expose] def WithinDDHTime (_n : ℕ) (T : ℕ → ℕ) (D : F.DDHDistinguisher) : Prop :=
  ComputesInTimeOn F.encDDHInput encBool (fun x => T (F.encDDHInput x).length)
    (fun x => D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared)

/-- Scalar halting step predicate on `F.DDHDistinguisher` up to encoded DDH-input bit length
`maxLen n` (non-degenerate, supplied by the caller). -/
@[expose] def WithinDDHTimeUpTo (maxLen : ℕ → ℕ) (n t : ℕ) (D : F.DDHDistinguisher) : Prop :=
  ∃ T : ℕ → ℕ, (∀ m ≤ maxLen n, T m ≤ t) ∧ WithinDDHTime F n T D

/-- Explicit upper bound on `(F.encDDHInput x).length` given security parameter `n`, description
length bound `descBound n`, and group-element encoding bound `elemBound n`. -/
@[expose] def ddhInputLenBound (descBound elemBound : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * n + 2 * descBound n + 5 * elemBound n + 4

/-- Every `x : F.DDHInput` with `x.secParam = n`, `(F.encDesc x.groupParameters).length ≤
descBound n`, and encoded elements of length at most `elemBound n` has encoded length at most
`ddhInputLenBound descBound elemBound n`. -/
theorem length_encDDHInput_le (descBound elemBound : ℕ → ℕ) {n : ℕ} (x : F.DDHInput)
    (hn : x.secParam = n)
    (hdesc : (F.encDesc x.groupParameters).length ≤ descBound n)
    (hu : (F.encode x.groupParameters x.leftPublic).length ≤ elemBound n)
    (hv : (F.encode x.groupParameters x.rightPublic).length ≤ elemBound n)
    (hw : (F.encode x.groupParameters x.candidateShared).length ≤ elemBound n) :
    (F.encDDHInput x).length ≤ ddhInputLenBound descBound elemBound n := by
  unfold ddhInputLenBound
  simp only [F.encDDHInput_apply, length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply]
  omega

/-- Concrete query-budget predicate on a Naor–Reingold PRF adversary: on every group description
`d ∈ (setup n).support`, `adversary n (F.encDesc d)` makes at most `q` oracle queries. -/
@[expose] def WithinPRFQueries (setup : ℕ → PMF F.Desc) (n q : ℕ)
    (adversary : OracleDistinguisher) : Prop :=
  ∀ d ∈ (setup n).support, (adversary n (F.encDesc d)).IsQueryBounded q

/-- Joint concrete `(t, q)` resource predicate on a Naor–Reingold PRF adversary: `adversary` halts
within `r.1` oracle-machine steps on all auxiliary inputs of length at most `auxLen n` (covering
`F.encDesc d`) and makes at most `r.2` queries on every `d ∈ (setup n).support`. -/
@[expose] def WithinPRFTimeAndQueries (setup : ℕ → PMF F.Desc) (auxLen : ℕ → ℕ)
    (n : ℕ) (r : ℕ × ℕ) (adversary : OracleDistinguisher) : Prop :=
  Game.WithinOracleTimeUpTo encBool auxLen n r.1 adversary ∧
    WithinPRFQueries F setup n r.2 adversary

/-- Setup-averaged inverse group order `(∑' d, setup n d * (F.order d)⁻¹).toNNReal`. -/
@[expose] noncomputable def expectedInvOrder (setup : ℕ → PMF F.Desc) (n : ℕ) : ℝ≥0 :=
  (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal

/-- If every group description supported by `setup n` has order at least `qMin > 0`, then
`expectedInvOrder F setup n ≤ (qMin : ℝ≥0)⁻¹`. -/
theorem expectedInvOrder_le_of_order_ge (setup : ℕ → PMF F.Desc) (n qMin : ℕ)
    (hq0 : 0 < qMin) (hq : ∀ d ∈ (setup n).support, qMin ≤ F.order d) :
    expectedInvOrder F setup n ≤ (qMin : ℝ≥0)⁻¹ := by
  unfold expectedInvOrder
  have hle : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ (qMin : ℝ≥0∞)⁻¹ := by
    calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
        ≤ ∑' d, setup n d * (qMin : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun d => ?_
          by_cases hd : setup n d = 0
          · simp [hd]
          · have hsupp : d ∈ (setup n).support := (PMF.mem_support_iff _ _).mpr hd
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            exact ENNReal.inv_le_inv.mpr (by exact_mod_cast hq d hsupp)
      _ = (qMin : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, (setup n).tsum_coe, one_mul]
  have htop : (qMin : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hq0.ne')
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using ENNReal.toNNReal_mono htop hle

/-- For a deterministic group schedule `setup k = PMF.pure (desc k)`,
`expectedInvOrder` equals `(F.order (desc n) : ℝ≥0)⁻¹`. -/
@[simp] theorem expectedInvOrder_pure (desc : ℕ → F.Desc) (n : ℕ) :
    expectedInvOrder F (fun k => PMF.pure (desc k)) n = (F.order (desc n) : ℝ≥0)⁻¹ := by
  simp [expectedInvOrder, PMF.pure_apply]

/-! ### Concrete expected-inverse-order bound from concrete DDH -/

private def zeroPairDDHDistinguisher (F : PrimeOrderGroupFamily) : F.DDHDistinguisher :=
  fun _ _ u _ w => pure (decide (u = 0) && decide (w = 0))

private theorem isPPT_zeroPairDDHDistinguisher (F : PrimeOrderGroupFamily) :
    (zeroPairDDHDistinguisher F).IsPPT := by
  refine (ComputableInPolyTime.isPPTOn (f := fun x : F.DDHInput =>
    decide (F.encode x.groupParameters x.leftPublic = F.encode x.groupParameters 0) &&
      decide (F.encode x.groupParameters x.candidateShared = F.encode x.groupParameters 0))
    (by fun_prop)).congr fun x => ?_
  simp [zeroPairDDHDistinguisher, (F.encode_injective _).eq_iff]

private theorem expectedInvOrder_le_two_mul_zeroPairAdv (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ) :
    expectedInvOrder F setup n ≤
      2 * Game.advantage (F.ddhRealGame setup (zeroPairDDHDistinguisher F) n)
        (F.ddhRandomGame setup (zeroPairDDHDistinguisher F) n) := by
  set E := ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ with hE
  set Q := ∑' d, setup n d * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹) with hQ
  have hreal : (F.ddhRealGame setup (zeroPairDDHDistinguisher F) n) true = E := by
    simp only [ddhRealGame, Game.withSetup, ddhRealExperiment, zeroPairDDHDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, smul_eq_zero,
      F.generator_ne_zero, or_false]
    rw [PMF.bind_apply, hE]
    refine tsum_congr fun d => congrArg (setup n d * ·) ?_
    have hsimp (α β : ZMod (F.order d)) :
        (decide (α = 0) && decide (α * β = 0)) = decide (α = 0) := by
      by_cases hα : α = 0 <;> simp [hα]
    simp_rw [hsimp, PMF.bind_const]
    simpa only [eq_comm, ZMod.card] using uniformOfFintype_bind_decide_eq_apply_true
      (0 : ZMod (F.order d))
  have hrand : (F.ddhRandomGame setup (zeroPairDDHDistinguisher F) n) true = Q := by
    simp only [ddhRandomGame, Game.withSetup, ddhRandomExperiment, zeroPairDDHDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, smul_eq_zero,
      F.generator_ne_zero, or_false, PMF.bind_const]
    rw [PMF.bind_apply, hQ]
    refine tsum_congr fun d => congrArg (setup n d * ·) ?_
    rw [PMF.bind_apply, tsum_fintype]
    have hinner (α : ZMod (F.order d)) :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
          PMF.pure (decide (α = 0) && decide (γ = 0))) true =
          if α = 0 then (F.order d : ℝ≥0∞)⁻¹ else 0 := by
      by_cases hα : α = 0
      · subst hα; simp only [decide_true, Bool.true_and, ↓reduceIte]
        simpa only [eq_comm, ZMod.card] using uniformOfFintype_bind_decide_eq_apply_true
          (0 : ZMod (F.order d))
      · simp [hα, PMF.bind_const]
    simp only [hinner, PMF.uniformOfFintype_apply, ZMod.card, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2Q : 2 * Q ≤ E := by
    rw [hQ, hE, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_assoc, mul_comm (2 : ℝ≥0∞) (setup n d), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hq2 : (2 : ℝ≥0∞) ≤ (F.order d : ℝ≥0∞) := by exact_mod_cast (F.prime_order d).two_le
    have hq0 : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    calc (2 : ℝ≥0∞) * ((F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹)
        = (2 * (F.order d : ℝ≥0∞)⁻¹) * (F.order d : ℝ≥0∞)⁻¹ := by ring
      _ ≤ ((F.order d : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) * (F.order d : ℝ≥0∞)⁻¹ := by gcongr
      _ = (F.order d : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top _), one_mul]
  have hEtop : E ≠ ⊤ := hreal ▸ PMF.apply_ne_top _ _
  have h2Q_nn : 2 * Q.toNNReal ≤ E.toNNReal := by
    simpa only [ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat] using ENNReal.toNNReal_mono hEtop h2Q
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat, Game.coe_advantage]
  unfold expectedInvOrder Game.succProbability
  rw [hreal, hrand, ← hE]
  have h2Q_r : (2 : ℝ) * (Q.toNNReal : ℝ) ≤ (E.toNNReal : ℝ) := by exact_mod_cast h2Q_nn
  have hQ_le_E : (Q.toNNReal : ℝ) ≤ (E.toNNReal : ℝ) := by linarith [NNReal.coe_nonneg Q.toNNReal]
  rw [abs_of_nonneg (sub_nonneg.mpr hQ_le_E)]
  linarith

private theorem exists_monotone_withinDDHTime (F : PrimeOrderGroupFamily) {D : F.DDHDistinguisher}
    (hD : D.IsPPT) :
    ∃ T : ℕ → ℕ, Monotone T ∧ PolynomiallyBounded T ∧ ∀ n, WithinDDHTime F n T D := by
  obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := ht₀.exists_le
  let T : ℕ → ℕ := fun L => c * (L + 1) ^ d
  refine ⟨T, ?_, ?_, fun _ => hcomp.mono hle⟩
  · intro x y hxy
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hxy 1) d)
  · exact (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)

/-- **Concrete expected-inverse-order bound from schedule-indexed concrete DDH**: there is a fixed
monotone polynomial runtime profile `T₀` of the identity-pair test such that
`expectedInvOrder F setup n ≤ 2 * ε n T₀` for every `n`. -/
theorem expectedInvOrder_le_of_withinDDHTime {setup : ℕ → PMF F.Desc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTime F) ε) :
    ∃ T₀ : ℕ → ℕ, Monotone T₀ ∧ PolynomiallyBounded T₀ ∧
      ∀ n, expectedInvOrder F setup n ≤ 2 * ε n T₀ := by
  obtain ⟨T₀, hmono, hpoly, htime⟩ :=
    exists_monotone_withinDDHTime F (isPPT_zeroPairDDHDistinguisher F)
  refine ⟨T₀, hmono, hpoly, fun n => ?_⟩
  exact (expectedInvOrder_le_two_mul_zeroPairAdv F setup n).trans
    (mul_le_mul_of_nonneg_left (hDDH n T₀ (zeroPairDDHDistinguisher F) (htime n)) zero_le)

/-- **Concrete expected-inverse-order bound from scalar `WithinDDHTimeUpTo` DDH**: for any length
schedule `maxLen : ℕ → ℕ`, there is a fixed monotone polynomial `T₀` such that
`expectedInvOrder F setup n ≤ 2 * ε n (T₀ (maxLen n))` for every `n`. -/
theorem expectedInvOrder_le_of_withinDDHTimeUpTo {setup : ℕ → PMF F.Desc}
    {maxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTimeUpTo F maxLen) ε) :
    ∃ T₀ : ℕ → ℕ, Monotone T₀ ∧ PolynomiallyBounded T₀ ∧
      ∀ n, expectedInvOrder F setup n ≤ 2 * ε n (T₀ (maxLen n)) := by
  obtain ⟨T₀, hmono, hpoly, htime⟩ :=
    exists_monotone_withinDDHTime F (isPPT_zeroPairDDHDistinguisher F)
  refine ⟨T₀, hmono, hpoly, fun n => ?_⟩
  refine (expectedInvOrder_le_two_mul_zeroPairAdv F setup n).trans ?_
  have hw : WithinDDHTimeUpTo F maxLen n (T₀ (maxLen n)) (zeroPairDDHDistinguisher F) :=
    ⟨T₀, fun m hm => hmono hm, htime n⟩
  exact mul_le_mul_of_nonneg_left (hDDH n (T₀ (maxLen n)) _ hw) zero_le

/-! ### Zero-width and zero-query boundary identities -/

private theorem naorReingoldWord_eq_ideal_at_zero (F : PrimeOrderGroupFamily)
    (d : F.Desc) (prog : WordOracleComp Unit Bool) {m : ℕ} (hm : m = 0) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun α =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun request =>
            PMF.pure (F.naorReingoldWordOracle d (F.naorReingoldEval d α₀ α) request.2)) prog) =
    ((PMF.uniformOfFintype (BitString m → ZMod (F.order d))).bind fun fn =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (F.naorReingoldWordOracle d (fun x => fn x • F.generator d) request.2))
        prog) := by
  subst hm
  let e : ZMod (F.order d) ≃ (BitString 0 → ZMod (F.order d)) :=
    (Equiv.funUnique (BitString 0) (ZMod (F.order d))).symm
  rw [← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  congr 1; funext α₀
  have hfn (α : Fin 0 → ZMod (F.order d)) :
      F.naorReingoldEval d α₀ α = fun x => e α₀ x • F.generator d := by
    funext x
    simp [naorReingoldEval, e]
  simp_rw [hfn, PMF.bind_const]
  rfl

/-- When `inLen n = 0`, `naorReingoldWordRealGame` and `naorReingoldWordIdealGame` are identically
distributed, so the distinguishing advantage is `0`. -/
theorem advantage_wordRealGame_eq_zero_of_inLen_eq_zero (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) {n : ℕ} (h0 : inLen n = 0) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) = 0 := by
  suffices h : F.naorReingoldWordRealGame setup inLen adversary n =
      F.naorReingoldWordIdealGame setup inLen adversary n by rw [h, Game.advantage_self]
  unfold naorReingoldWordRealGame naorReingoldWordIdealGame
  simp only [PMF.monad_bind_eq_bind]
  congr 1; funext d
  exact naorReingoldWord_eq_ideal_at_zero F d (adversary n (F.encDesc d)) h0

private theorem interpret_sumHandler_eq_of_isQueryBounded_zero {Operation α : Type}
    (h₁ h₂ : Operation × List Bool → PMF (List Bool))
    {prog : WordOracleComp Operation α} (h0 : prog.IsQueryBounded 0) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₁) prog =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₂) prog := by
  generalize hk : (0 : ℕ) = k at h0
  induction h0 with
  | pure a _ => simp [OracleComp.interpret_pure]
  | liftBind q cont rem _ ih =>
    cases q with
    | inl r =>
      simp only [Sum.elim_inl, Nat.add_zero] at hk
      change (ProbComp.unifOracle r).bind (fun x =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₁) (cont x)) =
        (ProbComp.unifOracle r).bind (fun x =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle h₂) (cont x))
      exact congrArg (PMF.bind (ProbComp.unifOracle r)) (funext fun x => ih x hk)
    | inr req =>
      simp only [Sum.elim_inr] at hk
      omega

/-- A zero-query adversary has exact distinguishing advantage `0` between
`naorReingoldWordRealGame` and `naorReingoldWordIdealGame`. -/
theorem advantage_wordRealGame_eq_zero_of_zero_queries (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ)
    (h0 : WithinPRFQueries F setup n 0 adversary) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) = 0 := by
  suffices h : F.naorReingoldWordRealGame setup inLen adversary n =
      F.naorReingoldWordIdealGame setup inLen adversary n by rw [h, Game.advantage_self]
  unfold naorReingoldWordRealGame naorReingoldWordIdealGame
  simp only [PMF.monad_bind_eq_bind]
  refine PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  have hq := h0 d hd
  have hconst (fn : BitString (inLen n) → F.Carrier d) :
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun request =>
          PMF.pure (F.naorReingoldWordOracle d fn request.2)) (adversary n (F.encDesc d)) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun _ => PMF.pure [])
        (adversary n (F.encDesc d)) :=
    interpret_sumHandler_eq_of_isQueryBounded_zero _ _ hq
  simp_rw [hconst, PMF.bind_const]

/-! ### Concrete hybrid advantage bounds via `naorReingoldToDDHDistinguisher` -/

private theorem dyadic_le_two_mul {m : ℕ} (hm : 0 < m) : dyadicSize m ≤ 2 * m := by
  unfold dyadicSize
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hm.ne')

/-- **Concrete Naor–Reingold group-PRF advantage bound (ideal uniform keys)**: for any query count
`q` bounding `adversary` on `(setup n).support`, the PRF advantage is bounded by
`dyadicSize (inLen n) * (Adv_DDH + 2 * (inLen n + 2 * q) / 2 ^ n + expectedInvOrder F setup n)`. -/
theorem advantage_wordRealGame_le_of_ddh (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n q : ℕ)
    (hQ : WithinPRFQueries F setup n q adversary) :
    Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      (dyadicSize (inLen n) : ℝ≥0) *
        (Game.advantage
          (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
          (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
          2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
          expectedInvOrder F setup n) := by
  refine F.advantage_naorReingoldWordGame_le_ideal setup inLen adversary n (fun _ => q) hQ
    fun d _ => ?_
  exact div_le_div_of_nonneg_left zero_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n _))

/-- **Concrete Naor–Reingold group-PRF advantage bound (executable fair-coin keys)**: adds the
explicit key-sampling slack `(inLen n + 1) / 2 ^ n` for `naorReingoldProbRealGame`. -/
theorem advantage_probRealGame_le_of_ddh (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n q : ℕ)
    (hQ : WithinPRFQueries F setup n q adversary) :
    Game.advantage (F.naorReingoldProbRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (dyadicSize (inLen n) : ℝ≥0) *
          (Game.advantage
            (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
            (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
            2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            expectedInvOrder F setup n) :=
  (Game.advantage_triangle _ (F.naorReingoldWordRealGame setup inLen adversary n) _).trans
    (add_le_add (F.advantage_naorReingoldProbRealGame_wordRealGame_le setup inLen adversary n)
      (advantage_wordRealGame_le_of_ddh F setup inLen adversary n q hQ))

/-- **Linear-in-`inLen n` concrete bound for `0 < inLen n`**: replaces `dyadicSize (inLen n)` by
`2 * inLen n` for `naorReingoldProbRealGame`. -/
theorem advantage_probRealGame_le_two_mul_inLen (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n q : ℕ) (hm : 0 < inLen n)
    (hQ : WithinPRFQueries F setup n q adversary) :
    Game.advantage (F.naorReingoldProbRealGame setup inLen adversary n)
      (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (2 * inLen n : ℝ≥0) *
          (Game.advantage
            (F.ddhRealGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n)
            (F.ddhRandomGame setup (F.naorReingoldToDDHDistinguisher inLen adversary) n) +
            2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            expectedInvOrder F setup n) := by
  refine (advantage_probRealGame_le_of_ddh F setup inLen adversary n q hQ).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact_mod_cast dyadic_le_two_mul hm

/-! ### Explicit polynomial halting schedules and `Game.IndistinguishableWithin` bounds -/

/-- Extract a monotone polynomial halting step schedule `T_red` for
`F.naorReingoldToDDHDistinguisher inLen adversary`. -/
theorem exists_withinDDHTime_naorReingoldToDDH {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinDDHTime F n T_red (F.naorReingoldToDDHDistinguisher inLen adversary) :=
  exists_monotone_withinDDHTime F (F.isPPT_naorReingoldToDDHDistinguisher hinLen hadversary)

/-- Extract a monotone polynomial scalar `WithinDDHTimeUpTo` schedule for
`F.naorReingoldToDDHDistinguisher` at any length bound `maxLen : ℕ → ℕ` (such as
`ddhInputLenBound descBound elemBound`). -/
theorem exists_withinDDHTimeUpTo_naorReingoldToDDH {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    (maxLen : ℕ → ℕ) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n, WithinDDHTimeUpTo F maxLen n (T_red (maxLen n))
        (F.naorReingoldToDDHDistinguisher inLen adversary) := by
  obtain ⟨T_red, hmono, hpoly, htime⟩ :=
    exists_withinDDHTime_naorReingoldToDDH F hinLen hadversary
  exact ⟨T_red, hmono, hpoly, fun n => ⟨T_red, fun m hm => hmono hm, htime n⟩⟩

/-- **Concrete `(t, q, ε)` `Game.IndistinguishableWithin` security of `naorReingoldWordRealGame`**
from scalar `WithinDDHTimeUpTo` DDH security with explicit reduction clock `redTime`. -/
theorem indistinguishableWithin_wordRealGame_of_ddh
    (setup : ℕ → PMF F.Desc) (inLen auxLen maxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTimeUpTo F maxLen) ε)
    (redTime : ℕ → ℕ × ℕ → ℕ) :
    Game.IndistinguishableWithin
      (F.naorReingoldWordRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen)
      (fun n r adv => WithinPRFTimeAndQueries F setup auxLen n r adv ∧
        WithinDDHTimeUpTo F maxLen n (redTime n r) (F.naorReingoldToDDHDistinguisher inLen adv))
      (fun n r => (dyadicSize (inLen n) : ℝ≥0) *
        (ε n (redTime n r) + 2 * (((inLen n + 2 * r.2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
          expectedInvOrder F setup n)) := by
  rintro n r adv ⟨⟨_, hq⟩, hred⟩
  refine (advantage_wordRealGame_le_of_ddh F setup inLen adv n r.2 hq).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact add_le_add (add_le_add (hDDH n (redTime n r) _ hred) le_rfl) le_rfl

/-- **Concrete `(t, q, ε)` `Game.IndistinguishableWithin` security of `naorReingoldProbRealGame`**
from scalar `WithinDDHTimeUpTo` DDH security with explicit reduction clock `redTime`. -/
theorem indistinguishableWithin_probRealGame_of_ddh
    (setup : ℕ → PMF F.Desc) (inLen auxLen maxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTimeUpTo F maxLen) ε)
    (redTime : ℕ → ℕ × ℕ → ℕ) :
    Game.IndistinguishableWithin
      (F.naorReingoldProbRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen)
      (fun n r adv => WithinPRFTimeAndQueries F setup auxLen n r adv ∧
        WithinDDHTimeUpTo F maxLen n (redTime n r) (F.naorReingoldToDDHDistinguisher inLen adv))
      (fun n r => ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (dyadicSize (inLen n) : ℝ≥0) *
          (ε n (redTime n r) + 2 * (((inLen n + 2 * r.2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            expectedInvOrder F setup n)) := by
  rintro n r adv ⟨⟨_, hq⟩, hred⟩
  refine (advantage_probRealGame_le_of_ddh F setup inLen adv n r.2 hq).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact add_le_add (add_le_add (hDDH n (redTime n r) _ hred) le_rfl) le_rfl

/-- **Concrete `(t, q, ε)` `Game.IndistinguishableWithin` security with explicit `2 * inLen n`
hybrid factor and prime-order lower bound `qMin`**: specializes
`indistinguishableWithin_probRealGame_of_ddh` for positive `inLen n` and
`qMin n ≤ F.order d`. -/
theorem indistinguishableWithin_probRealGame_qMin
    (setup : ℕ → PMF F.Desc) (inLen auxLen maxLen qMin : ℕ → ℕ)
    (hinPos : ∀ n, 0 < inLen n) (hq0 : ∀ n, 0 < qMin n)
    (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d)
    {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTimeUpTo F maxLen) ε)
    (redTime : ℕ → ℕ × ℕ → ℕ) :
    Game.IndistinguishableWithin
      (F.naorReingoldProbRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen)
      (fun n r adv => WithinPRFTimeAndQueries F setup auxLen n r adv ∧
        WithinDDHTimeUpTo F maxLen n (redTime n r) (F.naorReingoldToDDHDistinguisher inLen adv))
      (fun n r => ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
        (2 * inLen n : ℝ≥0) *
          (ε n (redTime n r) + 2 * (((inLen n + 2 * r.2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
            (qMin n : ℝ≥0)⁻¹)) := by
  rintro n r adv ⟨⟨_, hqAdv⟩, hred⟩
  refine (advantage_probRealGame_le_two_mul_inLen F setup inLen adv n r.2 (hinPos n) hqAdv).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact add_le_add
    (add_le_add (hDDH n (redTime n r) _ hred) le_rfl)
    (expectedInvOrder_le_of_order_ge F setup n (qMin n) (hq0 n) (hq n))

/-- **Concrete `(t, q, ε)` Naor–Reingold bound for any strict `IsOraclePPT` adversary**: produces
an explicit monotone polynomial reduction clock `T_red` such that for every `n` and query count `q`,
the advantage of `naorReingoldProbRealGame` is bounded using `ε n (T_red (maxLen n))`. -/
theorem advantage_probRealGame_le_of_ddhWithinTimeUpTo
    {setup : ℕ → PMF F.Desc} {inLen maxLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {ε : ℕ → ℕ → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTimeUpTo F maxLen) ε)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    ∃ T_red : ℕ → ℕ, Monotone T_red ∧ PolynomiallyBounded T_red ∧
      ∀ n q, WithinPRFQueries F setup n q adversary →
        Game.advantage (F.naorReingoldProbRealGame setup inLen adversary n)
          (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
          ((inLen n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n +
            (dyadicSize (inLen n) : ℝ≥0) *
              (ε n (T_red (maxLen n)) + 2 * (((inLen n + 2 * q : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) +
                expectedInvOrder F setup n) := by
  obtain ⟨T_red, hmono, hpoly, htime⟩ :=
    exists_withinDDHTimeUpTo_naorReingoldToDDH F hinLen hadversary maxLen
  refine ⟨T_red, hmono, hpoly, fun n q hq => ?_⟩
  refine (advantage_probRealGame_le_of_ddh F setup inLen adversary n q hq).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
  exact add_le_add (add_le_add (hDDH n (T_red (maxLen n)) _ (htime n)) le_rfl) le_rfl

/-- **Concrete multi-query Leftover Hash Lemma hop (`Game.IndistinguishableWithin`)**: replacing
hashed random group elements (`naorReingoldHashedGroupIdealGame`) by a uniform random bit-string
function (`naorReingoldHashedIdealGame`) incurs advantage at most
`q * (√(2 ^ (outLen n) / qMin n) / 2)`. -/
theorem indistinguishableWithin_hashedGroupIdeal_ideal
    (setup : ℕ → PMF F.Desc) (inLen outLen qMin : ℕ → ℕ) (bound : F.Desc → ℕ)
    (hq0 : ∀ n, 0 < qMin n)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ bound d)
    (hq : ∀ n, ∀ d ∈ (setup n).support, qMin n ≤ F.order d) :
    Game.IndistinguishableWithin
      (F.naorReingoldHashedGroupIdealGame setup inLen outLen bound)
      (F.naorReingoldHashedIdealGame setup inLen outLen bound)
      (fun n q adv => ∀ d ∈ (setup n).support,
        ∀ seed : BitString (outLen n * (2 * bound d + 1)),
          (adv n (F.withSeed.encDesc (d, List.ofFn seed))).IsQueryBounded q)
      (fun n q => (q : ℝ≥0) * (NNReal.sqrt ((2 : ℝ≥0) ^ (outLen n) / (qMin n : ℝ≥0)) / 2)) :=
  fun n q adv hQ =>
    F.advantage_naorReingoldHashedIdeal_le setup inLen outLen bound adv n q (qMin n)
      (hq0 n) (hbound n) (hq n) hQ

/-! ### Concrete-to-asymptotic recovery -/

/-- Recover asymptotic `F.DDH setup` from schedule-indexed concrete `WithinDDHTime` DDH security
when `ε` is negligible along every polynomially bounded step profile. -/
theorem ddh_of_withinDDHTime {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTime F) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n T)) :
    F.DDH setup := by
  intro distinguisher hD
  obtain ⟨T, _, hTpoly, htime⟩ := exists_monotone_withinDDHTime F hD
  exact negligible_of_le (hneg T hTpoly) fun n => hDDH n T distinguisher (htime n)

/-- Recover asymptotic `Game.Indistinguishable` security of `naorReingoldProbRealGame` against
`IsOraclePPT` directly from schedule-indexed concrete DDH security. -/
theorem indistinguishable_probRealGame_of_withinDDHTime {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHTime F) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n T)) :
    Game.Indistinguishable (F.naorReingoldProbRealGame setup inLen)
      (F.naorReingoldWordIdealGame setup inLen) (IsOraclePPT encBool) :=
  fun _ hadv =>
    (ddh_of_withinDDHTime hDDH hneg).negligible_naorReingoldProbGame hinLen hadv

/-- Recover uniform `PseudorandomFunction (F.naorReingoldSeededPRF desc bound expWidth expand)`
directly from schedule-indexed concrete DDH security. -/
theorem pseudorandomFunction_naorReingoldSeeded_of_ddh {F : PrimeOrderGroupFamily}
    {desc : ℕ → F.Desc} {bound : F.Desc → ℕ} {expWidth targetLen : ℕ → ℕ}
    {expand : List Bool → List Bool} {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame (fun n => PMF.pure (desc n)))
      (F.ddhRandomGame (fun n => PMF.pure (desc n)))
      (WithinDDHTime F) ε)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => ε n T))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_poly : ComputableInPolyTime bound F.encDesc encUnary)
    (hbound : ∀ n, ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound (desc n))
    (hexpWidth_poly : ComputableInPolyTime expWidth encUnary encUnary)
    (hexpWidth : ∀ n, (F.order (desc n)).size + n ≤ expWidth n)
    (hexpand : PseudorandomGenerator expand targetLen)
    (htarget : ∀ n, (n + 1) * expWidth n + n * (2 * bound (desc n) + 1) ≤ targetLen n)
    (hord : Negligible fun n => (2 : ℝ≥0) ^ n / (F.order (desc n) : ℝ≥0)) :
    PseudorandomFunction (F.naorReingoldSeededPRF desc bound expWidth expand) :=
  (ddh_of_withinDDHTime hDDH hneg).pseudorandomFunction_naorReingoldSeeded
    hdesc hbound_poly hbound hexpWidth_poly hexpWidth hexpand htarget hord

end Cslib.Crypto.PrimeOrderGroupFamily.NaorReingold
