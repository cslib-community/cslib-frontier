/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Two-Index Extraction and Salted Square-DH to CDH Reduction

Proves:
1. A zero-loss, query-preserving reduction `twoIndexToSqDH` from the malicious-receiver two-index
   extraction experiment `saltedOneOfNOTTwoIndexExp` to `saltedSqDHExperiment` whenever distinct
   branch indices have unit difference in `ZMod q` (in particular for any prime `q` with `n <= q`).
2. A quantitative polarization reduction `saltedSqDHToCDH` showing
   `succProbability (saltedSqDHExperiment)^2 <= succProbability (saltedCDHExperiment)` over any
   prime `q` (handling both `q = 2` and odd primes via Jensen's inequality
   `Game.sq_sub_mul_le_bind`), valid against every `BitFixingOracle` `O`.
3. Constant-zero sanity bounds `prob_const_zero_sqdh_le` and `prob_const_zero_cdh_le` over `ZMod p`
   for prime `p`, reused by non-vacuity witnesses.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.twoIndexToSqDH`: exact zero-loss two-index to Square-DH
  reduction.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedSqDHToCDH`: polarization Square-DH to CDH reduction.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_twoIndexToSqDH`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedSqDHToCDH`: query-budget preservation.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTTwoIndex_le_sqdh`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTTwoIndex_le_sqdh_of_prime`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.airom_saltedOneOfNOTTwoIndex_le_sqdh`: exact zero-loss
  two-index to Square-DH bounds.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.sq_succProbability_saltedSqDH_le_cdh`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.succProbability_saltedSqDH_le_sqrt_cdh`: quantitative
  Square-DH to CDH bounds against any bit-fixing oracle `O`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.prob_const_zero_sqdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.prob_const_zero_cdh_le`: constant-zero sanity bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Exact Zero-Loss Two-Index Extraction to Square-DH -/

/-- Exact query-preserving reduction from malicious-receiver two-index extraction to salted
Square-DH: given `(i, j, k_i, k_j)`, output `((j - i)⁻¹) • (k_i - k_j)`. -/
@[expose] public noncomputable def twoIndexToSqDH {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (B : SaltedOneOfNOTTwoIndexOnline Salt G n mLen) :
    SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G :=
  fun inp => do
    let out ← B inp
    pure (((out.idx₁.val : ZMod q) - (out.idx₀.val : ZMod q))⁻¹ • (out.key₀ - out.key₁))

/-- `twoIndexToSqDH` preserves any query budget `Q`. -/
public theorem isQueryBounded_twoIndexToSqDH {Salt G : Type} {q n mLen Q : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    {B : SaltedOneOfNOTTwoIndexOnline Salt G n mLen} (hB : ∀ v, (B v).IsQueryBounded Q)
    (v : SaltedPKInput Salt G) :
    (twoIndexToSqDH (q := q) B v).IsQueryBounded Q :=
  ((hB v).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero Q).le

/-- Distinct indices `i != j : Fin n` have unit difference in `ZMod q` whenever `q` is prime and
`n <= q`. -/
public theorem isUnit_sub_of_prime {q n : ℕ} [Fact q.Prime] (hnq : n ≤ q)
    {i j : Fin n} (hij : i ≠ j) :
    IsUnit ((j.val : ZMod q) - (i.val : ZMod q)) := by
  let d : ZMod q := (j.val : ZMod q) - (i.val : ZMod q)
  have hne : d ≠ 0 := fun hzero => hij (Fin.ext <| by
    have heq : (j.val : ZMod q) = (i.val : ZMod q) := sub_eq_zero.mp hzero
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hnq),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hnq)] at hv
    exact hv.symm)
  have hval_ne : d.val ≠ 0 := fun hv => hne (by
    rw [← ZMod.natCast_zmod_val d, hv, Nat.cast_zero])
  have hcop : d.val.Coprime q := ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr fun hdvd =>
    hval_ne (Nat.eq_zero_of_dvd_of_lt hdvd d.val_lt)).symm
  change IsUnit d
  rw [← ZMod.natCast_zmod_val d]
  exact (ZMod.isUnit_iff_coprime d.val q).mpr hcop

private theorem twoIndex_win_implies_sqdh {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (x : ZMod q)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (out : SaltedOneOfNOTTwoIndexOutput G n)
    (hwin : out.idx₀ ≠ out.idx₁ ∧
      out.key₀ = oneOfNOTSenderKey g x out.recMsg out.idx₀ ∧
      out.key₁ = oneOfNOTSenderKey g x out.recMsg out.idx₁) :
    ((out.idx₁.val : ZMod q) - (out.idx₀.val : ZMod q))⁻¹ • (out.key₀ - out.key₁) =
      (x * x) • g := by
  obtain ⟨hne, hk0, hk1⟩ := hwin
  rw [hk0, hk1, oneOfNOTSenderKey_sub, ← mul_smul]
  have hu := hunit out.idx₀ out.idx₁ hne
  have hinv : ((out.idx₁.val : ZMod q) - (out.idx₀.val : ZMod q))⁻¹ *
      ((out.idx₁.val : ZMod q) - (out.idx₀.val : ZMod q)) = 1 := by
    rw [mul_comm]
    exact ZMod.mul_inv_of_unit ((out.idx₁.val : ZMod q) - (out.idx₀.val : ZMod q)) hu
  rw [hinv, one_smul]

private theorem eval_twoIndex_le_sqdh_fixed {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    (a : Salt) (x : ZMod q) (B : SaltedOneOfNOTTwoIndexOnline Salt G n mLen) :
    ProbComp.eval ((do
      let out ← B ⟨a, x • g⟩
      pure (@decide (out.idx₀ ≠ out.idx₁ ∧
        out.key₀ = oneOfNOTSenderKey g x out.recMsg out.idx₀ ∧
        out.key₁ = oneOfNOTSenderKey g x out.recMsg out.idx₁)
        (Classical.propDecidable _))).run fun d => pure (H d)) true ≤
    ProbComp.eval ((do
      let w ← twoIndexToSqDH (q := q) B ⟨a, x • g⟩
      pure (@decide (w = (x * x) • g) (Classical.propDecidable _))).run
        fun d => pure (H d)) true := by
  simp only [twoIndexToSqDH, run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
  refine tsum_le_tsum fun out => mul_le_mul_right ?_ _
  by_cases hwin : out.idx₀ ≠ out.idx₁ ∧
      out.key₀ = oneOfNOTSenderKey g x out.recMsg out.idx₀ ∧
      out.key₁ = oneOfNOTSenderKey g x out.recMsg out.idx₁
  · have hsq := twoIndex_win_implies_sqdh g x hunit out hwin
    have hdec : @decide (((out.idx₁.val : ZMod q) - (out.idx₀.val : ZMod q))⁻¹ •
        (out.key₀ - out.key₁) = (x * x) • g) (Classical.propDecidable _) = true := by
      simp only [decide_eq_true_eq]
      exact hsq
    rw [hdec]
    simp only [ite_true]
    split_ifs <;> simp
  · simp [hwin]

/-- Exact zero-loss `(P, Q)`-`BF-ROM` reduction from malicious-receiver two-index extraction to
salted Square-DH. -/
public theorem bfrom_saltedOneOfNOTTwoIndex_le_sqdh {Salt G : Type} {q n mLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    (g : G) (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTTwoIndexOnline Salt G n mLen) :
    (Game.succProbability (bfromGame O (saltedOneOfNOTTwoIndexExp q g) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedSqDHExperiment q g)
        (twoIndexToSqDH (q := q) B)) : ℝ) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [bfromGame, evalAgainstOracle, saltedOneOfNOTTwoIndexExp, saltedSqDHExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
  refine tsum_le_tsum fun H => mul_le_mul_right ?_ _
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  refine tsum_le_tsum fun x => ?_
  have h := eval_twoIndex_le_sqdh_fixed g hunit H a x B
  simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply] at h
  exact mul_le_mul_right h _

/-- Prime-order corollary of `bfrom_saltedOneOfNOTTwoIndex_le_sqdh` for `n <= q`. -/
public theorem bfrom_saltedOneOfNOTTwoIndex_le_sqdh_of_prime {Salt G : Type} {q n mLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (hnq : n ≤ q) (g : G)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTTwoIndexOnline Salt G n mLen) :
    (Game.succProbability (bfromGame O (saltedOneOfNOTTwoIndexExp q g) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (saltedSqDHExperiment q g)
        (twoIndexToSqDH (q := q) B)) : ℝ) :=
  bfrom_saltedOneOfNOTTwoIndex_le_sqdh g (fun _ _ h => isUnit_sub_of_prime hnq h) O B

/-- Exact zero-loss `(S, Q)`-`AI-ROM` reduction from two-index extraction to salted Square-DH. -/
public theorem airom_saltedOneOfNOTTwoIndex_le_sqdh {Salt G : Type} {q n mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    (g : G) (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (A : AIROMAdversary (SaltedOneOfNOTDomain Salt G n) (BitString mLen) S
      (SaltedPKInput Salt G) (SaltedOneOfNOTTwoIndexOutput G n)) :
    (Game.succProbability (saltedOneOfNOTTwoIndexGame q g A) : ℝ) ≤
      (Game.succProbability (saltedSqDHGame q g
        { preprocess := A.preprocess
          online := fun σ => twoIndexToSqDH (q := q) (A.online σ) }) : ℝ) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [saltedOneOfNOTTwoIndexGame, saltedSqDHGame, airomGame, saltedOneOfNOTTwoIndexExp,
    saltedSqDHExperiment, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_apply]
  refine tsum_le_tsum fun H => mul_le_mul_right ?_ _
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  refine tsum_le_tsum fun x => ?_
  have h := eval_twoIndex_le_sqdh_fixed g hunit H a x (A.online (A.preprocess H))
  simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply] at h
  exact mul_le_mul_right h _

/-! ### Polarization Square-DH to CDH Reduction -/

/-- Polarization Square-DH to CDH reduction over `(G, g)`: solves `q = 2` directly and for odd
prime `q` queries `sqAdv` on `pk₀ + pk₁` and `pk₀ - pk₁`, returning `((q + 1) / 2)^2 • (z₁ - z₂)`.
-/
@[expose] public noncomputable def saltedSqDHToCDH {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] (g : G)
    (sqAdv : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G) :
    SaltedCDHInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G :=
  fun inp =>
    if q < 3 then
      pure (if inp.pk₀ = g ∧ inp.pk₁ = g then g else 0)
    else do
      let z₁ ← sqAdv ⟨inp.salt, inp.pk₀ + inp.pk₁⟩
      let z₂ ← sqAdv ⟨inp.salt, inp.pk₀ - inp.pk₁⟩
      pure (((((q + 1) / 2 : ℕ) : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q)) • (z₁ - z₂))

/-- `saltedSqDHToCDH` doubles any query budget `Q`. -/
public theorem isQueryBounded_saltedSqDHToCDH {Salt G : Type} {q n mLen Q : ℕ}
    [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] (g : G)
    {sqAdv : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G}
    (hSq : ∀ v, (sqAdv v).IsQueryBounded Q) (inp : SaltedCDHInput Salt G) :
    (saltedSqDHToCDH (q := q) g sqAdv inp).IsQueryBounded (2 * Q) := by
  unfold saltedSqDHToCDH
  by_cases hq3 : q < 3
  · simp only [ite_eq_left hq3]
    exact .pure _ _
  · simp only [ite_eq_right hq3]
    refine ((hSq ⟨inp.salt, inp.pk₀ + inp.pk₁⟩).bind (m := Q) fun z₁ =>
      ((hSq ⟨inp.salt, inp.pk₀ - inp.pk₁⟩).bind (m := 0) fun z₂ =>
        .pure (((((q + 1) / 2 : ℕ) : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q)) • (z₁ - z₂)) 0).mono
        (Nat.add_zero Q).le).mono ?_
    omega

private theorem zmod_two_mul_half_add_one (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) :
    (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
  rcases hq.odd_of_ne_two h2 with ⟨k, hk⟩
  have hdiv : 2 * ((q + 1) / 2) = q + 1 := by omega
  rw [← Nat.cast_two, ← Nat.cast_mul, hdiv, Nat.cast_add, ZMod.natCast_self, zero_add,
    Nat.cast_one]

private def zmodPolarEquiv (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) :
    ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun p :=
    let inv2 : ZMod q := (((q + 1) / 2 : ℕ) : ZMod q)
    (inv2 * (p.1 + p.2), inv2 * (p.1 - p.2))
  left_inv p := by
    have h2m := zmod_two_mul_half_add_one q hq h2
    ext <;> dsimp
    · linear_combination p.1 * h2m
    · linear_combination p.2 * h2m
  right_inv p := by
    have h2m := zmod_two_mul_half_add_one q hq h2
    ext <;> dsimp
    · linear_combination p.1 * h2m
    · linear_combination p.2 * h2m

private theorem sqDHToCDH_orderTwo_fixed {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (h2 : q = 2) (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) (a : Salt)
    (sqAdv : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        ProbComp.eval ((do
          let w ← saltedSqDHToCDH (q := q) g sqAdv ⟨a, x • g, y • g⟩
          pure (@decide (w = (x * y) • g) (Classical.propDecidable _))).run
          fun d => pure (H d))) true = 1 := by
  have hlt : q < 3 := by omega
  have hz2 (z : ZMod q) : z = 0 ∨ z = 1 := by
    have hv : z.val < 2 := h2 ▸ z.val_lt
    rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h
    · exact Or.inl (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero])
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one])
  have hpt (x y : ZMod q) :
      ((if x • g = g ∧ y • g = g then g else (0 : G)) = (x * y) • g) := by
    have h0g : (0 : G) ≠ g := fun h => by
      have h01 : (0 : ZMod q) = 1 := hg (by simpa using h)
      have hval : (0 : ℕ) = (1 : ZMod q).val := by
        simpa [ZMod.val_zero] using congrArg ZMod.val h01
      subst h2
      exact absurd hval (by decide)
    rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;> simp [h0g]
  simp only [saltedSqDHToCDH, ite_eq_left hlt, run_pure, pure_bind, ProbComp.eval_pure]
  have heq (x y : ZMod q) :
      @decide ((if x • g = g ∧ y • g = g then g else 0) = (x * y) • g)
        (Classical.propDecidable _) = true := by
    simp only [decide_eq_true_iff]
    exact hpt x y
  simp_rw [heq, PMF.bind_const, PMF.pure_apply_self]

private theorem sqDHToCDH_odd_pt {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (h2 : q ≠ 2) (g : G)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) (a : Salt)
    (sqAdv : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G)
    (x y : ZMod q) :
    ProbComp.eval ((sqAdv ⟨a, (x + y) • g⟩).run fun d => pure (H d)) (((x + y) * (x + y)) • g) *
      ProbComp.eval ((sqAdv ⟨a, (x - y) • g⟩).run fun d => pure (H d))
        (((x - y) * (x - y)) • g) ≤
    ProbComp.eval ((do
      let w ← saltedSqDHToCDH (q := q) g sqAdv ⟨a, x • g, y • g⟩
      pure (@decide (w = (x * y) • g) (Classical.propDecidable _))).run
        fun d => pure (H d)) true := by
  have h2le := (Fact.out : q.Prime).two_le
  have hnlt : ¬ q < 3 := by omega
  have h2m := zmod_two_mul_half_add_one q Fact.out h2
  have hex : ((((q + 1) / 2 : ℕ) : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q)) •
      ((((x + y) * (x + y)) • g) - (((x - y) * (x - y)) • g)) = (x * y) • g := by
    rw [← sub_smul, ← mul_smul]
    refine congrArg (· • g) ?_
    linear_combination (2 * (((q + 1) / 2 : ℕ) : ZMod q) + 1) * (x * y) * h2m
  let p₁ := ProbComp.eval ((sqAdv ⟨a, (x + y) • g⟩).run fun d => pure (H d))
  let p₂ := ProbComp.eval ((sqAdv ⟨a, (x - y) • g⟩).run fun d => pure (H d))
  let inv2 : ZMod q := (((q + 1) / 2 : ℕ) : ZMod q)
  simp only [saltedSqDHToCDH, ite_eq_right hnlt, run_bind, run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, ← add_smul, ← sub_smul, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
  have hterm : p₁ (((x + y) * (x + y)) • g) * p₂ (((x - y) * (x - y)) • g) ≤
      p₁ (((x + y) * (x + y)) • g) * ∑' z₂, p₂ z₂ *
        PMF.pure (@decide ((inv2 * inv2) • ((((x + y) * (x + y)) • g) - z₂) = (x * y) • g)
          (Classical.propDecidable _)) true := by
    refine mul_le_mul_right ((le_tsum (f := fun z₂ => p₂ z₂ *
      PMF.pure (@decide ((inv2 * inv2) • ((((x + y) * (x + y)) • g) - z₂) = (x * y) • g)
        (Classical.propDecidable _)) true)
      (((x - y) * (x - y)) • g)).trans' ?_) _
    have hdec : @decide ((inv2 * inv2) • ((((x + y) * (x + y)) • g) - (((x - y) * (x - y)) • g)) =
        (x * y) • g) (Classical.propDecidable _) = true := by
      simp only [decide_eq_true_eq]
      exact hex
    simp [hdec]
  exact hterm.trans (le_tsum (f := fun z₁ => p₁ z₁ * ∑' z₂, p₂ z₂ *
    PMF.pure (@decide ((inv2 * inv2) • (z₁ - z₂) = (x * y) • g)
      (Classical.propDecidable _)) true)
    (((x + y) * (x + y)) • g))

private theorem sqDHToCDH_odd_fixed {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (h2 : q ≠ 2) (g : G)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) (a : Salt)
    (sqAdv : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G) :
    (((PMF.uniformOfFintype (ZMod q)).bind fun s =>
      ProbComp.eval ((do
        let w ← sqAdv ⟨a, s • g⟩
        pure (@decide (w = (s * s) • g) (Classical.propDecidable _))).run
        fun d => pure (H d))) true) ^ 2 ≤
    ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        ProbComp.eval ((do
          let w ← saltedSqDHToCDH (q := q) g sqAdv ⟨a, x • g, y • g⟩
          pure (@decide (w = (x * y) • g) (Classical.propDecidable _))).run
          fun d => pure (H d))) true := by
  let pSucc (s : ZMod q) : ℝ≥0∞ :=
    ProbComp.eval ((sqAdv ⟨a, s • g⟩).run fun d => pure (H d)) ((s * s) • g)
  have hG : ((PMF.uniformOfFintype (ZMod q)).bind fun s =>
      ProbComp.eval ((do
        let w ← sqAdv ⟨a, s • g⟩
        pure (@decide (w = (s * s) • g) (Classical.propDecidable _))).run
        fun d => pure (H d))) true = ∑ s : ZMod q, (q : ℝ≥0∞)⁻¹ * pSucc s := by
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype,
      run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
    simp [pSucc, PMF.pure_apply]
  have hsq : (∑ s : ZMod q, (q : ℝ≥0∞)⁻¹ * pSucc s) ^ 2 =
      ∑ p : ZMod q × ZMod q, (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞)⁻¹ * (pSucc p.1 * pSucc p.2)) := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
  rw [hG, hsq, ← (zmodPolarEquiv q Fact.out h2).sum_comp, Fintype.sum_prod_type, PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_right (sqDHToCDH_odd_pt h2 g H a sqAdv x y) _

/-- **Quantitative Square-DH to CDH reduction in `BF-ROM`:** for every prime `q` and every
bit-fixing oracle `O`, squaring the Square-DH success probability is at most the CDH success
probability of `saltedSqDHToCDH g sqAdv`. -/
public theorem sq_succProbability_saltedSqDH_le_cdh {Salt G : Type} {q n mLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (sqAdv : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G) :
    (Game.succProbability (bfromGame O (saltedSqDHExperiment q g) sqAdv) : ℝ) ^ 2 ≤
      (Game.succProbability (bfromGame O (saltedCDHExperiment q g)
      (saltedSqDHToCDH (q := q) g sqAdv)) : ℝ) := by
  let μ : PMF ((SaltedOneOfNOTDomain Salt G n → BitString mLen) × Salt) :=
    O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).map (H, ·)
  let Gsq (p : (SaltedOneOfNOTDomain Salt G n → BitString mLen) × Salt) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun s =>
      ProbComp.eval ((do
        let w ← sqAdv ⟨p.2, s • g⟩
        pure (@decide (w = (s * s) • g) (Classical.propDecidable _))).run fun d => pure (p.1 d))
  let Hcdh (p : (SaltedOneOfNOTDomain Salt G n → BitString mLen) × Salt) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        ProbComp.eval ((do
          let w ← saltedSqDHToCDH (q := q) g sqAdv ⟨p.2, x • g, y • g⟩
          pure (@decide (w = (x * y) • g) (Classical.propDecidable _))).run fun d => pure (p.1 d))
  have hbind := Game.sq_sub_mul_le_bind (κ := 0) μ Gsq Hcdh fun p _ => ?_
  · have hG : μ.bind Gsq = bfromGame O (saltedSqDHExperiment q g) sqAdv := by
      simp [μ, Gsq, bfromGame, evalAgainstOracle, saltedSqDHExperiment, PMF.bind_map,
        Function.comp_def, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hH : μ.bind Hcdh =
        bfromGame O (saltedCDHExperiment q g) (saltedSqDHToCDH (q := q) g sqAdv) := by
      simp [μ, Hcdh, bfromGame, evalAgainstOracle, saltedCDHExperiment, PMF.bind_map,
        Function.comp_def, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    simpa only [hG, hH, zero_mul, sub_zero] using hbind
  · by_cases h2 : q = 2
    · have hs1 : Game.succProbability (Hcdh p) = 1 := by
        rw [Game.succProbability, sqDHToCDH_orderTwo_fixed h2 g hg p.1 p.2 sqAdv,
          ENNReal.toNNReal_one]
      have hs0 : (Game.succProbability (Gsq p) : ℝ) ≤ 1 := by
        simpa [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using
          Probability.PMF.toReal_apply_le_one (Gsq p) true
      rw [hs1, NNReal.coe_one, zero_mul, sub_zero]
      exact pow_le_one₀ (NNReal.coe_nonneg _) hs0
    · have hENN := sqDHToCDH_odd_fixed h2 g p.1 p.2 sqAdv
      ennreal_to_real at hENN
      simpa [Gsq, Hcdh, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, sub_zero] using hENN

/-- Square-root corollary of `sq_succProbability_saltedSqDH_le_cdh`. -/
public theorem succProbability_saltedSqDH_le_sqrt_cdh {Salt G : Type} {q n mLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (sqAdv : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G) :
    (Game.succProbability (bfromGame O (saltedSqDHExperiment q g) sqAdv) : ℝ) ≤
      Real.sqrt (Game.succProbability (bfromGame O (saltedCDHExperiment q g)
        (saltedSqDHToCDH (q := q) g sqAdv)) : ℝ) :=
  Real.le_sqrt_of_sq_le (sq_succProbability_saltedSqDH_le_cdh g hg O sqAdv)

/-! ### Constant-Zero Sanity Bounds Over `ZMod p` -/

private theorem prob_const_zero_cell {Salt : Type} {p n mLen : ℕ} [Fact p.Prime] {α : Type}
    (target : ZMod p)
    (C : α → ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt (ZMod p) n => BitString mLen)
      (ZMod p))
    (h1 : ∀ (c : α) (H : SaltedOneOfNOTDomain Salt (ZMod p) n → BitString mLen),
      Pr[(fun w => decide (w = (0 : ZMod p))) <$> (C c).run fun d => pure (H d)] = 1)
    (c : α) (H : SaltedOneOfNOTDomain Salt (ZMod p) n → BitString mLen) :
    Pr[(do
      let w ← C c
      pure (@decide (w = target) (Classical.propDecidable _))).run fun d => pure (H d)] =
    if target = 0 then 1 else 0 := by
  have hdec : (do
      let w ← C c
      pure (@decide (w = target) (Classical.propDecidable _))).run (fun d => pure (H d)) =
      (fun w => decide (w = target)) <$> (C c).run fun d => pure (H d) := by
    rw [run_bind, map_eq_pure_bind]
    exact congrArg (Bind.bind _) (funext fun w =>
      congrArg pure (decide_eq_decide.mpr Iff.rfl))
  rw [hdec]
  by_cases ht : target = 0
  · subst ht
    simpa using h1 c H
  · rw [ite_eq_right ht]
    let prog := (C c).run fun d => pure (H d)
    have hs := Probability.PMF.sum_toReal (ProbComp.eval prog)
    have hp : ((ProbComp.eval prog) 0).toReal + ((ProbComp.eval prog) target).toReal ≤ 1 := by
      rw [← hs, ← Finset.sum_pair (f := fun w => ((ProbComp.eval prog) w).toReal) (Ne.symm ht)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    have h1' : ((ProbComp.eval prog) 0).toReal = 1 := by
      simpa [prog, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_apply_singleton] using h1 c H
    have hnn : 0 ≤ ((ProbComp.eval prog) target).toReal := ENNReal.toReal_nonneg
    have hz : ((ProbComp.eval prog) target).toReal = 0 := by linarith
    simpa [prog, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_singleton] using hz

private theorem zmod_prime_mul_eq_zero {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hdvd : p ∣ x.val * y.val := by
      have hv : (x.val * y.val : ZMod p) = 0 := by
        simpa [ZMod.natCast_zmod_val] using h
      exact (ZMod.natCast_eq_zero_iff (x.val * y.val) p).mp (by simpa using hv)
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hx | hy
    · exact Or.inl (ZMod.natCast_zmod_val x ▸ (ZMod.natCast_eq_zero_iff _ p).mpr hx)
    · exact Or.inr (ZMod.natCast_zmod_val y ▸ (ZMod.natCast_eq_zero_iff _ p).mpr hy)
  · rintro (rfl | rfl) <;> simp

/-- Any oracle algorithm outputting `0` with probability `1` wins salted Square-DH over
`(ZMod p, 1)` (for prime `p`) with probability at most `1 / p`. -/
public theorem prob_const_zero_sqdh_le {Salt : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {p n mLen P : ℕ} [Fact p.Prime]
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt (ZMod p) n) (BitString mLen) P)
    (C : SaltedPKInput Salt (ZMod p) →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt (ZMod p) n => BitString mLen) (ZMod p))
    (h1 : ∀ (c : SaltedPKInput Salt (ZMod p))
      (H : SaltedOneOfNOTDomain Salt (ZMod p) n → BitString mLen),
      Pr[(fun w => decide (w = (0 : ZMod p))) <$> (C c).run fun d => pure (H d)] = 1) :
    (Game.succProbability (bfromGame O (saltedSqDHExperiment p (1 : ZMod p)) C) : ℝ) ≤
      1 / (p : ℝ) := by
  have hp_sq (x : ZMod p) : (x * x) • (1 : ZMod p) = 0 ↔ x = 0 := by
    rw [smul_eq_mul, mul_one, zmod_prime_mul_eq_zero, or_self]
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [saltedSqDHExperiment, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_bind_apply_toReal]
  have hinner (a : Salt) :
      Pr[(do
        let x ← ProbOracleComp.sample ($ᵗ ZMod p)
        let w ← C ⟨a, x • (1 : ZMod p)⟩
        pure (@decide (w = (x * x) • (1 : ZMod p)) (Classical.propDecidable _))).run
        fun d => pure (H d)] = 1 / (p : ℝ) := by
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card]
    have hc : ∑ x : ZMod p,
        Pr[(do
          let w ← C ⟨a, x • (1 : ZMod p)⟩
          pure (@decide (w = (x * x) • (1 : ZMod p)) (Classical.propDecidable _))).run
          fun d => pure (H d)] = 1 := by
      simp_rw [prob_const_zero_cell _ C h1 _ H, hp_sq]
      simp
    rw [hc]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  exact (div_le_iff₀ (by positivity)).mpr (le_of_eq (by ring))

/-- Any oracle algorithm outputting `0` with probability `1` wins salted CDH over `(ZMod p, 1)`
(for prime `p`) with probability at most `2 / p`. -/
public theorem prob_const_zero_cdh_le {Salt : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {p n mLen P : ℕ} [Fact p.Prime]
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt (ZMod p) n) (BitString mLen) P)
    (C : SaltedCDHInput Salt (ZMod p) →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt (ZMod p) n => BitString mLen) (ZMod p))
    (h1 : ∀ (c : SaltedCDHInput Salt (ZMod p))
      (H : SaltedOneOfNOTDomain Salt (ZMod p) n → BitString mLen),
      Pr[(fun w => decide (w = (0 : ZMod p))) <$> (C c).run fun d => pure (H d)] = 1) :
    (Game.succProbability (bfromGame O (saltedCDHExperiment p (1 : ZMod p)) C) : ℝ) ≤
      2 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hxy (x y : ZMod p) : (x * y) • (1 : ZMod p) = 0 ↔ x = 0 ∨ y = 0 := by
    rw [smul_eq_mul, mul_one, zmod_prime_mul_eq_zero]
  have hsum_xy : ∑ x : ZMod p, (∑ y : ZMod p, (if x = 0 ∨ y = 0 then (1 : ℝ) else 0)) / (p : ℝ) ≤
      2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have h0 : (∑ y : ZMod p, (if (0 : ZMod p) = 0 ∨ y = 0 then (1 : ℝ) else 0)) / (p : ℝ) = 1 := by
      simp [ZMod.card]
    have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
        (∑ y : ZMod p, (if x = 0 ∨ y = 0 then (1 : ℝ) else 0)) / (p : ℝ) ≤ 1 := by
      have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
          (∑ y : ZMod p, (if x = 0 ∨ y = 0 then (1 : ℝ) else 0)) / (p : ℝ) = 1 / (p : ℝ) :=
        fun x hx => by simp [Finset.ne_of_mem_erase hx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      rw [mul_one_div]
      exact (div_le_one hp_pos).mpr hle
    linarith
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  rw [saltedCDHExperiment, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_bind_apply_toReal]
  have hinner (a : Salt) :
      Pr[(do
        let x ← ProbOracleComp.sample ($ᵗ ZMod p)
        let y ← ProbOracleComp.sample ($ᵗ ZMod p)
        let w ← C ⟨a, x • (1 : ZMod p), y • (1 : ZMod p)⟩
        pure (@decide (w = (x * y) • (1 : ZMod p)) (Classical.propDecidable _))).run
        fun d => pure (H d)] ≤ 2 / (p : ℝ) := by
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    refine (Finset.sum_congr rfl fun x _ => ?_).le.trans hsum_xy
    rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, ZMod.card]
    refine congrArg (· / (p : ℝ)) (Finset.sum_congr rfl fun y _ => ?_)
    rw [prob_const_zero_cell _ C h1 _ H]
    simp only [hxy]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Salt)) fun a _ => hinner a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Salt))).mpr (by linarith)

private theorem saltedSqDHExp_witness :
    (Game.succProbability (airomGame (saltedSqDHExperiment (Salt := Unit) (n := 2) (mLen := 1)
      2 (1 : ZMod 2)) ⟨fun _ => Fin.elim0, fun _ _ => pure 0⟩) : ℝ) = 1 / 2 := by
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hi (H : SaltedOneOfNOTDomain Unit (ZMod 2) 2 → BitString 1) :
      Pr[(saltedSqDHExperiment (Salt := Unit) (n := 2) (mLen := 1) 2 (1 : ZMod 2)
        (fun _ => pure 0)).run fun d => pure (H d)] = 1 / 2 := by
    simp only [saltedSqDHExperiment, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, Fintype.card_unique, ZMod.card,
      Nat.cast_one, Nat.cast_ofNat, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, div_one]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp
  simp_rw [hi, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private example :
    (Game.succProbability (saltedSqDHGame (Salt := Unit) (n := 2) (mLen := 1) (S := 0)
      2 (1 : ZMod 2) ⟨fun _ => Fin.elim0, fun _ _ => pure 0⟩) : ℝ) = 1 / 2 :=
  saltedSqDHExp_witness

private theorem saltedCDHExp_witness :
    (Game.succProbability (airomGame (saltedCDHExperiment (Salt := Unit) (n := 2) (mLen := 1)
      2 (1 : ZMod 2)) ⟨fun _ => Fin.elim0, fun _ _ => pure 0⟩) : ℝ) = 3 / 4 := by
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hi (H : SaltedOneOfNOTDomain Unit (ZMod 2) 2 → BitString 1) :
      Pr[(saltedCDHExperiment (Salt := Unit) (n := 2) (mLen := 1) 2 (1 : ZMod 2)
        (fun _ => pure 0)).run fun d => pure (H d)] = 3 / 4 := by
    simp only [saltedCDHExperiment, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      Probability.PMF.uniformOfFintype_bind_apply_toReal, Fintype.card_unique, ZMod.card,
      Nat.cast_one, Nat.cast_ofNat, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, div_one]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp
    norm_num
  simp_rw [hi, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private example :
    (Game.succProbability (saltedCDHGame (Salt := Unit) (n := 2) (mLen := 1) (S := 0)
      2 (1 : ZMod 2) ⟨fun _ => Fin.elim0, fun _ _ => pure 0⟩) : ℝ) = 3 / 4 :=
  saltedCDHExp_witness

end Cslib.Crypto.AIROM.SaltedOneOfNOT
