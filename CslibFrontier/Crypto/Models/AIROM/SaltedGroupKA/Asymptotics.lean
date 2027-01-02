/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Bounds
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Sharp Asymptotic `Negligible` Lifts and Closed `T = 1` Non-Vacuity Witnesses

Lifts the concrete `(S, T)`-`AI-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupKA.Bounds` through
`Cslib.Crypto.AIROM.negligible_of_airom_poly` to sharp `Filter.Eventually` `Negligible` theorems
requiring only `PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`
(NO redundant `2 ^ n <= |Salt n|` hypothesis!), and negligible per-budget BD-CDH extraction bounds.

Also provides closed `T = 1` concrete (`BF-ROM`, `AI-ROM`, `S = 0` pure-ROM) and asymptotic
(`Negligible`) non-vacuity witnesses on 3-party Burmester-Desmedt over prime-order `ZMod p`.

**Scope disclosure (tracking issue #25914):** Conditional `*_of_cdh_le` theorems are intermediate
reduction steps for computationally unbounded query-bounded adversaries without an adversary
efficiency class or reduction efficiency certificate; standalone computational BD-CDH security of
salted group key agreement remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedGroupKA.negligible_airom_saltedGroupKARealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.negligible_airom_saltedGroupKALR_of_cdh_le`: sharp
  `Filter.Eventually` `Negligible` lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupKA

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Sharp `Filter.Eventually` Asymptotic `Negligible` Lifts -/

section Asymptotic

variable {F G Salt Sid State : ℕ → Type} {m kLen : ℕ → ℕ}
  [∀ n, CommRing (F n)] [∀ n, Fintype (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
  [∀ n, NeZero (m n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Sid n)] [∀ n, DecidableEq (Sid n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]

private theorem bfrom_empty_succProb_eq {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α) (v : D → R) :
    bfromGame (⟨∅, le_rfl, v⟩ : BitFixingOracle D R 0) exp B =
      bfromGame (⟨∅, Nat.zero_le P, v⟩ : BitFixingOracle D R P) exp B := by
  simp only [bfromGame, evalAgainstOracle, BitFixingOracle.toPMF_empty_eq_uniformOracle]

private theorem airom_zero_advice_rr_le {F G Salt Sid State : Type} {m kLen q T s : ℕ}
    [CommRing F] [Fintype F] [AddCommGroup G] [Module F G] [NeZero m]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Sid] [DecidableEq Sid] [Fintype G] [DecidableEq G]
    {P : ℕ} (hs : s = 0) (g : G) (testSid : Sid)
    (An : SaltedGroupKAAdversary Salt Sid m kLen G (BitString kLen) State s)
    (hAn : An.IsQueryBounded T) {eps : ℝ}
    (hCdh : ∀ (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
      (σ : BitString s),
      (Game.succProbability
        (bfromGame O (saltedGroupKAExtractCDHExperiment F g testSid q T) (An.online σ)) : ℝ) ≤
          eps) :
    (Game.advantage
      (saltedGroupKARealGame F g testSid q An)
      (saltedGroupKARandGame F g testSid q An) : ℝ) ≤ (((q + 2) * T : ℕ) : ℝ) * eps := by
  subst hs
  let v0 : SaltedGroupKADomain Salt Sid m G → BitString kLen := fun _ _ => false
  have hcdh0 := hCdh ⟨∅, Nat.zero_le P, v0⟩ Fin.elim0
  rw [← bfrom_empty_succProb_eq] at hcdh0
  exact airom_saltedGroupKARealRand_pure_le_of_cdh_le F g testSid An hAn hcdh0

private theorem airom_zero_advice_lr_le {F G Salt Sid State : Type} {m kLen q T s : ℕ}
    [CommRing F] [Fintype F] [AddCommGroup G] [Module F G] [NeZero m]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Sid] [DecidableEq Sid] [Fintype G] [DecidableEq G]
    {P : ℕ} (hs : s = 0) (g : G) (testSid : Sid)
    (An : SaltedGroupKAAdversary Salt Sid m kLen G (SessionKeyPair kLen) State s)
    (hAn : An.IsQueryBounded T) {eps : ℝ}
    (hCdh : ∀ (O : BitFixingOracle (SaltedGroupKADomain Salt Sid m G) (BitString kLen) P)
      (σ : BitString s),
      (Game.succProbability
        (bfromGame O (saltedGroupKALRExtractCDHExperiment F g testSid q T) (An.online σ)) : ℝ) ≤
          eps) :
    (Game.advantage
      (saltedGroupKALRGame F g testSid q false An)
      (saltedGroupKALRGame F g testSid q true An) : ℝ) ≤ 2 * (((q + 2) * T : ℕ) : ℝ) * eps := by
  subst hs
  let v0 : SaltedGroupKADomain Salt Sid m G → BitString kLen := fun _ _ => false
  have hcdh0 := hCdh ⟨∅, Nat.zero_le P, v0⟩ Fin.elim0
  rw [← bfrom_empty_succProb_eq] at hcdh0
  exact airom_saltedGroupKALR_pure_le_of_cdh_le F g testSid An hAn hcdh0

omit [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)] in
private theorem negligible_airom_saltedGroupKA_of_cdh_aux {S q T : ℕ → ℕ}
    {epsCdh : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0} (c : ℝ≥0)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hCdh : ∀ d, Negligible (epsCdh d))
    (hZero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 →
      (adv n : ℝ) ≤ (c : ℝ) * ((((q n + 2) * T n : ℕ) : ℝ) * (epsCdh d n : ℝ)))
    (hPos : ∀ d, ∀ᶠ n in Filter.atTop, 0 < S n →
      let T_exp : ℕ := (q n + 2) * T n + q n + 1
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp
      (adv n : ℝ) ≤ ((P : ℝ) / (Fintype.card (Salt n) : ℝ) +
        (c : ℝ) * ((((q n + 2) * T n : ℕ) : ℝ) * (epsCdh d n : ℝ))) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ)))) :
    Negligible adv := by
  let T_exp : ℕ → ℕ := fun n => (q n + 2) * T n + q n + 1
  have hT_exp : PolynomiallyBounded T_exp := by fun_prop
  let ε : ℕ → ℕ → ℝ≥0 := fun d n => (((q n + 2) * T n : ℕ) : ℝ≥0) * epsCdh d n
  have hε : ∀ d, Negligible (ε d) := fun d =>
    (hCdh d).polynomiallyBounded_mul (by fun_prop : PolynomiallyBounded fun n => (q n + 2) * T n)
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := ε) (c := c)
    hT_exp (fun _ => Nat.succ_pos _) hSaltS hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hZero d] with n hn hS0
    simpa [ε, NNReal.coe_mul, NNReal.coe_natCast] using hn hS0
  · filter_upwards [hPos d] with n hn hSpos
    simpa [ε, T_exp, NNReal.coe_mul, NNReal.coe_natCast] using hn hSpos

/-- Conditional asymptotic `AI-ROM` real-vs-random reduction lift (not a standalone computational
security theorem; tracking issue #25914): lifts `airom_saltedGroupKARealRand_le_of_cdh_le` along
the polynomial-factor budget family `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n` with
`T_exp n := (q n + 2) * T n + q n + 1`, via `Cslib.Crypto.AIROM.negligible_of_airom_poly`.

Sharp sufficient hypotheses: `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)` (NO redundant `2 ^ n <= |Salt n|` hypothesis!),
`Negligible (epsCdh d)` for each `d`, eventually `T n`-query bounded `A n`, and eventually
`hCdhBound` on `saltedGroupKAExtractCDHExperiment`. Standalone computational BD-CDH security
remains open. -/
public theorem negligible_airom_saltedGroupKARealRand_of_cdh_le {S q T : ℕ → ℕ}
    {epsCdh : ℕ → ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hCdh : ∀ d, Negligible (epsCdh d))
    (g : ∀ n, G n) (testSid : ∀ n, Sid n)
    (A : ∀ n, SaltedGroupKAAdversary (Salt n) (Sid n) (m n) (kLen n) (G n)
      (BitString (kLen n)) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + q n + 1)
      ∀ (O : BitFixingOracle (SaltedGroupKADomain (Salt n) (Sid n) (m n) (G n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        (Game.succProbability
          (bfromGame O (saltedGroupKAExtractCDHExperiment (F n) (g n) (testSid n) (q n) (T n))
            ((A n).online σ)) : ℝ) ≤ (epsCdh d n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedGroupKARealGame (F n) (g n) (testSid n) (q n) (A n))
      (saltedGroupKARandGame (F n) (g n) (testSid n) (q n) (A n))) := by
  refine negligible_airom_saltedGroupKA_of_cdh_aux (Salt := Salt) (S := S) (q := q) (T := T)
    (epsCdh := epsCdh) 1 hq hT hSaltS hCdh (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hCdhBound d] with n hAn hCdhn hS0
    simpa using airom_zero_advice_rr_le hS0 (g n) (testSid n) (A n) hAn hCdhn
  · filter_upwards [hA, hCdhBound d] with n hAn hCdhn _
    have hP1 : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + q n + 1) :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega)) (Nat.succ_pos _)
    simpa using airom_saltedGroupKARealRand_le_of_cdh_le (F n) (g n) (testSid n) (A n) hAn hP1
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hCdhn

/-- Conditional asymptotic `AI-ROM` left-vs-right reduction lift (not a standalone computational
security theorem; tracking issue #25914): lifts `airom_saltedGroupKALR_le_of_cdh_le` along
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + q n + 1)` via
`Cslib.Crypto.AIROM.negligible_of_airom_poly`.

Sharp sufficient hypotheses: `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)` (NO redundant `2 ^ n <= |Salt n|` hypothesis!),
`Negligible (epsCdh d)` for each `d`, eventually `T n`-query bounded `A n`, and eventually
`hCdhBound` on `saltedGroupKALRExtractCDHExperiment`. Standalone computational BD-CDH security
remains open. -/
public theorem negligible_airom_saltedGroupKALR_of_cdh_le {S q T : ℕ → ℕ}
    {epsCdh : ℕ → ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hCdh : ∀ d, Negligible (epsCdh d))
    (g : ∀ n, G n) (testSid : ∀ n, Sid n)
    (A : ∀ n, SaltedGroupKAAdversary (Salt n) (Sid n) (m n) (kLen n) (G n)
      (SessionKeyPair (kLen n)) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + q n + 1)
      ∀ (O : BitFixingOracle (SaltedGroupKADomain (Salt n) (Sid n) (m n) (G n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        (Game.succProbability
          (bfromGame O (saltedGroupKALRExtractCDHExperiment (F n) (g n) (testSid n) (q n) (T n))
            ((A n).online σ)) : ℝ) ≤ (epsCdh d n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedGroupKALRGame (F n) (g n) (testSid n) (q n) false (A n))
      (saltedGroupKALRGame (F n) (g n) (testSid n) (q n) true (A n))) := by
  refine negligible_airom_saltedGroupKA_of_cdh_aux (Salt := Salt) (S := S) (q := q) (T := T)
    (epsCdh := epsCdh) 2 hq hT hSaltS hCdh (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hCdhBound d] with n hAn hCdhn hS0
    simpa [mul_assoc] using airom_zero_advice_lr_le hS0 (g n) (testSid n) (A n) hAn hCdhn
  · filter_upwards [hA, hCdhBound d] with n hAn hCdhn _
    have hP1 : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + q n + 1) :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega)) (Nat.succ_pos _)
    simpa [mul_assoc] using airom_saltedGroupKALR_le_of_cdh_le (F n) (g n) (testSid n) (A n) hAn
      hP1 (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hCdhn

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

section NonVacuity

private theorem prob_bdSharedSecret_three_eq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Pr[(PMF.uniformOfFintype (ZMod 3 → F)).bind fun r =>
        PMF.pure (decide ((0 : F) = bdSharedSecret (1 : F) r))] = 1 / (Fintype.card F : ℝ) := by
  let e : (ZMod 3 → F) ≃ F × F × F :=
    { toFun := fun r => (r 0, r 1, r 2), invFun := fun ⟨a, b, c⟩ => ![a, b, c]
      left_inv := fun r => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hinner (a b : F) :
      (∑ c : F, if (0 : F) = a * b + b * c + c * a then (1 : ℝ) else 0) =
        (if b = -a then (if a = 0 then (Fintype.card F : ℝ) else 0) - 1 else 0) + 1 := by
    by_cases hab : a + b = 0
    · have heq (c : F) : a * b + b * c + c * a = -(a * a) := by linear_combination (a + c) * hab
      simp_rw [heq]
      simp only [eq_neg_of_add_eq_zero_right hab, ↓reduceIte, eq_comm (a := (0 : F)),
        neg_eq_zero, mul_self_eq_zero]
      by_cases ha : a = 0 <;> simp [ha]
    · have hb : b ≠ -a := fun h => hab (by rw [h, add_neg_cancel])
      simp only [hb, ↓reduceIte, zero_add]
      refine (Finset.sum_eq_single (-(a * b) * (a + b)⁻¹) (fun c _ hne => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_
      · exact ite_eq_right_iff.mpr fun h =>
          absurd (by linear_combination -(a + b)⁻¹ * h - c * inv_mul_cancel₀ hab) hne
      · exact ite_eq_left_iff.mpr fun h =>
          absurd (by linear_combination a * b * mul_inv_cancel₀ hab) h
  have hbd (r : ZMod 3 → F) : bdSharedSecret (1 : F) r = r 0 * r 1 + r 1 * r 2 + r 2 * r 0 := by
    simp only [bdSharedSecret, smul_eq_mul, mul_one]
    exact Fin.sum_univ_three (fun j : ZMod 3 => r j * r (j + 1))
  rw [Probability.PMF.uniformOfFintype_bind_apply_toReal,
    show (Fintype.card (ZMod 3 → F) : ℝ) = (Fintype.card F : ℝ) ^ 3 by simp [ZMod.card]]
  simp_rw [hbd, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, apply_ite ENNReal.toReal,
    ENNReal.toReal_one, ENNReal.toReal_zero]
  rw [Fintype.sum_equiv e
    (fun r => if (0 : F) = r 0 * r 1 + r 1 * r 2 + r 2 * r 0 then (1 : ℝ) else 0)
    (fun ⟨a, b, c⟩ => if (0 : F) = a * b + b * c + c * a then (1 : ℝ) else 0) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, hinner, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := F))]
  ring

private def probeZeroOnline {Salt Sid F Key : Type} [Zero F] {kLen : ℕ} :
    SaltedGroupKAOnline Salt Sid 3 kLen F Key Unit :=
  fun c => match c.testSession with
    | none => pure (.test ())
    | some ts =>
      ProbOracleComp.query ⟨c.salt, ts.transcript, (0 : F)⟩ >>= fun _ => pure (.guess false)

private theorem isQueryBounded_probeZeroOnline {Salt Sid F Key : Type} [Zero F] {kLen : ℕ}
    (c : SaltedGroupKAChallenge Salt Sid 3 kLen F Key Unit) :
    (probeZeroOnline (F := F) c).IsQueryBounded 1 := by
  unfold probeZeroOnline
  cases c.testSession with
  | none => exact .pure _ 1
  | some ts => exact (IsQueryBounded.query _).bind fun _ => .pure _ 0

private noncomputable def probeZeroExtract {F Salt Sid Key : Type} {kLen : ℕ}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [DecidableEq Sid] [Fintype Key] [Nonempty Key]
    (testSid : Sid) (q : ℕ) :
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid 3 F => BitString kLen) Bool :=
  saltedBDCDHExperiment F (1 : F) testSid fun inst =>
    haveI : Nonempty (Fin ((q + 2) * 1)) := ⟨⟨0, by omega⟩⟩
    do
      let u ← ProbOracleComp.sample ($ᵗ Key)
      let (_, cands) ← (ProbOracleComp.simulateState
        (OracleComp.traceHandler
          (ProbOracleComp.query
            (spec := fun _ : SaltedGroupKADomain Salt Sid 3 F => BitString kLen))
          (bdTraceEmit inst.salt inst.transcript))
        (saltedGroupKAPreLoop F (1 : F) inst.salt inst.transcript.sid inst.transcript (pure u)
          (probeZeroOnline (F := F) (Key := Key)) q none none)).run []
      let i ← ProbOracleComp.sample ($ᵗ Fin ((q + 2) * 1))
      return cands.getD i.val 0

private theorem succProb_probeZero_extract_eq {F Salt Sid : Type} {kLen P q : ℕ}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Sid] [DecidableEq Sid] (testSid : Sid)
    (O : BitFixingOracle (SaltedGroupKADomain Salt Sid 3 F) (BitString kLen) P) :
    (Game.succProbability (bfromGame O
      (saltedGroupKAExtractCDHExperiment F (1 : F) testSid q 1)
      (probeZeroOnline (F := F) (Key := BitString kLen))) : ℝ) = 1 / (Fintype.card F : ℝ) ∧
    (Game.succProbability (bfromGame O
      (saltedGroupKALRExtractCDHExperiment F (1 : F) testSid q 1)
      (probeZeroOnline (F := F) (Key := SessionKeyPair kLen))) : ℝ) =
        1 / (Fintype.card F : ℝ) := by
  have hget (i : Fin ((q + 2) * 1)) : ([0] : List F).getD i.val 0 = 0 := by cases i.val <;> rfl
  have hmain {Key : Type} [Fintype Key] [Nonempty Key] :
      (Game.succProbability (evalAgainstOracle O.toPMF
        (probeZeroExtract (F := F) (Key := Key) (kLen := kLen) testSid q)) : ℝ) =
        1 / (Fintype.card F : ℝ) := by
    rw [Game.coe_succProbability]
    convert prob_bdSharedSecret_three_eq_zero (F := F) using 3
    unfold evalAgainstOracle probeZeroExtract saltedBDCDHExperiment
    refine (congrArg (O.toPMF.bind ·) (funext fun H => ?_)).trans (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg ((PMF.uniformOfFintype Salt).bind ·) (funext fun a => ?_)).trans
      (PMF.bind_const _ _)
    refine congrArg ((PMF.uniformOfFintype (ZMod 3 → F)).bind ·) (funext fun rStar => ?_)
    have htr (u : Key) : ((ProbOracleComp.simulateState
        (OracleComp.traceHandler
          (ProbOracleComp.query
            (spec := fun _ : SaltedGroupKADomain Salt Sid 3 F => BitString kLen))
          (bdTraceEmit a ⟨testSid, bdTranscript (1 : F) rStar⟩))
        (saltedGroupKAPreLoop F (1 : F) a testSid ⟨testSid, bdTranscript (1 : F) rStar⟩ (pure u)
          (probeZeroOnline (F := F) (Key := Key)) q none none)).run []).run
          (fun d => pure (H d)) = pure (false, [0]) := by
      rw [saltedGroupKAPreLoop]
      dsimp only [probeZeroOnline]
      simp only [pure_bind]
      rw [saltedGroupKAPostLoop]
      dsimp only [probeZeroOnline]
      simp only [simulateState_bind, simulateState_query, simulateState_pure, StateT.run_bind,
        StateT.run_pure]
      simp only [StateT.run, OracleComp.traceHandler_apply, bdTraceEmit, map_eq_pure_bind,
        bind_assoc, pure_bind, simulateState_pure, and_self, ↓reduceIte, List.append_nil,
        run_bind, run_query]
      exact run_pure (false, [0]) _
    simp only [htr, run_pure, ProbComp.eval_pure, PMF.pure_bind, hget, PMF.bind_const]
  refine ⟨?_, ?_⟩
  · simpa [bfromGame, saltedGroupKAExtractCDHExperiment, probeZeroExtract] using
      hmain (Key := BitString kLen)
  · simpa [bfromGame, saltedGroupKALRExtractCDHExperiment, probeZeroExtract] using
      hmain (Key := SessionKeyPair kLen)

/-- Closed `T = 1` concrete `BF-ROM` witness on 3-party Burmester-Desmedt over `ZMod 257`
(`P = 4`, `q = 1`, `T = 1`, `Salt = BitString 8`, proving `< 1 / 16` in both games). -/
private example :
    let O : BitFixingOracle (SaltedGroupKADomain (BitString 8) Bool 3 (ZMod 257)) (BitString 2) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    (Game.advantage
      (bfromGame O (saltedGroupKARealExperiment (ZMod 257) (1 : ZMod 257) false 1)
        (probeZeroOnline (F := ZMod 257)))
      (bfromGame O (saltedGroupKARandExperiment (ZMod 257) (1 : ZMod 257) false 1)
        (probeZeroOnline (F := ZMod 257))) : ℝ) < 1 / 16 ∧
    (Game.advantage
      (bfromGame O (saltedGroupKALRExperiment (ZMod 257) (1 : ZMod 257) false 1 false)
        (probeZeroOnline (F := ZMod 257)))
      (bfromGame O (saltedGroupKALRExperiment (ZMod 257) (1 : ZMod 257) false 1 true)
        (probeZeroOnline (F := ZMod 257))) : ℝ) < 1 / 16 := by
  intro O
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  obtain ⟨hRR, hLR⟩ := succProb_probeZero_extract_eq (F := ZMod 257) (kLen := 2) (q := 1) false O
  have h1 := bfrom_saltedGroupKARealRand_le_of_cdh_le (ZMod 257) (1 : ZMod 257) false O
    (isQueryBounded_probeZeroOnline (F := ZMod 257)) hRR.le
  have h2 := bfrom_saltedGroupKALR_le_of_cdh_le (ZMod 257) (1 : ZMod 257) false O
    (isQueryBounded_probeZeroOnline (F := ZMod 257)) hLR.le
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  rw [hSalt, hZ] at h1 h2
  have hb1 : (4 : ℝ) / ((2 ^ 8 : ℕ) : ℝ) + (((1 + 2) * 1 : ℕ) : ℝ) * (1 / (257 : ℕ)) < 1 / 16 := by
    norm_num
  have hb2 :
      (4 : ℝ) / ((2 ^ 8 : ℕ) : ℝ) + 2 * (((1 + 2) * 1 : ℕ) : ℝ) * (1 / (257 : ℕ)) < 1 / 16 := by
    norm_num
  exact ⟨lt_of_le_of_lt h1 hb1, lt_of_le_of_lt h2 hb2⟩

/-- Closed `T = 1` concrete `AI-ROM` and `S = 0` pure-ROM witness on 3-party Burmester-Desmedt over
`ZMod 257` (`S = 4`, `q = 1`, `T = 1`, `P = 256`, `slack = 4`, `Salt = BitString 16`). -/
private example :
    let A1 : SaltedGroupKAAdversary (BitString 16) Bool 3 2 (ZMod 257) (BitString 2) Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeZeroOnline (F := ZMod 257) }
    let A2 : SaltedGroupKAAdversary (BitString 16) Bool 3 2 (ZMod 257) (SessionKeyPair 2) Unit 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeZeroOnline (F := ZMod 257) }
    let A0 : SaltedGroupKAAdversary (BitString 8) Bool 3 2 (ZMod 257) (BitString 2) Unit 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ => probeZeroOnline (F := ZMod 257) }
    (Game.advantage
      (saltedGroupKARealGame (ZMod 257) (1 : ZMod 257) false 1 A1)
      (saltedGroupKARandGame (ZMod 257) (1 : ZMod 257) false 1 A1) : ℝ) < 1 / 2 ∧
    (Game.advantage
      (saltedGroupKALRGame (ZMod 257) (1 : ZMod 257) false 1 false A2)
      (saltedGroupKALRGame (ZMod 257) (1 : ZMod 257) false 1 true A2) : ℝ) < 1 / 2 ∧
    (Game.advantage
      (saltedGroupKARealGame (ZMod 257) (1 : ZMod 257) false 1 A0)
      (saltedGroupKARandGame (ZMod 257) (1 : ZMod 257) false 1 A0) : ℝ) ≤ 3 / 257 := by
  intro A1 A2 A0
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have hSalt16 : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  have h1 := airom_saltedGroupKARealRand_le_of_cdh_le (ZMod 257) (P := 256) (epsCdh := 1 / 257)
    (1 : ZMod 257) false A1
    (AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeZeroOnline)
    (by norm_num) (slack := 4) (by norm_num) fun O _ => by
      rw [(succProb_probeZero_extract_eq (F := ZMod 257) (kLen := 2) (q := 1) false O).1, hZ]
      norm_num
  have h2 := airom_saltedGroupKALR_le_of_cdh_le (ZMod 257) (P := 256) (epsCdh := 1 / 257)
    (1 : ZMod 257) false A2
    (AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeZeroOnline)
    (by norm_num) (slack := 4) (by norm_num) fun O _ => by
      rw [(succProb_probeZero_extract_eq (F := ZMod 257) (kLen := 2) (q := 1) false O).2, hZ]
      norm_num
  have h0 := airom_saltedGroupKARealRand_pure_le_of_cdh_le (ZMod 257) (q := 1) (epsCdh := 1 / 257)
    (1 : ZMod 257) false A0
    (AIROMAdversary.isQueryBounded_of_forall fun _ => isQueryBounded_probeZeroOnline) (by
      dsimp only [A0]
      rw [(succProb_probeZero_extract_eq (F := ZMod 257) (kLen := 2) (q := 1) false
        (⟨∅, le_rfl, fun _ _ => false⟩ :
          BitFixingOracle (SaltedGroupKADomain (BitString 8) Bool 3 (ZMod 257))
            (BitString 2) 0)).1, hZ]
      norm_num)
  rw [hSalt16, h2pow] at h1 h2
  have hb1 : (256 : ℝ) / ((2 ^ 16 : ℕ) : ℝ) + (((1 + 2) * 1 : ℕ) : ℝ) * (1 / 257) +
      2 * Real.log 2 * ((4 : ℝ) + 4) * (((1 + 2) * 1 + 1 + 1 : ℕ) : ℝ) / (256 : ℝ) +
      (1 / 16 : ℝ) < 1 / 2 := by
    push_cast
    linarith
  have hb2 : (256 : ℝ) / ((2 ^ 16 : ℕ) : ℝ) + 2 * (((1 + 2) * 1 : ℕ) : ℝ) * (1 / 257) +
      2 * Real.log 2 * ((4 : ℝ) + 4) * (((1 + 2) * 1 + 1 + 1 : ℕ) : ℝ) / (256 : ℝ) +
      (1 / 16 : ℝ) < 1 / 2 := by
    push_cast
    linarith
  have hb0 : (((1 + 2) * 1 : ℕ) : ℝ) * (1 / 257) ≤ 3 / 257 := by norm_num
  exact ⟨lt_of_le_of_lt h1 hb1, lt_of_le_of_lt h2 hb2, le_trans h0 hb0⟩

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for both
`negligible_airom_saltedGroupKARealRand_of_cdh_le` and `negligible_airom_saltedGroupKALR_of_cdh_le`
on 3-party prime-order `ZMod (p n)` with `2 ^ n <= p n`, `Salt n = BitString n`, `S n = n`,
`q n = n`, `T n = 1`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
    letI : ∀ n, NeZero (p n) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2.ne_zero⟩
    let A1 (n : ℕ) : SaltedGroupKAAdversary (BitString n) Bool 3 2 (ZMod (p n))
        (BitString 2) Unit n :=
      { preprocess := fun _ _ => false, online := fun _ => probeZeroOnline (F := ZMod (p n)) }
    let A2 (n : ℕ) : SaltedGroupKAAdversary (BitString n) Bool 3 2 (ZMod (p n))
        (SessionKeyPair 2) Unit n :=
      { preprocess := fun _ _ => false, online := fun _ => probeZeroOnline (F := ZMod (p n)) }
    Negligible (fun n => Game.advantage
      (saltedGroupKARealGame (ZMod (p n)) (1 : ZMod (p n)) false n (A1 n))
      (saltedGroupKARandGame (ZMod (p n)) (1 : ZMod (p n)) false n (A1 n))) ∧
    Negligible (fun n => Game.advantage
      (saltedGroupKALRGame (ZMod (p n)) (1 : ZMod (p n)) false n false (A2 n))
      (saltedGroupKALRGame (ZMod (p n)) (1 : ZMod (p n)) false n true (A2 n))) := by
  intro p A1 A2
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hCdh : Negligible (fun n : ℕ => ((2 : ℝ≥0) ^ n)⁻¹) := by negligible
  refine ⟨?_, ?_⟩
  · refine negligible_airom_saltedGroupKARealRand_of_cdh_le
      (epsCdh := fun _ n => ((2 : ℝ≥0) ^ n)⁻¹) PolynomiallyBounded.id (PolynomiallyBounded.const 1)
      hSaltS (fun _ => hCdh) (fun _ => 1) (fun _ => false) A1
      (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ =>
        isQueryBounded_probeZeroOnline)
      fun _ => .of_forall fun n O _ => by
        rw [(succProb_probeZero_extract_eq (F := ZMod (p n)) (kLen := 2) (q := n) false O).1,
          ZMod.card (p n), NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast hpGe n)
  · refine negligible_airom_saltedGroupKALR_of_cdh_le
      (epsCdh := fun _ n => ((2 : ℝ≥0) ^ n)⁻¹) PolynomiallyBounded.id (PolynomiallyBounded.const 1)
      hSaltS (fun _ => hCdh) (fun _ => 1) (fun _ => false) A2
      (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ =>
        isQueryBounded_probeZeroOnline)
      fun _ => .of_forall fun n O _ => by
        rw [(succProb_probeZero_extract_eq (F := ZMod (p n)) (kLen := 2) (q := n) false O).2,
          ZMod.card (p n), NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast hpGe n)

end NonVacuity

end Cslib.Crypto.AIROM.SaltedGroupKA
