/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.AIROM
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Preprocessing Break and Salted Separation for Threshold OPRF

Without a per-key public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` can encode the full evaluation lookup table
`sk |-> H_out((), (x0, sk * H_in((), x0))) : F* -> Out` into `S` advice bits whenever
`|F* -> Out| <= 2 ^ S`. Online, given the Feldman commitment vector `C` (with `C 0 = sk * g`), the
unbounded online stage challenges `x0`, recovers `sk` from `C 0`, and compares the challenge output
`yStar` against the precomputed table entry `tbl sk` using zero random-oracle queries (`T = 0`) and
zero partial-evaluation queries. This distinguishes the real threshold OPRF from ideal with exact
advantage `1 - 1 / |Out|`.

In contrast, for the concrete 2-out-of-3 (`t = 2, n = 3, I = {0}`) threshold OPRF over `ZMod 5`
with `X = Bool`, `Out = BitString 2`, `S = 8`, and `q = 1`:
- Unsalted (`Salt = Unit`) is broken with exact advantage `3 / 4` (`>= 1 / 2`) at `T = 0`.
- Salted (`Salt = BitString 20`) achieves advantage `< 1 / 4` unconditionally against every
  `(8, 0)`-`AI-ROM` adversary, and `< 1 / 4` against every `(8, 1)`-`AI-ROM` adversary whose
  `2048`-bit-fixing hitting probability is at most `1 / 16`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.unsaltedThreshOPRFTableAdversary`: zero-RO-query
  preprocessing distinguisher against unsalted (`Salt = Unit`) threshold OPRF.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.isQueryBounded_unsaltedThreshOPRFTableAdversary`:
  `unsaltedThreshOPRFTableAdversary` makes zero online random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.advantage_unsaltedThreshOPRFTableAdversary_eq`: exact
  unsalted distinguishing advantage `1 - 1 / |Out|` for any `q : Nat`.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.salted_vs_unsalted_threshold_oprf_separation`: concrete
  2-out-of-3 `ZMod 5` separation witness (`= 3 / 4` unsalted vs `< 1 / 4` salted at both `T = 0`
  unconditionally and `T = 1` with `P = 2048`).
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal

private noncomputable def recoverDlogUnit (F : Type) {G : Type} [Field F] [SMul F G] (g pk : G) :
    Fˣ :=
  @Function.invFun Fˣ G ⟨1⟩ (fun u : Fˣ => (u : F) • g) pk

private theorem recoverDlogUnit_smul {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    {g : G} (hg : Function.Injective fun k : F => k • g) (sk : Fˣ) :
    recoverDlogUnit F g ((sk : F) • g) = sk := by
  have hinj : Function.Injective fun u : Fˣ => (u : F) • g := fun u₁ u₂ h =>
    Units.ext (hg h)
  exact @Function.leftInverse_invFun Fˣ G ⟨1⟩ (fun u : Fˣ => (u : F) • g) hinj sk

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) threshold OPRF: encodes
the per-key evaluation table `sk |-> threshOPRFEval H () sk x0 : F* -> Out` into `S` advice bits
whenever `|F* -> Out| <= 2 ^ S`, then online challenges `x0`, recovers `sk` from `c.commit 0`, and
tests `yStar = tbl sk` with zero random-oracle queries and zero partial-evaluation queries. -/
public noncomputable def unsaltedThreshOPRFTableAdversary {F Party G X Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [AddCommGroup G] [Module F G]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (x₀ : X) {S : ℕ}
    (hS : Fintype.card (Fˣ → Out) ≤ 2 ^ S) :
    SaltedThreshOPRFAdversary F Party G Unit X Out Unit params I S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (Fˣ → Out) hS fun sk : Fˣ => threshOPRFEval H () (sk : F) x₀
  online σ c :=
    open scoped Classical in
    match c.reply with
    | none => pure (.challenge x₀ ())
    | some (_, .inr yStar) =>
      let tbl : Fˣ → Out := Function.invFun (BitString.fintypeEncodingOfCardLe (Fˣ → Out) hS) σ
      let sk' : Fˣ := recoverDlogUnit F g (c.commit 0)
      pure (.guess (decide (yStar = tbl sk')))
    | some (_, .inl _) => pure (.guess false)

/-- `unsaltedThreshOPRFTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedThreshOPRFTableAdversary {F Party G X Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [AddCommGroup G] [Module F G]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (x₀ : X) {S : ℕ}
    (hS : Fintype.card (Fˣ → Out) ≤ 2 ^ S) :
    (unsaltedThreshOPRFTableAdversary params I g x₀ hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    unfold unsaltedThreshOPRFTableAdversary
    dsimp only
    cases c.reply with
    | none => exact .pure _ 0
    | some p =>
      rcases p with ⟨_, _ | _⟩ <;> exact .pure _ 0

private theorem eval_uniform_eq_target {Out : Type} [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (target : Out) :
    ((PMF.uniformOfFintype Out).bind fun y => PMF.pure (decide (y = target))) true =
      (Fintype.card Out : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single target]
  · simp [PMF.uniformOfFintype_apply]
  · intro y _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Unsalted Threshold OPRF Preprocessing Break.** Without salt (`Salt = Unit`), whenever
`k |-> k * g` is injective and `|F* -> Out| <= 2 ^ S`, `unsaltedThreshOPRFTableAdversary` achieves
exact distinguishing advantage `1 - 1 / |Out|` for every `q : Nat` using zero online random-oracle
queries and zero partial-evaluation queries. -/
public theorem advantage_unsaltedThreshOPRFTableAdversary_eq {F Party G X Out : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (params : Shamir.Params F Party) (I : Finset Party) {g : G}
    (hg : Function.Injective fun k : F => k • g) (q : ℕ) (x₀ : X) {S : ℕ}
    (hS : Fintype.card (Fˣ → Out) ≤ 2 ^ S) :
    (Game.advantage
      (saltedThreshOPRFRealGame (Salt := Unit) params I g q
        (unsaltedThreshOPRFTableAdversary params I g x₀ hS))
      (saltedThreshOPRFIdealGame (Salt := Unit) params I g q
        (unsaltedThreshOPRFTableAdversary params I g x₀ hS)) : ℝ) =
      1 - 1 / (Fintype.card Out : ℝ) := by
  let A := unsaltedThreshOPRFTableAdversary params I g x₀ hS
  have hreal : saltedThreshOPRFRealGame (Salt := Unit) params I g q A = PMF.pure true := by
    unfold saltedThreshOPRFRealGame airomGame saltedThreshOPRFRealExperiment
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv := Function.leftInverse_invFun
      (BitString.fintypeEncodingOfCardLe (Fˣ → Out) hS).injective
    cases q <;>
      simp [A, unsaltedThreshOPRFTableAdversary, saltedThreshOPRFTrackLoop,
        saltedThreshOPRFPostLoop, run_map, run_bind, run_query, ProbComp.eval_pure,
        Shamir.Feldman.commit_zero, recoverDlogUnit_smul hg sk, hinv _, threshOPRFEval, hashIn,
        hashOut]
  have hideal : (saltedThreshOPRFIdealGame (Salt := Unit) params I g q A) true =
      (Fintype.card Out : ℝ≥0∞)⁻¹ := by
    unfold saltedThreshOPRFIdealGame airomGame saltedThreshOPRFIdealExperiment
    have hinner (H : SaltedThreshOPRFDomain Unit X G → OPRFOReply G Out) (sk : Fˣ)
        (r : Shamir.Randomness params) :
        (ProbComp.eval ((Prod.fst <$> saltedThreshOPRFTrackLoop params I g false (sk : F) r ()
          (A.online (A.preprocess H)) q [] none).run fun d => pure (H d))) true =
        (Fintype.card Out : ℝ≥0∞)⁻¹ := by
      have hinv := Function.leftInverse_invFun
        (BitString.fintypeEncodingOfCardLe (Fˣ → Out) hS).injective
      have heq : ProbComp.eval ((Prod.fst <$> saltedThreshOPRFTrackLoop params I g false (sk : F)
          r () (A.online (A.preprocess H)) q [] none).run fun d => pure (H d)) =
          (PMF.uniformOfFintype Out).bind fun y =>
            PMF.pure (decide (y = threshOPRFEval H () (sk : F) x₀)) := by
        cases q <;>
          simp [A, unsaltedThreshOPRFTableAdversary, saltedThreshOPRFTrackLoop,
            saltedThreshOPRFPostLoop, run_map, run_sample, ProbComp.eval_map, ProbComp.eval_uniform,
            Shamir.Feldman.commit_zero, recoverDlogUnit_smul hg sk, hinv _, PMF.map,
            Function.comp_def]
      rw [heq]
      exact eval_uniform_eq_target (threshOPRFEval H () (sk : F) x₀)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Probability.PMF.bind_apply_of_forall _ fun H =>
      Probability.PMF.bind_apply_of_forall _ fun sk =>
        Probability.PMF.bind_apply_of_forall _ fun r =>
          Probability.PMF.bind_apply_of_forall _ fun () => hinner H sk r
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal,
    PMF.pure_apply_self, ENNReal.toReal_one, hideal, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← one_div]
  have hle : 1 / (Fintype.card Out : ℝ) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card Out : ℝ) := by exact_mod_cast Fintype.card_pos (α := Out)
    exact div_le_one_of_le₀ h1 (by positivity)
  exact abs_of_nonneg (by linarith)

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Threshold OPRF Separation Witness.** For the concrete 2-out-of-3
(`t = 2`, `n = 3`, corrupt coalition `I = {0}` of size `1 < 2`) threshold OPRF over `ZMod 5` with
`X = Bool`, `Out = BitString 2`, `S = 8`, and `q = 1`:
1. Unsalted (`Salt = Unit`) is broken with exact advantage `3 / 4` (`>= 1 / 2`) at `T = 0` by
   `unsaltedThreshOPRFTableAdversary`.
2. Salted (`Salt = BitString 20`) achieves advantage `< 1 / 4` unconditionally against every
   `(8, 0)`-`AI-ROM` adversary.
3. Salted (`Salt = BitString 20`) achieves advantage `< 1 / 4` against every `(8, 1)`-`AI-ROM`
   adversary whose `2048`-bit-fixing hitting probability is at most `1 / 16`. -/
public theorem salted_vs_unsalted_threshold_oprf_separation :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    (∃ (hS : Fintype.card ((ZMod 5)ˣ → BitString 2) ≤ 2 ^ 8),
      (unsaltedThreshOPRFTableAdversary (X := Bool) params I (1 : ZMod 5) false hS).IsQueryBounded 0
        ∧
      (Game.advantage
        (saltedThreshOPRFRealGame (Salt := Unit) params I (1 : ZMod 5) 1
          (unsaltedThreshOPRFTableAdversary (X := Bool) params I (1 : ZMod 5) false hS))
        (saltedThreshOPRFIdealGame (Salt := Unit) params I (1 : ZMod 5) 1
          (unsaltedThreshOPRFTableAdversary (X := Bool) params I (1 : ZMod 5) false hS)) : ℝ) =
        3 / 4) ∧
    (∀ {State : Type}
      (A : SaltedThreshOPRFAdversary (ZMod 5) (Fin 3) (ZMod 5) (BitString 20) Bool (BitString 2)
        State params I 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedThreshOPRFRealGame params I (1 : ZMod 5) 1 A)
        (saltedThreshOPRFIdealGame params I (1 : ZMod 5) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedThreshOPRFAdversary (ZMod 5) (Fin 3) (ZMod 5) (BitString 20) Bool (BitString 2)
        State params I 8),
      A.IsQueryBounded 1 →
      (∀ (O : BitFixingOracle (SaltedThreshOPRFDomain (BitString 20) Bool (ZMod 5))
          (OPRFOReply (ZMod 5) (BitString 2)) 2048) (σ : BitString 8),
        (Game.succProbability (bfromGame O
          (saltedThreshOPRFHitExperiment params I (1 : ZMod 5) 1) (A.online σ)) : ℝ) ≤ 1 / 16) →
      (Game.advantage (saltedThreshOPRFRealGame params I (1 : ZMod 5) 1 A)
        (saltedThreshOPRFIdealGame params I (1 : ZMod 5) 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro params I
  have hlog : Real.log 2 ≤ 1 := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos h
      _ = 1 := Real.log_exp 1
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hOut : Fintype.card (BitString 2) = 4 := by simp [BitString]
    have hUnits : Fintype.card (ZMod 5)ˣ = 4 := by
      rw [Fintype.card_units, ZMod.card 5]
    have hS : Fintype.card ((ZMod 5)ˣ → BitString 2) ≤ 2 ^ 8 := by
      rw [Fintype.card_fun, hOut, hUnits]
      norm_num
    have hinj : Function.Injective fun k : ZMod 5 => k • (1 : ZMod 5) := fun x y h => by
      simpa using h
    refine ⟨hS, isQueryBounded_unsaltedThreshOPRFTableAdversary params I (1 : ZMod 5) false hS, ?_⟩
    rw [advantage_unsaltedThreshOPRFTableAdversary_eq params I hinj 1 false hS, hOut]
    norm_num
  · intro State A hA
    have h := airom_saltedThreshOPRF_zero_queries_le (S := 8) (q := 1) (P := 1024) (slack := 4)
      params I (1 : ZMod 5) A hA (by norm_num) (by norm_num)
    refine h.trans_lt ?_
    rw [hSalt, h2pow]
    linarith
  · intro State A hA hHit
    have h := airom_saltedThreshOPRF_le_of_hit_le (S := 8) (q := 1) (T := 1) (P := 2048)
      (slack := 4) (eps_hit := 1 / 16) params I (1 : ZMod 5) A hA (by norm_num) (by norm_num) hHit
    refine h.trans_lt ?_
    rw [hSalt, h2pow]
    linarith

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
