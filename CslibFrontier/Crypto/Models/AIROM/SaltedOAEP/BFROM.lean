/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.HitBound
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith

/-!
# Concrete `BF-ROM` and Pure-ROM IND-CPA Bounds for Salted Two-Round OAEP

This module proves concrete `(P, T)`-`BF-ROM` and junk-free pure-ROM (`P = 0`) IND$-CPA
(real-vs-uniform ciphertext) and left-vs-right IND-CPA security bounds for salted two-round
Bellare-Rogaway OAEP over any keyed trapdoor bijection family
`f : PK -> (BitString k0 x BitString (mLen + k1)) Equiv (BitString k0 x BitString (mLen + k1))`.

Every theorem exports the explicit trapdoor-free OWF inverter reduction `saltedOAEPInverter`
applied inside `saltedOAEPOwfInvertExperiment`.

## Proof outline

1. On every `(a, pk, r)` with `(a, Sum.inl (pk, r)) ∉ O.fixed` (all but at most
   `P / (|Salt| * 2 ^ k0)` mass), reprogramming `G(a, pk, r)` via
   `BitFixingOracle.toPMF_bind_update_uniform` and applying `identicalUntilBad_latchHandler` +
   `uniformOfFintype_bind_add_left` reduces `RealSel` to the message-independent intermediate game
   `Mid` (with uniform `s : BitString (mLen + k1)` and `t := r + H(a, pk, s)`) up to `HitG`.
2. Because `r |-> r + H(a, pk, s)` and `f pk` are bijections, averaging `Mid` over `(r, s)` equals
   the uniform-ciphertext game `saltedOAEPUniformExperiment` identically (zero loss).
3. `saltedOAEPHitG_total_le` (`SaltedOAEP.HitBound`) bounds `HitG` by
   `P / (|Salt| * 2 ^ (mLen + k1)) + (2 * T) / 2 ^ k0 + Pr[OWFInvert]`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedOAEPRealSel_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedOAEPRealUniform_le`: `(P, T)`-`BF-ROM` IND$-CPA bounds.
* `Cslib.Crypto.AIROM.bfrom_saltedOAEPLR_le`: `(P, T)`-`BF-ROM` left-vs-right IND-CPA bound.
* `Cslib.Crypto.AIROM.rom_saltedOAEPRealUniform_le`,
  `Cslib.Crypto.AIROM.rom_saltedOAEPLR_le`: junk-free pure-ROM (`P = 0`) corollaries.
* `Cslib.Crypto.AIROM.succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries`,
  `Cslib.Crypto.AIROM.succProbability_saltedOAEPOwfInvert_oneEach_eq`: zero-query and
  `T = 1` per-stage OWF inversion evaluations for non-vacuity witnesses.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Stage-1 Reprogramming and Uniform-Mid Equivalence -/

section Helpers

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ}

private noncomputable def saltedOAEPFixedGBody
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) (gPad : BitString (mLen + k1))
    (hFn : BitString (mLen + k1) → BitString k0) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool := do
  match ← B ⟨a, pk, none⟩ with
  | .inr b => pure b
  | .inl (req, st) =>
    let s := saltedOAEPPad (k1 := k1) (sel req) + gPad
    saltedOAEPStage2 B a pk st (f pk (r + hFn s, s))

private theorem run_simulateState_log {Q M α : Type}
    (p : ProbOracleComp (fun _ : Q => M) α) (Φ : Q → M) :
    ((simulateState saltedOAEPLogHandler p).run []).run (fun x => pure (Φ x)) =
      p.runLog fun x => pure (Φ x) := by
  rw [run_simulateState, runLog]
  rfl

private theorem run_realBody_update_eq_fixedG [DecidableEq Salt] [DecidableEq PK]
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0)
    (Φ₀ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (gVal : SaltedOAEPOut k0 mLen k1) :
    (saltedOAEPRealBody f sel B a pk r).run
        (fun x => pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)) =
      (saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
        (fun x => pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)) := by
  simp only [saltedOAEPRealBody, saltedOAEPFixedGBody, run_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr b => rfl
  | inl p =>
    have hne : (a, Sum.inr (pk, saltedOAEPPad (k1 := k1) (sel p.1) + gVal.gOut)) ≠
        (a, Sum.inl (pk, r)) := fun h => by cases h
    simp only [run_bind, run_query, pure_bind, Function.update_self, Function.update_of_ne hne,
      saltedOAEPH]

private theorem bind_eval_runLog_fixedG_eq_blind
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0)
    (Φ₀ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) :
    (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun gPad =>
        ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gPad (saltedOAEPH Φ₀ a pk)).runLog
          fun x => pure (Φ₀ x))) =
      (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun s =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ₀ a pk s, s))).runLog
          fun x => pure (Φ₀ x))) := by
  simp only [saltedOAEPFixedGBody, saltedOAEPBlindBody, runLog, runState_bind, StateT.run_bind,
    ProbComp.eval_bind]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (BitString (mLen + k1)))]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  cases z.1 with
  | inr b => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.bind_const]
  | inl p =>
    exact Probability.PMF.uniformOfFintype_bind_add_left (saltedOAEPPad (k1 := k1) (sel p.1))
      fun s => ProbComp.eval (((saltedOAEPStage2 B a pk p.2
        (f pk (r + saltedOAEPH Φ₀ a pk s, s))).runState _).run z.2)

private theorem adv_fixedG_update_le [DecidableEq Salt] [DecidableEq PK]
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0)
    (Φ₀ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (gVal : SaltedOAEPOut k0 mLen k1) :
    (Game.advantage
      (ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
        fun x => pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)))
      (ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
        fun x => pure (Φ₀ x))) : ℝ≥0∞) ≤
      ((ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).runLog
        fun x => pure (Φ₀ x))).map fun z => saltedOAEPHitGPred a pk r z.2) true := by
  let prog := saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)
  let bad : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1 → Bool :=
    fun x _ => decide (x = (a, Sum.inl (pk, r)))
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun x => PMF.pure (Φ₀ x))
    (fun x => PMF.pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)) bad fun x _ hx => by
      have hne : x ≠ (a, Sum.inl (pk, r)) := fun h => by simp [bad, h] at hx
      simp [hne]).closeTo_run prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun x => PMF.pure (Φ₀ x)) = fun x => ProbComp.eval (pure (Φ₀ x)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun x => pure (Φ₀ x)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

private theorem adv_unfixed_G_realSel_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) (hfree : (a, Sum.inl (pk, r)) ∉ O.fixed) :
    (Game.advantage
      (O.toPMF.bind fun Φ =>
        ProbComp.eval ((saltedOAEPRealBody f sel B a pk r).run fun x => pure (Φ x)))
      (O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).run
          fun x => pure (Φ x))) : ℝ≥0∞) ≤
      (O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
          fun x => pure (Φ x))).map fun z => saltedOAEPHitGPred a pk r z.2) true := by
  rw [show (O.toPMF.bind fun Φ =>
      ProbComp.eval ((saltedOAEPRealBody f sel B a pk r).run fun x => pure (Φ x))) =
      O.toPMF.bind fun Φ₀ => (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun gVal =>
        ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
          fun x => pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)) by
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, run_realBody_update_eq_fixedG]]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun Φ₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  have hlog := bind_eval_runLog_fixedG_eq_blind f sel B a pk r Φ₀
  have hmid : (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun s =>
      ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ₀ a pk s, s))).run
        fun x => pure (Φ₀ x))) =
      (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun gVal =>
        ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
          fun x => pure (Φ₀ x)) := by
    have h1 := (congrArg (PMF.map Prod.fst) hlog).symm
    simp only [PMF.map_bind, map_fst_eval_runLog] at h1
    rw [h1, ← uniformOfFintype_map_saltedOAEPOut_gOut k0 mLen k1, PMF.bind_map]
    rfl
  have hhit : (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun s =>
      (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ₀ a pk s, s))).runLog
        fun x => pure (Φ₀ x))).map fun z => saltedOAEPHitGPred a pk r z.2) =
      (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun gVal =>
        (ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut
          (saltedOAEPH Φ₀ a pk)).runLog fun x => pure (Φ₀ x))).map
            fun z => saltedOAEPHitGPred a pk r z.2 := by
    have h1 := (congrArg (PMF.map fun z => saltedOAEPHitGPred a pk r z.2) hlog).symm
    simp only [PMF.map_bind] at h1
    rw [h1, ← uniformOfFintype_map_saltedOAEPOut_gOut k0 mLen k1, PMF.bind_map]
    rfl
  rw [hmid, hhit, PMF.bind_apply]
  exact (Game.coe_advantage_bind_le_tsum _ _ _).trans <| tsum_le_tsum fun gVal =>
    mul_le_mul_of_nonneg_left (adv_fixedG_update_le f sel B a pk r Φ₀ gVal) zero_le

private theorem avg_salt_pk_r_split_fixed_G
    [Fintype Salt] [Nonempty Salt] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK) (g₁ g₂ hit : Salt → PK → BitString k0 → Game)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hfree : ∀ a pk r, (a, Sum.inl (pk, r)) ∉ O.fixed →
      (Game.advantage (g₁ a pk r) (g₂ a pk r) : ℝ≥0∞) ≤ c * hit a pk r true) :
    let avg (h : Salt → PK → BitString k0 → Game) : Game :=
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype (BitString k0)).bind fun r => h a pk r
    (Game.advantage (avg g₁) (avg g₂) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        c.toReal * (Game.succProbability (avg hit) : ℝ) := by
  intro avg
  classical
  let μ := (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
    (PMF.uniformOfFintype (BitString k0)).bind fun r => PMF.pure (a, pk, r)
  have havg (h : Salt → PK → BitString k0 → Game) :
      avg h = μ.bind fun p => h p.1 p.2.1 p.2.2 := by
    simp only [avg, μ, PMF.bind_bind, PMF.pure_bind]
  have hpt (p : Salt × PK × BitString k0) :
      (Game.advantage (g₁ p.1 p.2.1 p.2.2) (g₂ p.1 p.2.1 p.2.2) : ℝ≥0∞) ≤
        PMF.pure (decide ((p.1, Sum.inl (p.2.1, p.2.2)) ∈ O.fixed)) true +
          c * hit p.1 p.2.1 p.2.2 true := by
    by_cases hp : (p.1, Sum.inl (p.2.1, p.2.2)) ∈ O.fixed
    · simp only [hp, decide_true, PMF.pure_apply_self]
      exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
    · simp only [hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      exact hfree p.1 p.2.1 p.2.2 hp
  let badG : Game := μ.bind fun p => PMF.pure (decide ((p.1, Sum.inl (p.2.1, p.2.2)) ∈ O.fixed))
  have hbd : (Game.advantage (avg g₁) (avg g₂) : ℝ≥0∞) ≤ badG true + c * avg hit true := by
    rw [havg g₁, havg g₂, havg hit]
    refine (Game.coe_advantage_bind_le_tsum μ _ _).trans ?_
    refine (tsum_le_tsum fun p =>
      (mul_le_mul_of_nonneg_left (hpt p) zero_le).trans_eq (mul_add ..)).trans ?_
    rw [tsum_add, ← PMF.bind_apply]
    refine add_le_add le_rfl ?_
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun _ => (mul_left_comm ..).le
  have hc' : c * avg hit true ≠ ⊤ := ENNReal.mul_ne_top hc (PMF.apply_ne_top _ _)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hc'⟩) hbd
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hc', ENNReal.toReal_mul] at hr
  have hbad := saltedOAEPBadFixedMassEmb_le O pkGen (fun a pk r => (a, Sum.inl (pk, r)))
    fun pk ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h => by
      cases h
      rfl
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hbad
  have hbad_eq : (Game.succProbability badG : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) := by
    simpa only [badG, μ, PMF.bind_bind, PMF.pure_bind] using hbad
  simp only [ENNReal.coe_toReal, Game.coe_succProbability] at hr hbad_eq ⊢
  linarith

private theorem bind_comm_triple {α β γ δ ε : Type}
    (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ) (ν₃ : PMF δ) (k : α → β → γ → δ → PMF ε) :
    (μ.bind fun h => ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => k h a b c) =
      ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => μ.bind fun h => k h a b c := by
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν₁) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind ν₂) (funext fun _ => PMF.bind_comm ..)

private theorem avg_mid_eq_uniform
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).run
            fun x => pure (Φ x))) =
      bfromGame O (saltedOAEPUniformExperiment pkGen) B := by
  rw [← bind_comm_triple O.toPMF]
  simp only [bfromGame, evalAgainstOracle, saltedOAEPUniformExperiment, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind O.toPMF) (funext fun Φ => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun pk => ?_)))
  rw [PMF.bind_comm (PMF.uniformOfFintype (BitString k0))]
  have hshift (s : BitString (mLen + k1)) :
      (PMF.uniformOfFintype (BitString k0)).bind (fun r =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).run
          fun x => pure (Φ x))) =
      (PMF.uniformOfFintype (BitString k0)).bind fun t =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).run fun x => pure (Φ x)) :=
    Probability.PMF.uniformOfFintype_bind_add_right (saltedOAEPH Φ a pk s) fun t =>
      ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).run fun x => pure (Φ x))
  simp_rw [hshift]
  rw [PMF.bind_comm]
  have hprod : ((PMF.uniformOfFintype (BitString k0)).bind fun t =>
      (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).run fun x => pure (Φ x))) =
      (PMF.uniformOfFintype (BitString k0 × BitString (mLen + k1))).bind fun x =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk x)).run fun x => pure (Φ x)) := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    rfl
  rw [hprod]
  exact Probability.PMF.uniformOfFintype_bind_equiv (f pk) fun y =>
    ProbComp.eval ((saltedOAEPBlindBody B a pk y).run fun x => pure (Φ x))

end Helpers

/-! ### Main `BF-ROM` and Pure-ROM Bounds -/

section MainBFROM

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]

/-- **BF-ROM Salted OAEP Real-vs-Uniform Bound (general message selector).** -/
public theorem bfrom_saltedOAEPRealSel_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOAEPRealSelExperiment pkGen f sel) B)
      (bfromGame O (saltedOAEPUniformExperiment pkGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
          (saltedOAEPInverter (fun pk => f pk) B)) : ℝ) := by
  have hreal : bfromGame O (saltedOAEPRealSelExperiment pkGen f sel) B =
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
          ProbComp.eval ((saltedOAEPRealBody f sel B a pk r).run fun x => pure (Φ x)) := by
    simp only [bfromGame, evalAgainstOracle, saltedOAEPRealSelExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact bind_comm_triple O.toPMF ..
  rw [hreal, ← avg_mid_eq_uniform O pkGen f B]
  have h1 := avg_salt_pk_r_split_fixed_G O pkGen _ _
    (fun a pk r => O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind
      fun s => (ProbComp.eval ((saltedOAEPBlindBody B a pk
        (f pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).map
          fun z => saltedOAEPHitGPred a pk r z.2)
    (c := 1) ENNReal.one_ne_top fun a pk r hf => by
      simpa only [one_mul] using adv_unfixed_G_realSel_le O f sel B a pk r hf
  have h2 := saltedOAEPHitG_total_le O pkGen f hB
  simp only [ENNReal.toReal_one, one_mul] at h1
  linarith

/-- **BF-ROM Salted OAEP IND$-CPA Bound** (real encryption vs. uniformly random ciphertext),
with explicit one-wayness inverter `saltedOAEPInverter`. -/
public theorem bfrom_saltedOAEPRealUniform_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOAEPRealExperiment pkGen f) B)
      (bfromGame O (saltedOAEPUniformExperiment pkGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
          (saltedOAEPInverter (fun pk => f pk) B)) : ℝ) :=
  bfrom_saltedOAEPRealSel_le O pkGen f id hB

/-- **BF-ROM Salted OAEP Left-vs-Right IND-CPA Bound**, charging presampled `G`-coordinates once
and exporting the explicit one-wayness inverter `saltedOAEPInverter`. -/
public theorem bfrom_saltedOAEPLR_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen × BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOAEPLRExperiment pkGen f false) B)
      (bfromGame O (saltedOAEPLRExperiment pkGen f true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
          ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
          (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
            (saltedOAEPInverter (fun pk => f pk) B)) : ℝ)) := by
  have hside (side : Bool) : bfromGame O (saltedOAEPLRExperiment pkGen f side) B =
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
          ProbComp.eval ((saltedOAEPRealBody f (if side then Prod.snd else Prod.fst) B a pk r).run
            fun x => pure (Φ x)) := by
    simp only [bfromGame, evalAgainstOracle, saltedOAEPLRExperiment, saltedOAEPRealSelExperiment,
      run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    cases side <;> exact bind_comm_triple O.toPMF ..
  rw [hside false, hside true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := avg_salt_pk_r_split_fixed_G O pkGen _ _
    (fun a pk r => O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind
      fun s => (ProbComp.eval ((saltedOAEPBlindBody B a pk
        (f pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).map
          fun z => saltedOAEPHitGPred a pk r z.2)
    (c := 2) ENNReal.ofNat_ne_top fun a pk r hf => by
      have hL := adv_unfixed_G_realSel_le O f Prod.fst B a pk r hf
      have hR := adv_unfixed_G_realSel_le O f Prod.snd B a pk r hf
      rw [Game.advantage_comm] at hR
      let mid : Game := O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind
        fun s => ProbComp.eval ((saltedOAEPBlindBody B a pk
          (f pk (r + saltedOAEPH Φ a pk s, s))).run fun x => pure (Φ x))
      refine (ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ mid _)).trans ?_
      rw [ENNReal.coe_add, two_mul]
      exact add_le_add hL hR
  have h2 := saltedOAEPHitG_total_le O pkGen f hB
  simp only [ENNReal.toReal_ofNat] at h1
  linarith

/-- **Pure-ROM (`P = 0`) Salted OAEP IND$-CPA Bound** (junk-free, no `P`/`slack` terms). -/
public theorem rom_saltedOAEPRealUniform_le {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPRealExperiment pkGen f B))
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPUniformExperiment pkGen B)) : ℝ) ≤
      ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (evalAgainstOracle (uniformOracle _ _)
          (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk)
            (saltedOAEPInverter (fun pk => f pk) B))) : ℝ) := by
  let d : SaltedOAEPOut k0 mLen k1 := ⟨fun _ => false, fun _ => false⟩
  let O₀ : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) 0 :=
    ⟨∅, le_rfl, fun _ => d⟩
  have hb := bfrom_saltedOAEPRealUniform_le O₀ pkGen f hB
  simp only [O₀, bfromGame, SaltedSIV.toPMF_emptyOracle d, Nat.cast_zero, zero_div, zero_add] at hb
  exact hb

/-- **Pure-ROM (`P = 0`) Salted OAEP Left-vs-Right IND-CPA Bound** (junk-free, no `P`/`slack`). -/
public theorem rom_saltedOAEPLR_le {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen × BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPLRExperiment pkGen f false B))
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPLRExperiment pkGen f true B)) : ℝ) ≤
      2 * (((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (evalAgainstOracle (uniformOracle _ _)
          (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk)
            (saltedOAEPInverter (fun pk => f pk) B))) : ℝ)) := by
  let d : SaltedOAEPOut k0 mLen k1 := ⟨fun _ => false, fun _ => false⟩
  let O₀ : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) 0 :=
    ⟨∅, le_rfl, fun _ => d⟩
  have hb := bfrom_saltedOAEPLR_le O₀ pkGen f hB
  simp only [O₀, bfromGame, SaltedSIV.toPMF_emptyOracle d, Nat.cast_zero, zero_div, zero_add] at hb
  exact hb

/-- Any zero-query online adversary causes `saltedOAEPInverter` to fail with probability `1`. -/
public theorem succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen fwd)
      (saltedOAEPInverter fwd B)) = 0 := by
  have hzero : bfromGame O (saltedOAEPOwfInvertExperiment pkGen fwd)
      (saltedOAEPInverter fwd B) true = 0 := by
    simp only [bfromGame, evalAgainstOracle, saltedOAEPOwfInvertExperiment, saltedOAEPInverter,
      run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      run_simulateState_log, PMF.bind_bind, PMF.pure_bind]
    refine le_antisymm (Probability.PMF.bind_apply_le_on_support O.toPMF fun Φ _ =>
      Probability.PMF.bind_apply_le_on_support _ fun pk _ =>
        Probability.PMF.bind_apply_le_on_support _ fun x _ =>
          Probability.PMF.bind_apply_le_on_support _ fun a _ =>
            Probability.PMF.bind_apply_le_on_support _ fun z hz => ?_) zero_le
    have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((isQueryBounded_saltedOAEPBlindBody hB a pk (fwd pk x)).length_runLog_le _ z hz))
    rcases z with ⟨_, log⟩
    simp only at hnil
    simp [hnil, extractOAEPPreimage, run_pure, ProbComp.eval_pure]
  simp [Game.succProbability, hzero]

private theorem runState_query_bind_pure {Q M α : Type}
    (Φ : Q → M) (q : Q) (v : α) (l : List (Q × M)) :
    ProbComp.eval (((ProbOracleComp.query (spec := fun _ : Q => M) q >>= fun _ => pure v).runState
      fun q' log => (fun r => (r, log ++ [(q', r)])) <$> pure (Φ q')).run l) =
      PMF.pure (v, l ++ [(q, Φ q)]) := by
  simp only [runState_bind, runState_query, runState_pure, StateT.run_bind, StateT.run_pure,
    ProbComp.eval_bind]
  simp [StateT.run, ProbComp.eval_pure]

/-- Exact OWF inversion probability `1 / (2 ^ k0 * 2 ^ (mLen + k1))` for a concrete `T = 1`
per-stage adversary that makes one fixed `G`-query in stage 1 and one fixed `H`-query in stage 2
(used for closed nonzero-query non-vacuity witnesses). -/
public theorem succProbability_saltedOAEPOwfInvert_oneEach_eq {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (req₀ : Req) (r₀ : BitString k0) (s₀ : BitString (mLen + k1)) :
    let B : SaltedOAEPOnline Salt PK Unit Req k0 mLen k1 := fun c =>
      match c.stage2 with
      | none => ProbOracleComp.query (c.salt, Sum.inl (c.pk, r₀)) >>=
          fun _ => pure (.inl (req₀, ()))
      | some _ => ProbOracleComp.query (c.salt, Sum.inr (c.pk, s₀)) >>=
          fun _ => pure (.inr false)
    (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
      (saltedOAEPInverter (fun pk => f pk) B)) : ℝ) =
      1 / ((2 : ℝ) ^ k0 * (2 : ℝ) ^ (mLen + k1)) := by
  intro B
  have hrun (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) (pk : PK)
      (a : Salt) (x : BitString k0 × BitString (mLen + k1)) :
      ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk x)).runLog fun q => pure (Φ q)) =
        PMF.pure (false, [((a, Sum.inl (pk, r₀)), Φ (a, Sum.inl (pk, r₀))),
          ((a, Sum.inr (pk, s₀)), Φ (a, Sum.inr (pk, s₀)))]) := by
    simp only [saltedOAEPBlindBody, runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind]
    rw [show B ⟨a, pk, none⟩ = _ from rfl, runState_query_bind_pure, PMF.pure_bind]
    simp only [saltedOAEPStage2, runState_bind, StateT.run_bind, ProbComp.eval_bind]
    rw [show B ⟨a, pk, some ((), f pk x)⟩ = _ from rfl, runState_query_bind_pure, PMF.pure_bind]
    simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
  have hex (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) (pk : PK)
      (a : Salt) (x : BitString k0 × BitString (mLen + k1)) :
      extractOAEPPreimage (f pk) a pk (f pk x)
          [((a, Sum.inl (pk, r₀)), Φ (a, Sum.inl (pk, r₀))),
           ((a, Sum.inr (pk, s₀)), Φ (a, Sum.inr (pk, s₀)))] =
        if f pk (r₀ + saltedOAEPH Φ a pk s₀, s₀) = f pk x then
          some (r₀ + saltedOAEPH Φ a pk s₀, s₀)
        else none := by
    by_cases h : (r₀ + (Φ (a, Sum.inr (pk, s₀))).hOut, s₀) = x <;>
      simp [extractOAEPPreimage, saltedOAEPH, List.findSome?_cons, h]
  have hinner (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) (pk : PK) :
      ((PMF.uniformOfFintype (BitString k0 × BitString (mLen + k1))).bind fun x =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          PMF.pure (match extractOAEPPreimage (f pk) a pk (f pk x)
              [((a, Sum.inl (pk, r₀)), Φ (a, Sum.inl (pk, r₀))),
               ((a, Sum.inr (pk, s₀)), Φ (a, Sum.inr (pk, s₀)))] with
            | some x' => decide (f pk x' = f pk x) | none => false)) true =
        ((Fintype.card (BitString k0 × BitString (mLen + k1)) : ℝ≥0∞))⁻¹ := by
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_of_forall _ fun a => ?_
    let target : BitString k0 × BitString (mLen + k1) := (r₀ + saltedOAEPH Φ a pk s₀, s₀)
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single target]
    · simp only [hex, target, ↓reduceIte, decide_true, PMF.pure_apply_self, mul_one,
        PMF.uniformOfFintype_apply]
    · intro x _ hne
      have hne' : f pk target ≠ f pk x := fun h => hne ((f pk).injective h).symm
      simp [hex, target, hne']
    · intro h
      exact absurd (Finset.mem_univ target) h
  have heq : (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
      (saltedOAEPInverter (fun pk => f pk) B)) true =
      ((Fintype.card (BitString k0 × BitString (mLen + k1)) : ℝ≥0∞))⁻¹ := by
    simp only [bfromGame, evalAgainstOracle, saltedOAEPOwfInvertExperiment, saltedOAEPInverter,
      run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      run_simulateState_log, hrun, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_of_forall O.toPMF fun Φ =>
      Probability.PMF.bind_apply_of_forall _ fun pk => ?_
    refine (congrArg (fun p : PMF Bool => p true) ?_).trans (hinner Φ pk)
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun a => ?_))
    cases extractOAEPPreimage (f pk) a pk (f pk x) _ <;> simp [run_pure, ProbComp.eval_pure]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod,
    BitString.card, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    one_div]

end MainBFROM

end Cslib.Crypto.AIROM
