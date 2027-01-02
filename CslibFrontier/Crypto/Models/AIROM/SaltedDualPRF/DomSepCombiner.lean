/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDualPRF.Combiner
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Domain-Separated Two-Stage Dual-PRF Key Combiner IND$ Security

This module proves unconditional information-theoretic IND$ security in `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM` for the domain-separated two-stage dual-PRF key combiner

```
saltedDomSepCombine H a ctx k1 k2 = H (a, Sum.inr (H (a, Sum.inl (k1, k2)), ctx))
```

modeling TLS 1.3 HKDF-Extract-then-Expand with dual-PRF extraction and context-separated
derivation, where the adversary adaptively chooses both the corrupt key and the context `ctx`.
A two-hop resampling proof via `SaltedSlice.bfrom_weighted_resample_le` proves

```
Adv_left(P, T) <= P / (|Salt| * |K1|) + (2 * T + 1) / |K1|
                + P / (|Salt| * |Out|) + (2 * T) / |Out|
```

and symmetrically with `|K2|` via `domSepCombineSwapEquiv`.

## Main results

* `Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_domSepCombineLeft_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineLeft_exp_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineLeft_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineLeft_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_domSepCombineLeft`: left-honest bounds.
* `Cslib.Crypto.AIROM.SaltedDualPRF.bfrom_domSepCombineRight_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineRight_exp_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineRight_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.airom_domSepCombineRight_le_sqrt`,
  `Cslib.Crypto.AIROM.SaltedDualPRF.negligible_airom_domSepCombineRight`: right-honest bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedDualPRF

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section DomSepCombine

private theorem card_badProj_sum_le {Salt X K R : Type} {P : ℕ}
    [Fintype Salt] [DecidableEq Salt] [DecidableEq K]
    (O : BitFixingOracle (Salt × X) R P) (proj : X → Option K) :
    ∑ a : Salt, ((O.fixed.filter fun q => q.1 = a).biUnion fun q =>
      match proj q.2 with
      | some k => {k}
      | none => ∅).card ≤ P := by
  have hopt (x : X) : (match proj x with | some k => ({k} : Finset K) | none => ∅).card ≤ 1 := by
    cases proj x <;> simp
  have hfib (a : Salt) :
      ((O.fixed.filter fun q => q.1 = a).biUnion fun q =>
        match proj q.2 with
        | some k => ({k} : Finset K)
        | none => ∅).card ≤ (O.fixed.filter fun q => q.1 = a).card :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun q _ => hopt q.2).trans_eq (by simp)
  exact (Finset.sum_le_sum fun a _ => hfib a).trans <|
    (Finset.card_eq_sum_card_fiberwise
      (f := fun q => q.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.le.trans
      O.card_le

private def extractKeyProj {K1 K2 Out Ctx : Type} :
    (K1 × K2) ⊕ (Out × Ctx) → Option K1
  | Sum.inl (k1, _) => some k1
  | Sum.inr _ => none

private def expandKeyProj {K1 K2 Out Ctx : Type} :
    (K1 × K2) ⊕ (Out × Ctx) → Option Out
  | Sum.inl _ => none
  | Sum.inr (prk, _) => some prk

private def liftDomProj {Salt X K : Type} [DecidableEq Salt]
    (a : Salt) (proj : X → Option K) (q : Salt × X) : Option K :=
  if q.1 = a then proj q.2 else none

private theorem eval_domSep_hop_blind {Salt X Y Z Out State : Type}
    [Fintype Z] [DecidableEq Z] [Fintype Out] [Nonempty Out]
    (a : Salt) (H : Salt × X → Out) (idx : Y → Z)
    (idealEval : Salt → Out → Y → ProbOracleComp (fun _ : Salt × X => Out) Out)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × X => Out) ((Y × State) ⊕ Bool)) :
    (∑ f : Z → Out, (uniformOracle Z Out f).toReal *
        Pr[(twoPhaseProg a (fun y => idealEval a (f (idx y)) y) B).run fun q => pure (H q)]) =
      Pr[(ProbOracleComp.sample ($ᵗ Out) >>= fun r =>
        twoPhaseProg a (fun y => idealEval a r y) B).run fun q => pure (H q)] := by
  have hcomm : (uniformOracle Z Out).bind (fun f =>
        ProbComp.eval ((twoPhaseProg a (fun y => idealEval a (f (idx y)) y) B).run
          fun q => pure (H q))) =
      (PMF.uniformOfFintype Out).bind fun r =>
        ProbComp.eval ((twoPhaseProg a (fun y => idealEval a r y) B).run fun q => pure (H q)) := by
    simp only [twoPhaseProg, run_bind, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => simp
    | inl p =>
      rw [uniformOracle, ← Probability.PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : Z => Out) (idx p.1), PMF.bind_map]
      rfl
  have h1 := congrArg (fun μ : PMF Bool => (μ true).toReal) hcomm
  simp only [Probability.PMF.bind_apply_toReal] at h1
  simpa only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform] using h1

private theorem bfrom_domSep_hop_le {Salt X K Y Z Out State : Type} {P budget T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]
    [Finite Z] [Fintype Out] [Nonempty Out]
    (O : BitFixingOracle (Salt × X) Out P)
    (proj : X → Option K) (idx : Y → Z) (e : Salt → K → Z → Salt × X)
    (he : ∀ a k, Function.Injective (e a k))
    (hproj : ∀ a k z, liftDomProj a proj (e a k z) = some k)
    (realEval : Salt → K → Y → ProbOracleComp (fun _ : Salt × X => Out) Out)
    (idealEval : Salt → Out → Y → ProbOracleComp (fun _ : Salt × X => Out) Out)
    (hrew : ∀ a k H f y,
      (realEval a k y).run (fun q => pure (Function.extend (e a k) f H q)) =
        (idealEval a (f (idx y)) y).run (fun q => pure (Function.extend (e a k) f H q)))
    (hbd : ∀ a r y, (idealEval a r y).IsQueryBounded budget)
    (B : Salt × Option (State × Out) →
      ProbOracleComp (fun _ : Salt × X => Out) ((Y × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let k ← ProbOracleComp.sample ($ᵗ K)
        twoPhaseProg a (realEval a k) B))
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let r ← ProbOracleComp.sample ($ᵗ Out)
        twoPhaseProg a (idealEval a r) B)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((2 * T + budget : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  let bad (a : Salt) : Finset K :=
    (O.fixed.filter fun q => q.1 = a).biUnion fun q =>
      match proj q.2 with
      | some k => {k}
      | none => ∅
  have hfree : ∀ a k, k ∉ bad a → ∀ z : Z, e a k z ∉ O.fixed := fun a k hk z hz => by
    have hp := hproj a k z
    dsimp only [liftDomProj] at hp
    split_ifs at hp with ha
    exact hk (Finset.mem_biUnion.mpr ⟨e a k z, Finset.mem_filter.mpr ⟨hz, ha⟩, by simp [hp]⟩)
  let blindEval a (f : Z → Out) y := idealEval a (f (idx y)) y
  rw [bfrom_salted_adv_eq_avg]
  have hrew' : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
      ∑ H, (O.toPMF H).toReal *
        (Pr[(twoPhaseProg a (realEval a k) B).run fun q => pure (H q)] -
          Pr[(ProbOracleComp.sample ($ᵗ Out) >>= fun r =>
            twoPhaseProg a (idealEval a r) B).run fun q => pure (H q)]) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k : K, (PMF.uniformOfFintype K k).toReal *
        ∑ H, (O.toPMF H).toReal *
          (Pr[(twoPhaseProg a (realEval a k) B).run fun q => pure (H q)] -
            Pr[(ProbOracleComp.sample ($ᵗ Out) >>= fun r =>
              twoPhaseProg a (idealEval a r) B).run fun q => pure (H q)]) := by
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [hrew']
  refine (bfrom_weighted_resample_le O (PMF.uniformOfFintype K)
    (wmax := (Fintype.card K : ℝ)⁻¹)
    (fun k => (Probability.PMF.uniformOfFintype_apply_toReal k).le)
    e he bad hfree (card_badProj_sum_le O proj)
    (fun a k H => Pr[(twoPhaseProg a (realEval a k) B).run fun q => pure (H q)])
    (fun a H f => Pr[(twoPhaseProg a (blindEval a f) B).run fun q => pure (H q)])
    (fun a k H f => predHitProb H (fun q => decide (liftDomProj a proj q = some k))
      (twoPhaseProg a (blindEval a f) B))
    (fun a H => Pr[(ProbOracleComp.sample ($ᵗ Out) >>= fun r =>
      twoPhaseProg a (idealEval a r) B).run fun q => pure (H q)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := ((2 * T + budget : ℕ) : ℝ)) (err := 0)
    (fun a k H f => by
      have heq : (twoPhaseProg a (realEval a k) B).run
            (fun q => pure (Function.extend (e a k) f H q)) =
          (twoPhaseProg a (blindEval a f) B).run
            (fun q => pure (Function.extend (e a k) f H q)) := by
        unfold twoPhaseProg
        simp only [run_bind]
        refine congrArg (_ >>= ·) (funext fun resp => ?_)
        cases resp with
        | inr _ => rfl
        | inl p =>
          dsimp only
          rw [run_bind, run_bind, hrew a k H f p.1]
      rw [show Pr[(twoPhaseProg a (realEval a k) B).run
            fun q => pure (Function.extend (e a k) f H q)] =
          Pr[(twoPhaseProg a (blindEval a f) B).run
            fun q => pure (Function.extend (e a k) f H q)] from congrArg (fun p => Pr[p]) heq]
      exact abs_run_agree_sub_le (Function.extend (e a k) f H) H
        (fun q => decide (liftDomProj a proj q = some k)) (fun q hq =>
          Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => by
            subst hz
            simp [hproj a k z] at hq) (twoPhaseProg a (blindEval a f) B))
    (fun a H => by
      rw [eval_domSep_hop_blind a H idx idealEval B, sub_self, abs_zero])
    (fun a H f => sum_predHitProb_le H (liftDomProj a proj)
      (isQueryBounded_twoPhaseProg a (fun y => hbd a (f (idx y)) y) hB))).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable {Salt K1 K2 Out Ctx State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K1] [Nonempty K1] [DecidableEq K1]
  [Fintype K2] [Nonempty K2] [DecidableEq K2]
  [Fintype Out] [Nonempty Out] [DecidableEq Out]
  [Fintype Ctx] [DecidableEq Ctx]

omit [Nonempty K2] in
/-- **BF-ROM Left-Honest Domain-Separated Combiner IND$ Bound.** Holds unconditionally for all
`P, T : Nat`. -/
public theorem bfrom_domSepCombineLeft_le {P T : ℕ}
    (O : BitFixingOracle (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out P)
    (B : DomSepOnline Salt K1 K2 Out Ctx K2 State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O domSepCombineLeftRealExp B)
      (bfromGame O domSepCombineLeftIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  have h1 := bfrom_domSep_hop_le (budget := 1) O extractKeyProj Prod.fst
    (fun a k1 k2 => (a, Sum.inl (k1, k2)))
    (fun _ _ _ _ h => by simpa using h)
    (fun a k1 k2 => by simp [liftDomProj, extractKeyProj])
    (fun a k1 p => saltedDomSepCombineM a p.2 k1 p.1)
    (fun a r p => ProbOracleComp.query (a, Sum.inr (r, p.2)))
    (fun a k1 H f p => by
      have hinj : Function.Injective (fun k2 : K2 =>
          ((a, Sum.inl (k1, k2)) : DualPrfCombineDomain Salt K1 K2 Out Ctx)) :=
        fun _ _ h => by simpa using h
      simp only [saltedDomSepCombineM, run_bind, run_query, pure_bind, hinj.extend_apply])
    (fun _ _ _ => IsQueryBounded.query _) B hB
  have h2 := bfrom_domSep_hop_le (budget := 0) O expandKeyProj Prod.snd
    (fun a prk ctx => (a, Sum.inr (prk, ctx)))
    (fun _ _ _ _ h => by simpa using h)
    (fun a prk ctx => by simp [liftDomProj, expandKeyProj])
    (fun a prk p => ProbOracleComp.query (a, Sum.inr (prk, p.2)))
    (fun _ r _ => pure r)
    (fun a prk H f p => by
      have hinj : Function.Injective (fun ctx : Ctx =>
          ((a, Sum.inr (prk, ctx)) : DualPrfCombineDomain Salt K1 K2 Out Ctx)) :=
        fun _ _ h => by simpa using h
      simp only [run_query, run_pure, hinj.extend_apply])
    (fun _ r _ => .pure r 0) B hB
  have htri := NNReal.coe_le_coe.mpr (Game.advantage_triangle
    (bfromGame O domSepCombineLeftRealExp B)
    (bfromGame O domSepCombineLeftHybridExp B)
    (bfromGame O domSepCombineLeftIdealExp B))
  rw [NNReal.coe_add] at htri
  have hideal : bfromGame O domSepCombineLeftIdealExp B =
      evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let r ← ProbOracleComp.sample ($ᵗ Out)
        twoPhaseProg a (fun _ => pure r) B) := by
    simp only [bfromGame, evalAgainstOracle, domSepCombineLeftIdealExp, twoPhaseProg,
      run_bind, run_sample, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun H => congrArg (PMF.bind _) (funext fun a => ?_))
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr _ => simp
    | inl _ => simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  change (Game.advantage (bfromGame O domSepCombineLeftRealExp B)
      (bfromGame O domSepCombineLeftHybridExp B) : ℝ) ≤ _ at h1
  have h2' : (Game.advantage (bfromGame O domSepCombineLeftHybridExp B)
      (bfromGame O domSepCombineLeftIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
    rw [hideal]
    change (Game.advantage (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let prk ← ProbOracleComp.sample ($ᵗ Out)
        twoPhaseProg a (fun p => ProbOracleComp.query (a, Sum.inr (prk, p.2))) B)) _ : ℝ) ≤ _
    simpa only [add_zero] using h2
  linarith

omit [Nonempty K2] in
/-- **AI-ROM Left-Honest Domain-Separated Combiner IND$ Bound (exponential form).** -/
public theorem airom_domSepCombineLeft_exp_le {S T P : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K2 × Ctx) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (domSepCombineLeftRealGame A) (domSepCombineLeftIdealGame A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K1 : ℝ)) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
      2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le domSepCombineLeftRealExp domSepCombineLeftIdealExp
    (fun _ hB => isQueryBounded_domSepCombineLeftRealExp hB)
    (fun _ hB => (isQueryBounded_domSepCombineLeftIdealExp hB).mono (by omega))
    A hA hP hslack fun O σ => bfrom_domSepCombineLeft_le O (A.online σ) (hA.online_bounded σ)

omit [Nonempty K2] in
/-- **Pure-ROM (`S = 0`) Left-Honest Domain-Separated Combiner IND$ Bound.** -/
public theorem airom_domSepCombineLeft_zero_le {T : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out 0
      (Salt × Option (State × Out)) (((K2 × Ctx) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (domSepCombineLeftRealGame A) (domSepCombineLeftIdealGame A) : ℝ) ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  let v₀ : DualPrfCombineDomain Salt K1 K2 Out Ctx → Out :=
    fun _ => Classical.choice ‹Nonempty Out›
  let O0 : BitFixingOracle (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out 0 := ⟨∅, le_rfl, v₀⟩
  rw [domSepCombineLeftRealGame, domSepCombineLeftIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa using bfrom_domSepCombineLeft_le (P := 0) O0 (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)

omit [Nonempty K2] in
/-- **Balanced Square-Root `AI-ROM` Left-Honest Domain-Separated Combiner IND$ Bound.** -/
public theorem airom_domSepCombineLeft_le_sqrt {S T : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K2 × Ctx) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let q : ℝ := 1 / (Fintype.card K1 : ℝ) + 1 / (Fintype.card Out : ℝ)
    let T_exp : ℝ := ((2 * T + 2 : ℕ) : ℝ)
    (Game.advantage (domSepCombineLeftRealGame A) (domSepCombineLeftIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp * q / (Fintype.card Salt : ℝ)) +
        q / (Fintype.card Salt : ℝ) + ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro q T_exp
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK1_pos : (0 : ℝ) < Fintype.card K1 := by exact_mod_cast Fintype.card_pos (α := K1)
  have hOut_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have h := airom_sqrt_of_exp_le
    (SK := (Fintype.card Salt : ℝ) / q) (num := ((S : ℝ) + slack) * T_exp)
    (rest := ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
      ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ))
    (slack := slack) (div_pos hSalt_pos hq_pos) (by positivity) fun P hP => by
      refine (airom_domSepCombineLeft_exp_le (P := P) A hA hP hslack).trans_eq ?_
      dsimp only [q, T_exp]
      field_simp [hSalt_pos.ne', hK1_pos.ne', hOut_pos.ne', hq_pos.ne']
      ring
  refine h.trans_eq ?_
  dsimp only [q, T_exp]
  field_simp [hSalt_pos.ne', hK1_pos.ne', hOut_pos.ne', hq_pos.ne']
  ring

private theorem domSepRightReal_reindex_eq {Salt K1 K2 Out Ctx State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K2] [Nonempty K2]
    (B : DomSepOnline Salt K1 K2 Out Ctx K1 State)
    (H' : DualPrfCombineDomain Salt K2 K1 Out Ctx → Out) :
    ProbComp.eval ((domSepCombineLeftRealExp (domSepCombineSwapOnline B)).run
        fun x => pure (H' x)) =
      ProbComp.eval ((domSepCombineRightRealExp B).run
        fun x => pure (H' (domSepCombineSwapEquiv.symm x))) := by
  simp only [domSepCombineLeftRealExp, domSepCombineRightRealExp, domSepCombineSwapOnline,
    run_bind, run_sample]
  congr 1
  refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
    congrArg (_ >>= ·) (funext fun (k2 : K2) =>
      run_twoPhaseProg_reindex domSepCombineSwapEquiv a
        (fun p => saltedDomSepCombineM a p.2 p.1 k2)
        (fun p => saltedDomSepCombineM a p.2 k2 p.1)
        (fun _ _ => by simp [saltedDomSepCombineM, domSepCombineSwapEquiv, run_bind, run_query])
        B H'))

private theorem domSepRightIdeal_reindex_eq {Salt K1 K2 Out Ctx State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out]
    (B : DomSepOnline Salt K1 K2 Out Ctx K1 State)
    (H' : DualPrfCombineDomain Salt K2 K1 Out Ctx → Out) :
    ProbComp.eval ((domSepCombineLeftIdealExp (domSepCombineSwapOnline B)).run
        fun x => pure (H' x)) =
      ProbComp.eval ((domSepCombineRightIdealExp B).run
        fun x => pure (H' (domSepCombineSwapEquiv.symm x))) := by
  simp only [domSepCombineLeftIdealExp, domSepCombineRightIdealExp, domSepCombineSwapOnline,
    run_bind, run_sample]
  congr 1
  refine congrArg (_ >>= ·) (funext fun (a : Salt) =>
    run_twoPhaseProg_reindex domSepCombineSwapEquiv a (fun _ => ProbOracleComp.sample ($ᵗ Out))
      (fun _ => ProbOracleComp.sample ($ᵗ Out)) (fun _ _ => by simp [run_sample]) B H')

omit [Nonempty K1] in
/-- Key-swap equality reducing right-honest domain-separated combiner advantage to left-honest
advantage. -/
public theorem airom_domSepRight_adv_eq_left {S : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K1 × Ctx) × State) ⊕ Bool)) :
    Game.advantage (domSepCombineRightRealGame A) (domSepCombineRightIdealGame A) =
      Game.advantage (domSepCombineLeftRealGame (domSepCombineSwapAdversary A))
        (domSepCombineLeftIdealGame (domSepCombineSwapAdversary A)) := by
  rw [domSepCombineRightRealGame, domSepCombineRightIdealGame,
      airomGame_reindex_eq domSepCombineSwapEquiv _ _ A (fun σ => domSepRightReal_reindex_eq _),
      airomGame_reindex_eq domSepCombineSwapEquiv _ _ A (fun σ => domSepRightIdeal_reindex_eq _)]
  rfl

omit [Nonempty K1] in
/-- **BF-ROM Right-Honest Domain-Separated Combiner IND$ Bound.** Proved by key-swap symmetry. -/
public theorem bfrom_domSepCombineRight_le {P T : ℕ}
    (O : BitFixingOracle (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out P)
    (B : DomSepOnline Salt K1 K2 Out Ctx K1 State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O domSepCombineRightRealExp B)
      (bfromGame O domSepCombineRightIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K2 : ℝ) +
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  rw [bfromGame_reindex_eq domSepCombineSwapEquiv O _ _ B (domSepCombineSwapOnline B)
        (domSepRightReal_reindex_eq B),
      bfromGame_reindex_eq domSepCombineSwapEquiv O _ _ B (domSepCombineSwapOnline B)
        (domSepRightIdeal_reindex_eq B)]
  exact bfrom_domSepCombineLeft_le (O.reindex domSepCombineSwapEquiv) (domSepCombineSwapOnline B)
    (isQueryBounded_reindexOnline domSepCombineSwapEquiv hB)

omit [Nonempty K1] in
/-- **AI-ROM Right-Honest Domain-Separated Combiner IND$ Bound (exponential form).** -/
public theorem airom_domSepCombineRight_exp_le {S T P : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K1 × Ctx) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (domSepCombineRightRealGame A) (domSepCombineRightIdealGame A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K2 : ℝ)) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K2 : ℝ) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Out : ℝ)) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ)) +
      2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) := by
  rw [airom_domSepRight_adv_eq_left]
  exact airom_domSepCombineLeft_exp_le (domSepCombineSwapAdversary A)
    (isQueryBounded_reindexAdversary domSepCombineSwapEquiv hA) hP hslack

omit [Nonempty K1] in
/-- **Pure-ROM (`S = 0`) Right-Honest Domain-Separated Combiner IND$ Bound.** -/
public theorem airom_domSepCombineRight_zero_le {T : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out 0
      (Salt × Option (State × Out)) (((K1 × Ctx) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (domSepCombineRightRealGame A) (domSepCombineRightIdealGame A) : ℝ) ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K2 : ℝ) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  rw [airom_domSepRight_adv_eq_left]
  exact airom_domSepCombineLeft_zero_le (domSepCombineSwapAdversary A)
    (isQueryBounded_reindexAdversary domSepCombineSwapEquiv hA)

omit [Nonempty K1] in
/-- **Balanced Square-Root `AI-ROM` Right-Honest Domain-Separated Combiner IND$ Bound.** -/
public theorem airom_domSepCombineRight_le_sqrt {S T : ℕ}
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K1 × Ctx) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let q : ℝ := 1 / (Fintype.card K2 : ℝ) + 1 / (Fintype.card Out : ℝ)
    let T_exp : ℝ := ((2 * T + 2 : ℕ) : ℝ)
    (Game.advantage (domSepCombineRightRealGame A) (domSepCombineRightIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp * q / (Fintype.card Salt : ℝ)) +
        q / (Fintype.card Salt : ℝ) + ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K2 : ℝ) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) + (2 : ℝ) ^ (-slack) := by
  rw [airom_domSepRight_adv_eq_left]
  exact airom_domSepCombineLeft_le_sqrt (domSepCombineSwapAdversary A)
    (isQueryBounded_reindexAdversary domSepCombineSwapEquiv hA) hslack

end DomSepCombine

private theorem domSep_asymp_step {S T Scard Kcard Ocard n : ℕ} {adv : ℝ}
    (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hO : 2 ^ n ≤ Ocard)
    (hzero : S = 0 → adv ≤ ((2 * T + 1 : ℕ) : ℝ) / (Kcard : ℝ) +
      ((2 * T : ℕ) : ℝ) / (Ocard : ℝ))
    (hsqrt : adv ≤ (1 + 2 * Real.log 2) *
        Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) *
          (1 / (Kcard : ℝ) + 1 / (Ocard : ℝ)) / (Scard : ℝ)) +
      (1 / (Kcard : ℝ) + 1 / (Ocard : ℝ)) / (Scard : ℝ) +
      ((2 * T + 1 : ℕ) : ℝ) / (Kcard : ℝ) + ((2 * T : ℕ) : ℝ) / (Ocard : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt ((((n + 2) * (2 * T + 2) : ℕ) : ℝ) *
        ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + (S : ℝ) / ((Scard : ℝ) * (Ocard : ℝ)))) +
      ((4 * T + 3 : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_le : 1 / (Kcard : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr; exact_mod_cast hK
  have hO_le : 1 / (Ocard : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr; exact_mod_cast hO
  have hrest : ((2 * T + 1 : ℕ) : ℝ) / (Kcard : ℝ) + ((2 * T : ℕ) : ℝ) / (Ocard : ℝ) ≤
      ((4 * T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ ((2 * T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
            gcongr
            · exact_mod_cast hK
            · exact_mod_cast hO
      _ = _ := by
            push_cast
            ring
  have hcomb : ((4 * T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n + 2 / (2 : ℝ) ^ n =
      ((4 * T + 3 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    ring
  by_cases hS0 : S = 0
  · subst hS0
    have hz := hzero rfl
    have hnn1 : 0 ≤ 3 * Real.sqrt ((((n + 2) * (2 * T + 2) : ℕ) : ℝ) *
        ((0 : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + (0 : ℝ) / ((Scard : ℝ) * (Ocard : ℝ)))) := by
      positivity
    have hnn2 : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ n := by positivity
    have hnn3 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    simpa only [Nat.cast_zero] using show _ ≤ _ by linarith
  · have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hSc : (1 : ℝ) ≤ (Scard : ℝ) := by exact_mod_cast hS_pos
    have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos two_pos]
    have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) *
          (1 / (Kcard : ℝ) + 1 / (Ocard : ℝ)) / (Scard : ℝ) ≤
        (((n + 2) * (2 * T + 2) : ℕ) : ℝ) *
          ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + (S : ℝ) / ((Scard : ℝ) * (Ocard : ℝ))) := by
      have hslack : (S : ℝ) + ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (S : ℝ) := by
        push_cast
        nlinarith
      calc _ ≤ (((n + 2 : ℕ) : ℝ) * (S : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) *
              (1 / (Kcard : ℝ) + 1 / (Ocard : ℝ)) / (Scard : ℝ) := by gcongr
        _ = _ := by
              push_cast
              ring
    have ht_sqrt := mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
    have hdiv : (1 / (Kcard : ℝ) + 1 / (Ocard : ℝ)) / (Scard : ℝ) ≤ 2 / (2 : ℝ) ^ n := by
      refine (div_le_self (by positivity) hSc).trans ?_
      linarith [show 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n = 2 / (2 : ℝ) ^ n by ring]
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
    linarith

private theorem domSepCombineLeft_zero_of_eq
    {Salt K1 K2 Out Ctx State : Type} {S T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K1] [Nonempty K1] [DecidableEq K1]
    [Fintype K2] [DecidableEq K2]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    [Fintype Ctx] [DecidableEq Ctx]
    (hS : S = 0)
    (A : AIROMAdversary (DualPrfCombineDomain Salt K1 K2 Out Ctx) Out S
      (Salt × Option (State × Out)) (((K2 × Ctx) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (domSepCombineLeftRealGame A) (domSepCombineLeftIdealGame A) : ℝ) ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K1 : ℝ) +
        ((2 * T : ℕ) : ℝ) / (Fintype.card Out : ℝ) := by
  subst hS
  exact airom_domSepCombineLeft_zero_le A hA

/-- **Sharp Asymptotic `AI-ROM` Left-Honest Domain-Separated Combiner IND$ Security.** -/
public theorem negligible_airom_domSepCombineLeft
    {Salt K1 K2 Out Ctx State : ℕ → Type} {S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K1 n)] [∀ n, Nonempty (K1 n)] [∀ n, DecidableEq (K1 n)]
    [∀ n, Fintype (K2 n)] [∀ n, DecidableEq (K2 n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)] [∀ n, DecidableEq (Out n)]
    [∀ n, Fintype (Ctx n)] [∀ n, DecidableEq (Ctx n)]
    (hT : PolynomiallyBounded T)
    (hSK1 : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K1 n) : ℝ≥0))))
    (hSOut : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Out n) : ℝ≥0))))
    (hK1 : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K1 n))
    (hOut : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Out n))
    (A : ∀ n, AIROMAdversary (DualPrfCombineDomain (Salt n) (K1 n) (K2 n) (Out n) (Ctx n))
      (Out n) (S n) (Salt n × Option (State n × Out n)) (((K2 n × Ctx n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (domSepCombineLeftRealGame (A n))
      (domSepCombineLeftIdealGame (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (n + 2) * (2 * T n + 2)
  let poly2 : ℕ → ℕ := fun n => 4 * T n + 3
  have hpoly1 : PolynomiallyBounded poly1 :=
    (PolynomiallyBounded.id.add (.const 2)).mul (((PolynomiallyBounded.const 2).mul hT).add
      (.const 2))
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 4).mul hT).add (.const 3)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (domSepCombineLeftRealGame (A n))
        (domSepCombineLeftIdealGame (A n)) : ℝ) ≤
      3 * Real.sqrt ((poly1 n : ℝ) *
          ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K1 n) : ℝ)) +
            (S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (Out n) : ℝ)))) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK1, hOut] with n hKn hOn
    exact domSep_asymp_step Fintype.card_pos hKn hOn
      (fun h0 => domSepCombineLeft_zero_of_eq h0 (A n) (hA n))
      (airom_domSepCombineLeft_le_sqrt (A n) (hA n) (slack := ((n + 1 : ℕ) : ℝ)) (by positivity))
  have hSK1' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K1 n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK1
  have hSOut' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (Out n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSOut
  negligible eventually hle

/-- **Sharp Asymptotic `AI-ROM` Right-Honest Domain-Separated Combiner IND$ Security.** -/
public theorem negligible_airom_domSepCombineRight
    {Salt K1 K2 Out Ctx State : ℕ → Type} {S T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K1 n)] [∀ n, DecidableEq (K1 n)]
    [∀ n, Fintype (K2 n)] [∀ n, Nonempty (K2 n)] [∀ n, DecidableEq (K2 n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)] [∀ n, DecidableEq (Out n)]
    [∀ n, Fintype (Ctx n)] [∀ n, DecidableEq (Ctx n)]
    (hT : PolynomiallyBounded T)
    (hSK2 : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K2 n) : ℝ≥0))))
    (hSOut : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Out n) : ℝ≥0))))
    (hK2 : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K2 n))
    (hOut : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Out n))
    (A : ∀ n, AIROMAdversary (DualPrfCombineDomain (Salt n) (K1 n) (K2 n) (Out n) (Ctx n))
      (Out n) (S n) (Salt n × Option (State n × Out n)) (((K1 n × Ctx n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (domSepCombineRightRealGame (A n))
      (domSepCombineRightIdealGame (A n))) := by
  have heq : (fun n => Game.advantage (domSepCombineRightRealGame (A n))
        (domSepCombineRightIdealGame (A n))) =
      (fun n => Game.advantage (domSepCombineLeftRealGame (domSepCombineSwapAdversary (A n)))
        (domSepCombineLeftIdealGame (domSepCombineSwapAdversary (A n)))) :=
    funext fun n => airom_domSepRight_adv_eq_left (A n)
  rw [heq]
  exact negligible_airom_domSepCombineLeft hT hSK2 hSOut hK2 hOut
    (fun n => domSepCombineSwapAdversary (A n))
    (fun n => isQueryBounded_reindexAdversary domSepCombineSwapEquiv (hA n))

end Cslib.Crypto.AIROM.SaltedDualPRF
