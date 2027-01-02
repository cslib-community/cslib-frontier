/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` Unforgeability Reduction Against a Malicious Confirmer

Proves concrete `(P, T)`-`BF-ROM` adaptive `q`-signing-query unforgeability against a malicious
confirmer (knowing `skC`) by embedding the unfixed salt's `.msg` `.1 : G0` oracle slice into
single-salt `SaltedFDH.bfrom_saltedFdh_le`:

* `bfrom_saltedConfirmerForge_zero_le`: unconditional `(P, 0)`-`BF-ROM` bound
  `P / |Salt| + 1 / |G0|` (no co-CDH term or bijectivity hypothesis).
* `bfrom_saltedConfirmerForge_le_of_cdh_le`: conditional `(P, T)`-`BF-ROM` reduction step
  `P / |Salt| + 1 / |G0| + ((q + 1) * T) * eps_cdh` assuming a bound on
  `saltedConfirmerForgeCDHGame` (per `#25914`, a conditional reduction step rather than a
  standalone computational co-CDH security theorem).

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerForge_zero_le`
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerForge_le_of_cdh_le`
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.AIROM.SaltedFDH
open scoped Probability

/-! ### BLS Keyed Permutation and Message-Slice Resampling -/

section MsgSlice

private def blsPerm {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀] (sk : Fˣ) : G₀ ≃ G₀
    where
  toFun σ := (sk : F)⁻¹ • σ
  invFun h := (sk : F) • h
  left_inv σ := by simp [← mul_smul]
  right_inv h := by simp [← mul_smul]

private theorem blsPerm_eq_iff {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    (sk : Fˣ) (σ h : G₀) : σ = (sk : F) • h ↔ blsPerm sk σ = h :=
  ⟨fun heq => by simp [blsPerm, heq, ← mul_smul], fun heq => by simp [← heq, blsPerm, ← mul_smul]⟩

private theorem pair_eq_iff_blsPerm_eq {F G₀ G₁ Gₜ : Type} [Field F] [AddCommGroup G₀]
    [Module F G₀] [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (σ h : G₀) : pair σ g₁ = pair h ((sk : F) • g₁) ↔ blsPerm sk σ = h := by
  rw [map_smul, ← LinearMap.map_smul₂, hpair.eq_iff]
  exact blsPerm_eq_iff sk σ h

private def csPlantSlice {Salt M X : Type} [DecidableEq Salt] (a : Salt) (H0 : Salt × M → X)
    (h : M → X) : Salt × M → X
  | (a', m') => if a' = a then h m' else H0 (a', m')

private theorem extend_eq_csPlantSlice {Salt M X : Type} [DecidableEq Salt] (a : Salt)
    (H0 : Salt × M → X) (h : M → X) :
    Function.extend (fun m : M => (a, m)) h H0 = csPlantSlice a H0 h := by
  funext ⟨a', m'⟩
  by_cases ha : a' = a
  · subst ha
    have hinj : Function.Injective fun m : M => (a', m) := fun _ _ hm => congrArg Prod.snd hm
    simp [csPlantSlice, hinj.extend_apply]
  · have hnot : ¬ ∃ m : M, (a, m) = (a', m') := fun ⟨_, hm⟩ => ha (congrArg Prod.fst hm).symm
    simp [csPlantSlice, ha, Function.extend_apply' _ _ _ hnot]

private def patchMsgSlice {F G₀ G₁ Gₜ Salt M : Type} [DecidableEq Salt] (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (hMsg : M → G₀) :
    ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F
  | (a', tag) =>
    if a' ≠ a then H0 (a', tag)
    else match tag with
      | .msg m => (hMsg m, (hAux (.msg m)).2)
      | .confirm inp => hAux (.confirm inp)
      | .disavow inp => hAux (.disavow inp)

private theorem sum_toReal_patchMsgSlice {F G₀ G₁ Gₜ Salt M : Type} [Fintype F] [Nonempty F]
    [Fintype G₀] [Nonempty G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ]
    [DecidableEq Gₜ] [Fintype Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (a : Salt) (ha : a ∉ O.fixed.image Prod.fst)
    (φ : (ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) → ℝ) :
    ∑ H, (O.toPMF H).toReal * φ H =
      ∑ H0, (O.toPMF H0).toReal *
        ∑ hAux, (uniformOracle (ConfirmerRoTag G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) hAux).toReal *
          ∑ hMsg, (uniformOracle M G₀ hMsg).toReal * φ (patchMsgSlice a H0 hAux hMsg) := by
  classical
  have h1 := O.toPMF_bind_bind_extend (e := fun t : ConfirmerRoTag G₀ G₁ Gₜ M => (a, t))
    (fun _ _ h => by simpa using h)
    (fun t ht => ha (Finset.mem_image.mpr ⟨(a, t), ht, rfl⟩)) PMF.pure
  simp only [PMF.bind_pure] at h1
  conv_lhs => rw [← h1]
  rw [Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun H0 _ => congrArg _ ?_
  simp_rw [Probability.PMF.sum_bind_mul,
    Probability.PMF.sum_pure_toReal_mul (Finset.mem_univ _), extend_eq_csPlantSlice]
  let swap : (ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) × (M → G₀) →
      (ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) × (M → G₀) := fun (hAux, hMsg) =>
    (fun
      | .msg m => (hMsg m, (hAux (.msg m)).2)
      | .confirm inp => hAux (.confirm inp)
      | .disavow inp => hAux (.disavow inp), fun m => (hAux (.msg m)).1)
  have hinv : Function.Involutive swap := fun (_, _) =>
    Prod.ext (funext fun tag => by cases tag <;> rfl) (funext fun _ => rfl)
  symm
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv hinv.toPerm _ (fun p =>
      (uniformOracle _ _ p.1).toReal * ((uniformOracle M G₀ p.2).toReal *
        φ (csPlantSlice a H0 p.1))) fun p => by
    simp only [Function.Involutive.coe_toPerm, swap, uniformOracle, PMF.uniformOfFintype_apply]
    congr 3
    funext ⟨a', tag⟩
    by_cases h : a' = a <;> cases tag <;> simp [csPlantSlice, patchMsgSlice, h],
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  dsimp only
  rw [← Finset.mul_sum, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private def msgRoHandler {F G₀ G₁ Gₜ Salt M : Type} [DecidableEq Salt] (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) :
    ConfirmerRoDomain Salt G₀ G₁ Gₜ M →
      ProbOracleComp (fun _ : Unit × M => G₀) (ConfirmerRoOut G₀ F) :=
  fun (a', tag) =>
    if a' ≠ a then pure (H0 (a', tag))
    else match tag with
      | .msg m => ProbOracleComp.query ((), m) >>= fun g => pure (g, (hAux (.msg m)).2)
      | .confirm inp => pure (hAux (.confirm inp))
      | .disavow inp => pure (hAux (.disavow inp))

private theorem isQueryBounded_msgRoHandler {F G₀ G₁ Gₜ Salt M : Type} [DecidableEq Salt]
    (a : Salt) (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (q : ConfirmerRoDomain Salt G₀ G₁ Gₜ M) : (msgRoHandler a H0 hAux q).IsQueryBounded 1 := by
  rcases q with ⟨a', tag⟩
  unfold msgRoHandler
  dsimp only
  split_ifs
  · exact .pure _ 1
  · cases tag with
    | msg m => exact (IsQueryBounded.query ((), m)).bind fun _ => .pure _ 0
    | _ => exact .pure _ 1

private theorem eval_run_simulate_msgRoHandler {F G₀ G₁ Gₜ Salt M α : Type} [DecidableEq Salt]
    (a : Salt) (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (hMsg : M → G₀)
    (p : ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) α) :
    ProbComp.eval ((p.simulate (msgRoHandler a H0 hAux)).run fun (_, m) => pure (hMsg m)) =
      ProbComp.eval (p.run fun q => pure (patchMsgSlice a H0 hAux hMsg q)) := by
  rw [run_simulate]
  refine congrArg ProbComp.eval (congrArg (p.run ·) (funext fun ⟨a', tag⟩ => ?_))
  unfold msgRoHandler patchMsgSlice
  dsimp only
  split_ifs
  · simp [run_pure]
  · cases tag <;> simp [run_query, run_pure]

end MsgSlice

/-! ### Zero-Loss Embedding Into `SaltedFDH` -/

section FdhBridge

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

private noncomputable def forgeRound [DecidableEq Salt] (g₁ : G₁) (skC : F) (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) (skS : Fˣ)
    (st : Option (State × ConfirmerSig Salt G₀)) :
    ProbOracleComp (fun _ : Unit × M => G₀) (SaltedFdhQuery M Unit G₀ State) :=
  (B ⟨(skS : F) • g₁, skC, a, st⟩).simulate (msgRoHandler a H0 hAux) >>= fun
    | .forge m sig => pure (.forge m ⟨(), sig.masked - skC • sig.ephem⟩)
    | .sign m st' => pure (.sign m st')

private noncomputable def forgeToFdh [DecidableEq Salt] (g₀ : G₀) (g₁ : G₁) (skC : F) (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State)
    (c : SaltedFdhChallenge Fˣ Unit G₀ State) :
    ProbOracleComp (fun _ : Unit × M => G₀) (SaltedFdhQuery M Unit G₀ State) :=
  match c.reply with
  | none => forgeRound g₁ skC a H0 hAux B c.pk none
  | some (st', sig) => do
    let rSig ← ProbOracleComp.sample ($ᵗ F)
    let csig : ConfirmerSig Salt G₀ := ⟨a, rSig • g₀, sig.preimage + rSig • (skC • g₀)⟩
    forgeRound g₁ skC a H0 hAux B c.pk (some (st', csig))

private theorem isQueryBounded_forgeToFdh [DecidableEq Salt] {T : ℕ} (g₀ : G₀) (g₁ : G₁)
    (skC : F) (a : Salt) (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    {B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : SaltedFdhChallenge Fˣ Unit G₀ State) :
    (forgeToFdh g₀ g₁ skC a H0 hAux B c).IsQueryBounded T := by
  have hround (st) : (forgeRound g₁ skC a H0 hAux B c.pk st).IsQueryBounded T :=
    (((hB _).simulate (isQueryBounded_msgRoHandler a H0 hAux)).bind (m := 0) fun
      | .forge m sig => .pure (SaltedFdhQuery.forge m ⟨(), sig.masked - skC • sig.ephem⟩) 0
      | .sign m st' => .pure (SaltedFdhQuery.sign m st') 0).mono (Nat.add_zero T).le
  cases h : c.reply with
  | none => simpa [forgeToFdh, h] using hround none
  | some _ =>
    simpa [forgeToFdh, h] using ((IsQueryBounded.sample ($ᵗ F)).bind fun _ => hround _).mono
      (Nat.zero_add T).le

private theorem prob_forgeLoop_le_fdhLoop [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₀] [DecidableEq Gₜ] (g₀ : G₀)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (skS : Fˣ) (skC : F) (a : Salt) (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (hMsg : M → G₀)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × ConfirmerSig Salt G₀)),
      Pr[(saltedConfirmerForgeLoop g₀ pair g₁ skS skC a B rem log st).run
          fun q => pure (patchMsgSlice a H0 hAux hMsg q)] ≤
        Pr[(forgeRound g₁ skC a H0 hAux B skS st >>= fun
          | .forge m sig => ProbOracleComp.query ((), m) >>= fun y =>
              pure (decide (m ∉ log ∧ sig.salt = () ∧ blsPerm skS sig.preimage = y))
          | .sign m st' => match rem with
            | 0 => pure false
            | rem' + 1 => ProbOracleComp.query ((), m) >>= fun y =>
                saltedFdhLoop blsPerm skS () (forgeToFdh g₀ g₁ skC a H0 hAux B) rem' (m :: log)
                  (some (st', ⟨(), (blsPerm skS).symm y⟩))).run fun (_, m) => pure (hMsg m)]
  | rem, log, st => by
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [saltedConfirmerForgeLoop, forgeRound, bind_assoc, run_bind, run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, eval_run_simulate_msgRoHandler, PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun resp => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge m sig =>
      simp only [pure_bind, run_bind, run_query, run_pure, ProbComp.eval_pure, patchMsgSlice,
        ne_eq, not_true_eq_false, ↓reduceIte, pair_eq_iff_blsPerm_eq hpair skS]
      by_cases hwin : m ∉ log ∧ sig.salt = a ∧ blsPerm skS (sig.masked - skC • sig.ephem) = hMsg m
      · obtain ⟨hfresh, hsalt, hperm⟩ := hwin
        rw [decide_eq_true ⟨hfresh, hsalt, hperm⟩, decide_eq_true ⟨hfresh, trivial, hperm⟩]
      · simp [decide_eq_false hwin]
    | sign m st' =>
      cases rem with
      | zero => simp [pure_bind, run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [pure_bind, run_bind, run_sample, run_query, patchMsgSlice, ne_eq,
          not_true_eq_false, ↓reduceIte, blsPerm, Equiv.coe_fn_symm_mk]
        rw [saltedFdhLoop, forgeToFdh]
        dsimp only
        rw [bind_assoc, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_bind,
          PMF.bind_apply, PMF.bind_apply]
        refine tsum_le_tsum fun rSig => mul_le_mul_of_nonneg_left ?_ zero_le
        have hle := (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          (prob_forgeLoop_le_fdhLoop g₀ hpair skS skC a H0 hAux hMsg B rem' (m :: log)
            (some (st', ⟨a, rSig • g₀, (skS : F) • hMsg m + rSig • (skC • g₀)⟩)))
        refine hle.trans_eq (congrArg (fun ν : PMF Bool => ν true) (congrArg ProbComp.eval
          (congrArg (ProbOracleComp.run · _) (congrArg (_ >>= ·) (funext fun
            | .forge _ _ => rfl
            | .sign _ _ => by cases rem' <;> rfl)))))

private theorem good_salt_forge_fdh_le [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {q T : ℕ} (g₀ : G₀) {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (skC : F) (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    {B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State} (hB : ∀ c, (B c).IsQueryBounded T) :
    let O0 : BitFixingOracle (Unit × M) G₀ 0 := ⟨∅, le_rfl, fun _ => (0 : G₀)⟩
    ∑ hMsg : M → G₀, (uniformOracle M G₀ hMsg).toReal * ((Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
        Pr[(saltedConfirmerForgeLoop g₀ pair g₁ skS skC a B q [] none).run
          fun q => pure (patchMsgSlice a H0 hAux hMsg q)]) ≤
      1 / (Fintype.card G₀ : ℝ) + (((q + 1) * T : ℕ) : ℝ) *
        (Game.succProbability (saltedFdhTargetInvertGame (fun s => blsPerm s) q T O0
          (forgeToFdh g₀ g₁ skC a H0 hAux B)) : ℝ) := by
  intro O0
  let eU : (M → G₀) ≃ (Unit × M → G₀) := Equiv.arrowCongr (Equiv.punitProd M).symm (Equiv.refl G₀)
  have hle : ∑ hMsg : M → G₀, (uniformOracle M G₀ hMsg).toReal * ((Fintype.card Fˣ : ℝ)⁻¹ *
        ∑ skS : Fˣ, Pr[(saltedConfirmerForgeLoop g₀ pair g₁ skS skC a B q [] none).run
          fun q => pure (patchMsgSlice a H0 hAux hMsg q)]) ≤
      (Game.succProbability (bfromGame O0 (saltedFdhExp blsPerm q)
        (forgeToFdh g₀ g₁ skC a H0 hAux B)) : ℝ) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      BitFixingOracle.toPMF_empty_eq_uniformOracle]
    simp_rw [saltedFdhExp, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unit, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
    rw [← Fintype.sum_equiv eU (fun hMsg => (uniformOracle M G₀ hMsg).toReal *
      ((Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
        Pr[(saltedFdhLoop blsPerm skS () (forgeToFdh g₀ g₁ skC a H0 hAux B) q [] none).run
          fun (_, m) => pure (hMsg m)])) (fun H => (uniformOracle (Unit × M) G₀ H).toReal *
      ((Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
        Pr[(saltedFdhLoop blsPerm skS () (forgeToFdh g₀ g₁ skC a H0 hAux B) q [] none).run
          fun q => pure (H q)])) fun hMsg => by
            simp only [uniformOracle, PMF.uniformOfFintype_apply, Fintype.card_congr eU.symm]
            rfl]
    refine Finset.sum_le_sum fun hMsg _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun skS _ => (prob_forgeLoop_le_fdhLoop g₀ hpair skS skC a H0 hAux hMsg B
        q [] none).trans_eq (by
          rw [saltedFdhLoop, forgeToFdh]
          dsimp only
          congr 4
          exact congrArg (_ >>= ·) (funext fun
            | .forge _ _ => rfl
            | .sign _ _ => by cases q <;> rfl))) (by positivity)) ENNReal.toReal_nonneg
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    hle.trans (bfrom_saltedFdh_le blsPerm O0 (forgeToFdh g₀ g₁ skC a H0 hAux B)
      (isQueryBounded_forgeToFdh g₀ g₁ skC a H0 hAux hB))

private noncomputable def forgeSaltProb [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) (a : Salt) : ℝ :=
  (Fintype.card F : ℝ)⁻¹ * ∑ skC : F, ∑ H, (O.toPMF H).toReal *
    ((Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ,
      Pr[(saltedConfirmerForgeLoop g₀ pair g₁ skS skC a B q [] none).run fun q => pure (H q)])

private theorem bfrom_forge_eq_avg [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P q : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    (Game.succProbability (bfromGame O (saltedConfirmerForgeExp g₀ pair g₁ q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, forgeSaltProb g₀ pair g₁ q O B a := by
  simp only [forgeSaltProb, Game.coe_succProbability, bfromGame, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal]
  simp_rw [saltedConfirmerForgeExp, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun skS _ => Finset.sum_comm.trans
    ((Finset.sum_congr rfl fun skC _ => Finset.sum_comm).trans Finset.sum_comm)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun skC _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun skS _ => ?_))
  ring

private theorem sum_pmf_toReal_le {α : Type} [Fintype α] (μ : PMF α) {c : ℝ} {f : α → ℝ}
    (hf : ∀ x, f x ≤ c) : ∑ x, (μ x).toReal * f x ≤ c :=
  (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

private theorem avg_le_const {α : Type} [Fintype α] [Nonempty α] {c : ℝ} {f : α → ℝ}
    (hf : ∀ x, f x ≤ c) : (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x ≤ c := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := α)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hf x) (by positivity)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne,
      one_mul])

private theorem bfrom_forge_salt_split [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P q : ℕ}
    (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) (extra : Salt → ℝ)
    (hextra_nn : ∀ a, 0 ≤ extra a)
    (hgood : ∀ a, a ∉ O.fixed.image Prod.fst →
      forgeSaltProb g₀ pair g₁ q O B a ≤ 1 / (Fintype.card G₀ : ℝ) + extra a) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, forgeSaltProb g₀ pair g₁ q O B a ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) +
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, extra a := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  have hsalt (a : Salt) : forgeSaltProb g₀ pair g₁ q O B a ≤
      (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card G₀ : ℝ) + extra a := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have h1 : forgeSaltProb g₀ pair g₁ q O B a ≤ 1 :=
        avg_le_const fun _ => sum_pmf_toReal_le _ fun _ =>
          avg_le_const fun _ => Probability.PMF.toReal_apply_le_one _ _
      linarith [hextra_nn a, show (0 : ℝ) ≤ 1 / (Fintype.card G₀ : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      exact hgood a ha
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hsalt a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul]
  gcongr

end FdhBridge

/-! ### Co-CDH Target-Game Equivalence and Main `BF-ROM` Theorems -/

section TargetEquiv

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [AddCommGroup G₀] [Module F G₀] [AddCommGroup G₁] [Module F G₁]

private noncomputable def scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (skS : Fˣ) : (M → F) ≃ (M → G₀) :=
  Equiv.arrowCongr (Equiv.refl M) ((Equiv.ofBijective (fun k : F => k • g₀) hg₀).trans
    (blsPerm skS).symm)

private theorem scalarTableEquiv_apply (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (skS : Fˣ) (r : M → F) (m : M) :
    scalarTableEquiv g₀ hg₀ skS r m = r m • ((skS : F) • g₀) := by
  rw [scalarTableEquiv, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, Function.comp_apply, id_eq, Equiv.trans_apply, Equiv.ofBijective_apply,
    blsPerm, Equiv.coe_fn_symm_mk, ← mul_smul, mul_comm, mul_smul]

private theorem blsPerm_scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (skS : Fˣ) (r : M → F) (m : M) :
    blsPerm skS (scalarTableEquiv g₀ hg₀ skS r m) = r m • g₀ := by
  rw [scalarTableEquiv_apply, blsPerm, Equiv.coe_fn_mk, ← mul_smul, ← mul_smul,
    mul_assoc, mul_comm (r m), ← mul_assoc, inv_mul_cancel₀ skS.ne_zero, one_mul]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runState_simulate_msgRoHandler {α : Type} [DecidableEq Salt] [DecidableEq M]
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (skS : Fˣ) (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (H_u : Unit × M → G₀) (r : M → F)
    (y : G₀) (idx : ℕ)
    (p : ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) α) :
    ∀ sim : SaltedFdhSimState M,
      (ProbOracleComp.runState (p.simulate (msgRoHandler a H0 hAux))
          (saltedFdhPlantOracle (fun s => blsPerm s) skS () H_u (scalarTableEquiv g₀ hg₀ skS r) y
            idx)).run sim =
        (ProbOracleComp.runState p (saltedConfirmerPlantOracle g₀ a H0 hAux r y idx)).run sim := by
  induction p with
  | pure _ => exact fun _ => rfl
  | liftBind q cont ih =>
    intro sim
    cases q with
    | inl m => exact congrArg (ProbComp.unifFin m >>= ·) (funext fun c => ih c sim)
    | inr d =>
      rcases d with ⟨a', tag⟩
      change ((ProbOracleComp.runState (msgRoHandler a H0 hAux (a', tag) >>= fun x =>
          ProbOracleComp.simulate (msgRoHandler a H0 hAux) (cont x)) _).run sim) =
        ((saltedConfirmerPlantOracle g₀ a H0 hAux r y idx (a', tag)).run sim) >>= fun z =>
          (ProbOracleComp.runState (cont z.1) _).run z.2
      rw [runState_bind, StateT.run_bind]
      refine congrArg (· >>= _) ?_ |>.trans (congrArg (_ >>= ·) (funext fun z => ih z.1 z.2))
      unfold msgRoHandler saltedConfirmerPlantOracle
      dsimp only
      conv_rhs => dsimp only [StateT.run]
      by_cases ha : a' ≠ a
      · rw [ite_eq_left ha, ite_eq_left ha, runState_pure, StateT.run_pure]
      · rw [ite_eq_right ha, ite_eq_right ha]
        cases tag with
        | confirm _ | disavow _ => rw [runState_pure, StateT.run_pure]
        | msg m =>
          simp only [runState_bind, runState_query, runState_pure, StateT.run_bind, StateT.run_pure]
          dsimp only [StateT.run, saltedFdhPlantOracle]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, blsPerm_scalarTableEquiv g₀ hg₀ skS]
          cases sim.planted with
          | some _ => by_cases hm : m ∈ sim.seen <;> simp [hm]
          | none =>
            by_cases hm : m ∈ sim.seen <;> by_cases hc : sim.roCount = idx <;> simp [hm, hc]

private theorem eval_cdhLoop_eq_fdhSim [Fintype F] [DecidableEq G₀] [DecidableEq Salt]
    [DecidableEq M] (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁) (skS : Fˣ)
    (skC : F) (a : Salt) (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (hAux : ConfirmerRoTag G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F) (H_u : Unit × M → G₀) (r : M → F)
    (y : G₀) (idx : ℕ) (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    ∀ (rem : ℕ) (st : Option (State × ConfirmerSig Salt G₀)) (sim : SaltedFdhSimState M),
      ProbComp.eval (saltedConfirmerForgeCDHLoop g₀ ((skS : F) • g₀) ((skS : F) • g₁) skC a H0
          hAux r y idx B rem st sim >>= fun out => pure (decide (out = some ((skS : F) • y)))) =
        ProbComp.eval ((ProbOracleComp.runState (forgeRound g₁ skC a H0 hAux B skS st)
          (saltedFdhPlantOracle (fun s => blsPerm s) skS () H_u (scalarTableEquiv g₀ hg₀ skS r) y
            idx)).run sim >>= fun (resp, sim') => match resp with
          | .forge _ sig => pure (decide (blsPerm skS sig.preimage = y))
          | .sign m st' => match rem with
            | 0 => pure false
            | rem' + 1 => saltedFdhSimLoop (fun s => blsPerm s) skS () H_u
                (scalarTableEquiv g₀ hg₀ skS r) y idx (forgeToFdh g₀ g₁ skC a H0 hAux B) rem'
                (some (st', ⟨(), scalarTableEquiv g₀ hg₀ skS r m⟩))
                ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩)
  | rem, st, sim => by
    rw [saltedConfirmerForgeCDHLoop, forgeRound, runState_bind, StateT.run_bind, bind_assoc,
      bind_assoc, runState_simulate_msgRoHandler g₀ hg₀ skS, ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨resp, sim'⟩ => ?_)
    cases resp with
    | forge m sig =>
      simp only [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure, Option.some.injEq,
        decide_eq_decide.mpr (blsPerm_eq_iff skS (sig.masked - skC • sig.ephem) y)]
    | sign m st' =>
      cases rem with
      | zero => simp [runState_pure, StateT.run_pure, pure_bind, ProbComp.eval_pure]
      | succ rem' =>
        simp only [runState_pure, StateT.run_pure, pure_bind]
        rw [saltedFdhSimLoop, forgeToFdh]
        dsimp only
        rw [runState_bind, runState_sample, StateT.run_bind, StateT.run_lift, bind_assoc,
          bind_assoc, bind_assoc, scalarTableEquiv_apply g₀ hg₀ skS]
        simp only [pure_bind]
        rw [ProbComp.eval_bind, ProbComp.eval_bind]
        refine congrArg (PMF.bind _) (funext fun rSig =>
          (eval_cdhLoop_eq_fdhSim g₀ hg₀ g₁ skS skC a H0 hAux H_u r y idx B rem'
            (some (st', ⟨a, rSig • g₀, r m • ((skS : F) • g₀) + rSig • (skC • g₀)⟩))
            ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩).trans ?_)
        congr 2
        exact funext fun
          | (SaltedFdhQuery.forge _ _, _) => rfl
          | (SaltedFdhQuery.sign _ _, _) => by cases rem' <;> rfl

end TargetEquiv

section MainBFROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

private theorem sum_pmf_toReal_add_mul {α : Type} [Fintype α] (μ : PMF α) (c k : ℝ) (f : α → ℝ) :
    ∑ x, (μ x).toReal * (c + k * f x) = c + k * ∑ x, (μ x).toReal * f x := by
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
    ← mul_assoc, mul_comm _ k, mul_assoc, ← Finset.mul_sum]

private theorem pmf_bind_pull3 {α β γ δ : Type} (μ₁ : PMF α) (μ₂ : PMF β) (ν : PMF γ)
    (k : α → β → γ → PMF δ) :
    (μ₁.bind fun x => μ₂.bind fun y => ν.bind fun z => k x y z) =
      ν.bind fun z => μ₁.bind fun x => μ₂.bind fun y => k x y z := by
  rw [show (fun x => μ₂.bind fun y => ν.bind fun z => k x y z) =
      fun x => ν.bind fun z => μ₂.bind fun y => k x y z from funext fun _ => PMF.bind_comm ..,
    PMF.bind_comm]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem avg_fdhTarget_eq_cdhGame {P q T : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) :
    let O0 : BitFixingOracle (Unit × M) G₀ 0 := ⟨∅, le_rfl, fun _ => (0 : G₀)⟩
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card F : ℝ)⁻¹ * ∑ skC : F,
        ∑ H0, (O.toPMF H0).toReal *
          ∑ hAux, (uniformOracle (ConfirmerRoTag G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) hAux).toReal *
            (Game.succProbability (saltedFdhTargetInvertGame (fun s => blsPerm s) q T O0
              (forgeToFdh g₀ g₁ skC a H0 hAux B)) : ℝ) =
      (Game.succProbability (saltedConfirmerForgeCDHGame g₀ g₁ q T O B) : ℝ) := by
  intro O0
  by_cases hQ : 0 < (q + 1) * T
  · have : Nonempty (Fin ((q + 1) * T)) := ⟨⟨0, hQ⟩⟩
    have hpt (a skC H0 hAux) :
        saltedFdhTargetInvertGame (fun s => blsPerm s) q T O0 (forgeToFdh g₀ g₁ skC a H0 hAux B) =
          (PMF.uniformOfFintype Fˣ).bind fun skS => (PMF.uniformOfFintype G₀).bind fun y =>
            (uniformOracle M F).bind fun r => (PMF.uniformOfFintype (Fin ((q + 1) * T))).bind
              fun idx => ProbComp.eval (saltedConfirmerForgeCDHLoop g₀ ((skS : F) • g₀)
                ((skS : F) • g₁) skC a H0 hAux r y idx.val B q none ⟨[], 0, none⟩ >>=
                fun out => pure (decide (out = some ((skS : F) • y)))) := by
      rw [saltedFdhTargetInvertGame, dite_eq_left hQ]
      refine congrArg (PMF.bind _) (funext fun skS => congrArg (PMF.bind _) (funext fun y =>
        (congrArg (PMF.bind _) (funext fun () => (congrArg (PMF.bind _) (funext fun H_u => by
          rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv
            (scalarTableEquiv g₀ hg₀ skS), PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun r =>
            congrArg (PMF.bind _) (funext fun idx => ?_))
          rw [eval_cdhLoop_eq_fdhSim g₀ hg₀ g₁ skS skC a H0 hAux H_u r y idx.val B q none
            ⟨[], 0, none⟩, saltedFdhSimLoop, forgeToFdh]
          congr 2
          exact funext fun
            | (SaltedFdhQuery.forge _ _, _) => rfl
            | (SaltedFdhQuery.sign _ _, _) => by cases q <;> rfl)).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _)))
    rw [show saltedConfirmerForgeCDHGame g₀ g₁ q T O B = (PMF.uniformOfFintype Salt).bind fun a =>
          (PMF.uniformOfFintype F).bind fun skC => O.toPMF.bind fun H0 => (uniformOracle _ _).bind
            fun hAux => saltedFdhTargetInvertGame (fun s => blsPerm s) q T O0
              (forgeToFdh g₀ g₁ skC a H0 hAux B) by
      rw [saltedConfirmerForgeCDHGame, dite_eq_left hQ]
      simp_rw [hpt]
      rw [show (fun skS : Fˣ => (PMF.uniformOfFintype G₀).bind fun y =>
            (PMF.uniformOfFintype F).bind fun skC => _) =
          (fun skS : Fˣ => (PMF.uniformOfFintype G₀).bind fun y =>
            (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype F).bind fun skC => _)
          from funext fun _ => congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..),
        pmf_bind_pull3]
      exact congrArg (PMF.bind _) (funext fun _ => (pmf_bind_pull3 ..).trans
        (congrArg (PMF.bind _) (funext fun _ => (pmf_bind_pull3 ..).trans
          (congrArg (PMF.bind _) (funext fun _ => pmf_bind_pull3 ..))))),
      Game.coe_succProbability]
    simp_rw [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
      ← Finset.mul_sum, Game.coe_succProbability]
  · simp [saltedFdhTargetInvertGame, saltedConfirmerForgeCDHGame, hQ, Game.succProbability]

/-- **Unconditional Zero-Query (`T = 0`) `BF-ROM` Unforgeability.** Against any `P`-bit-fixing
oracle `O`, any `0`-RO-query adaptive `q`-signing-query malicious confirmer forges with probability
at most `P / |Salt| + 1 / |G0|` (no co-CDH term or generator-bijectivity hypothesis). -/
public theorem bfrom_saltedConfirmerForge_zero_le {P q : ℕ} (g₀ : G₀)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedConfirmerForgeExp g₀ pair g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) := by
  rw [bfrom_forge_eq_avg]
  refine (bfrom_forge_salt_split g₀ pair g₁ O B (fun _ => 0) (fun _ => le_rfl) fun a ha => ?_).trans
    (by simp)
  rw [add_zero]
  refine avg_le_const fun skC => ?_
  rw [sum_toReal_patchMsgSlice O a ha]
  exact sum_pmf_toReal_le _ fun H0 => sum_pmf_toReal_le _ fun hAux => by
    simpa only [mul_zero, Nat.cast_zero, zero_mul, add_zero] using
      good_salt_forge_fdh_le g₀ hpair skC a H0 hAux hB

/-- **Conditional `(P, T)`-`BF-ROM` Malicious-Confirmer Unforgeability Reduction Step.** Given a
bound `eps_cdh` on `saltedConfirmerForgeCDHGame`, any adaptive `q`-signing-query malicious
confirmer making at most `T` RO queries per round forges with probability at most
`P / |Salt| + 1 / |G0| + ((q + 1) * T) * eps_cdh`. Under `#25914`, this is a conditional reduction
step rather than a standalone computational co-CDH security theorem. -/
public theorem bfrom_saltedConfirmerForge_le_of_cdh_le {P q T : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerForgeOnline F G₀ G₁ Gₜ Salt M State) (hB : ∀ c, (B c).IsQueryBounded T)
    {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedConfirmerForgeCDHGame g₀ g₁ q T O B) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (bfromGame O (saltedConfirmerForgeExp g₀ pair g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) * eps_cdh := by
  let O0 : BitFixingOracle (Unit × M) G₀ 0 := ⟨∅, le_rfl, fun _ => (0 : G₀)⟩
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  let cdhAt (a : Salt) : ℝ := (Fintype.card F : ℝ)⁻¹ * ∑ skC : F, ∑ H0, (O.toPMF H0).toReal *
    ∑ hAux, (uniformOracle (ConfirmerRoTag G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) hAux).toReal *
      (Game.succProbability (saltedFdhTargetInvertGame (fun s => blsPerm s) q T O0
        (forgeToFdh g₀ g₁ skC a H0 hAux B)) : ℝ)
  rw [bfrom_forge_eq_avg]
  refine (bfrom_forge_salt_split g₀ pair g₁ O B (fun a => (((q + 1) * T : ℕ) : ℝ) * cdhAt a)
    (fun _ => by positivity) fun a ha => ?_).trans ?_
  · rw [show 1 / (Fintype.card G₀ : ℝ) + (((q + 1) * T : ℕ) : ℝ) * cdhAt a =
        (Fintype.card F : ℝ)⁻¹ * ∑ skC : F, ∑ H0, (O.toPMF H0).toReal *
          ∑ hAux, (uniformOracle _ _ hAux).toReal * (1 / (Fintype.card G₀ : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * (Game.succProbability (saltedFdhTargetInvertGame
              (fun s => blsPerm s) q T O0 (forgeToFdh g₀ g₁ skC a H0 hAux B)) : ℝ)) by
      simp_rw [sum_pmf_toReal_add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hFne, one_mul, ← Finset.mul_sum]
      dsimp only [cdhAt]
      ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skC _ => ?_) (by positivity)
    rw [sum_toReal_patchMsgSlice O a ha]
    exact Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun hAux _ =>
      mul_le_mul_of_nonneg_left (good_salt_forge_fdh_le g₀ hpair skC a H0 hAux hB)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · rw [← Finset.mul_sum, mul_left_comm, avg_fdhTarget_eq_cdhGame g₀ hg₀ g₁ O B]
    gcongr

end MainBFROM

end Cslib.Crypto.AIROM.SaltedConfirmerSig
