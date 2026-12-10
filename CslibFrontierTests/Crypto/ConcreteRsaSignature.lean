/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RSASignatureConcrete
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete tests for `CslibFrontier.Crypto.Computational.RSASignatureConcrete`

Exercises unique RSA signatures (`rsaSignature_verify_unique`,
`sufCmaExperiment_rsaSignature_eq_eufCmaExperiment`), concrete and asymptotic domain-map EUF-CMA
transfer (`isPPTOn_run_rsaSignatureMapForger`,
`negligible_rsaSignatureEufCmaGame_comp_of_injective`), and non-trivial `collFin4` collisions
(`= 1 / 2`) vs. injective `injFin4` (`= 0`), keyed `2`-query multiplicative forgery refutation
multiplicative forgery refutation (`< 3 / 4` impossible), concrete `0`-query random-target inversion
matching (`3 / 11` on `toyRsa33`), strict-PPT certification via `zeroQueryTargetToRSAInverter`, and
`1`-query blinding separations (`= 1`, `32 / 33`, `5 / 6` vs. `3 / 4` refutation) on `toyRsa33` and
`toyRsa6`, with `0` exported declarations.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Tests.ConcreteRsaSignature

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private def toyRsa33 : RSADesc where
  p := 3
  q := 11
  hp := by decide
  hq := by decide
  hpq := by decide
  e := 3
  he := by decide
  d := 7
  hed := by decide

private def toyRsa6 : RSADesc where
  p := 2
  q := 3
  hp := by decide
  hq := by decide
  hpq := by decide
  e := 3
  he := by decide
  d := 1
  hed := by decide

private noncomputable def constGen33 : RSAGen := fun _ => PMF.pure toyRsa33
private def hashId : ℕ → ℕ := fun m => m
private def injFin4 : Fin 4 → ℕ := Fin.val
private def collFin4 : Fin 4 → ℕ := fun i => i.val % 2

private noncomputable def coinCollFin4Forger : ℕ → Signature.Forger RSAPublicKey (Fin 4) ℕ :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := fun _ : Fin 4 => ℕ) 0
    let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
    return (if b then 2 else 0, 0)

private def idTargetForger :
    ℕ → (pk : RSAPublicKey) → Fin pk.N → ProbOracleComp (fun _ : Fin pk.N => ℕ) ℕ :=
  fun _ _ m₀ => pure m₀.val

/-! ### 1. Unique signatures, domain-map collisions, and keyed multiplicative break -/

example :
    (∀ σ : ℕ, (rsaSignature toyRsa33 hashId).verify toyRsa33.publicKey 4 σ = true → σ = 16) ∧
    ProbComp.eval ((rsaSignature toyRsa33 hashId).sufCmaExperiment
      fun pk => rsaMultiplicativeForger pk 2 3 6) = PMF.pure true := by
  have h16 : (rsaSignature toyRsa33 hashId).verify toyRsa33.publicKey 4 16 = true := by decide
  refine ⟨fun σ hσ => rsaSignature_verify_unique toyRsa33 hashId 4 hσ h16, ?_⟩
  rw [sufCmaExperiment_rsaSignature_eq_eufCmaExperiment]
  exact eval_eufCmaExperiment_rsaMultiplicativeForger toyRsa33 hashId (by decide)
    (by decide) (by decide)

example :
    Game.succProbability (rsaDigestMapCollisionGame constGen33 hashId collFin4
      coinCollFin4Forger 0) = 1 / 2 ∧
    Game.succProbability (rsaSignatureEufCmaGame constGen33 (hashId ∘ collFin4)
      coinCollFin4Forger 0) = 1 / 2 ∧
    Game.succProbability (rsaSignatureEufCmaGame constGen33 hashId
      (fun k => rsaSignatureMapForger collFin4 (coinCollFin4Forger k)) 0) = 0 ∧
    rsaDigestMapCollisionGame constGen33 hashId injFin4 coinCollFin4Forger 0 = PMF.pure false ∧
    Game.succProbability (rsaSignatureEufCmaGame constGen33 (hashId ∘ collFin4)
      coinCollFin4Forger 0) ≤
      Game.succProbability (rsaSignatureEufCmaGame constGen33 hashId
        (fun k => rsaSignatureMapForger collFin4 (coinCollFin4Forger k)) 0) +
      Game.succProbability (rsaDigestMapCollisionGame constGen33 hashId collFin4
        coinCollFin4Forger 0) := by
  have hwin :
      rsaSignatureEufCmaGame constGen33 (hashId ∘ collFin4) coinCollFin4Forger 0 =
        PMF.uniformOfFintype Bool := by
    simp only [rsaSignatureEufCmaGame, constGen33, forgeExperiment, coinCollFin4Forger, collFin4,
      hashId, rsaSignature, toyRsa33, RSADesc.modulus, rsaEval, freshMessage,
      ProbOracleComp.runLogWith, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, ProbOracleComp.logOracle_run,
      Signer.ofSign_apply, StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine Eq.trans ?_ (PMF.map_id _)
    change PMF.map _ _ = PMF.map id _
    congr 1; funext a; cases a <;> decide
  have hlose :
      rsaSignatureEufCmaGame constGen33 hashId
        (fun k => rsaSignatureMapForger collFin4 (coinCollFin4Forger k)) 0 = PMF.pure false := by
    have hs :
        OracleComp.interpret (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
          (ProbComp.uniform Bool) =
          ProbOracleComp.sample (spec := fun _ : ℕ => ℕ) (ProbComp.uniform Bool) :=
      (OracleComp.substitute_eq_interpret _ _).symm
    simp only [rsaSignatureEufCmaGame, constGen33, forgeExperiment, rsaSignatureMapForger,
      coinCollFin4Forger, OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.interpret_query, ProbOracleComp.interpret_sample, hs,
      ProbOracleComp.runLogWith, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_map, ProbOracleComp.runState_pure,
      ProbOracleComp.logOracle_run, Signer.ofSign_apply, StateT.run_bind, StateT.run_lift,
      StateT.run_map, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_map, Function.comp_def, collFin4, hashId, rsaSignature,
      toyRsa33, RSADesc.modulus, rsaEval, freshMessage, Fin.isValue, List.nil_append, PMF.bind_bind,
      PMF.pure_bind, Prod.map_fst, Prod.map_snd, id_eq, PMF.monad_bind_eq_bind]
    refine Eq.trans ?_ (PMF.bind_const (PMF.uniformOfFintype Bool) (PMF.pure false))
    congr 1; funext a; congr 1; cases a <;> decide
  have hcoll :
      rsaDigestMapCollisionGame constGen33 hashId collFin4 coinCollFin4Forger 0 =
        PMF.uniformOfFintype Bool := by
    simp only [rsaDigestMapCollisionGame, constGen33, coinCollFin4Forger, collFin4, rsaSignature,
      toyRsa33, RSADesc.modulus, freshMessage, ProbOracleComp.runLogWith,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_pure, ProbOracleComp.logOracle_run, Signer.ofSign_apply,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine Eq.trans ?_ (PMF.map_id _)
    change PMF.map _ _ = PMF.map id _
    congr 1; funext a; cases a <;> decide
  have hhalf : Game.succProbability (PMF.uniformOfFintype Bool) = (1 / 2 : ℝ≥0) := by
    simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
  refine ⟨by rw [hcoll, hhalf], by rw [hwin, hhalf], by simp [Game.succProbability, hlose],
    rsaDigestMapCollisionGame_of_injective constGen33 hashId (f := injFin4) Fin.val_injective
      coinCollFin4Forger 0,
    succProbability_rsaSignatureEufCmaGame_comp_le_add constGen33 hashId collFin4
      coinCollFin4Forger 0⟩

example :
    ¬ Game.SuccWithin (rsaSignatureEufCmaGame constGen33 hashId)
      (fun n q A => ∀ pk : RSAPublicKey, (A n pk).IsQueryBounded q)
      (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have hH : ∀ desc ∈ (constGen33 0).support,
      hashId 6 ≡ hashId 2 * hashId 3 [MOD desc.modulus] := fun desc hdesc => by
    simp only [constGen33, PMF.support_pure, Set.mem_singleton_iff] at hdesc
    subst hdesc; decide
  exact Game.SuccWithin.not_of_lt (ε := fun _ _ => (3 / 4 : ℝ≥0)) 0 2
    (fun _ pk => rsaMultiplicativeForger pk 2 3 6)
    (fun pk => isQueryBounded_rsaMultiplicativeForger pk 2 3 6)
    (by rw [succProbability_rsaSignatureEufCmaGame_multiplicative_eq_one constGen33 hashId 0 hH
      (by decide) (by decide)]; norm_num)

example :
    IsPPTOn encUnary (encProd encNat encNat) (fun n =>
      (rsaSignatureMapForger injFin4 (coinCollFin4Forger n) toyRsa33.publicKey).run
        fun _ => pure 0) ∧
    (∀ (gen : RSAGen) (H : ℕ → ℕ),
      (∀ B : ℕ → Signature.Forger RSAPublicKey ℕ ℕ,
        IsPPTOn encUnary (encProd encNat encNat)
          (fun n => (B n toyRsa33.publicKey).run fun _ => pure 0) →
        Negligible fun n => Game.succProbability (rsaSignatureEufCmaGame gen H B n)) →
      Negligible fun n =>
        Game.succProbability (rsaSignatureEufCmaGame gen (H ∘ injFin4) coinCollFin4Forger n)) := by
  have hfin4 : ComputableInPolyTime injFin4 (Fin.valEmbedding.trans encNat) encNat :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have hmap :
      ComputableInPolyTime (fun b : Bool => (if b then (2 : Fin 4) else 0, (0 : ℕ)))
        encBool (encProd (Fin.valEmbedding.trans encNat) encNat) := by
    have hnat : ComputableInPolyTime (fun b : Bool => (if b then (2 : ℕ) else 0, (0 : ℕ)))
        encBool (encProd encNat encNat) := by
      realize_ppt
    exact hnat.of_enc_eq fun b => by cases b <;> rfl
  have hpptBool : IsPPTOn encUnary encBool fun _ : ℕ => ProbComp.uniform Bool := by realize_ppt
  have hpptCoin :
      IsPPTOn encUnary (encProd (Fin.valEmbedding.trans encNat) encNat) fun n =>
        (coinCollFin4Forger n toyRsa33.publicKey).run fun _ => pure 0 := by
    refine (hpptBool.map hmap).congr fun _ => ?_
    simp [coinCollFin4Forger, ProbComp.eval_map]
  exact ⟨isPPTOn_run_rsaSignatureMapForger hfin4 hpptCoin, fun gen H hH =>
    negligible_rsaSignatureEufCmaGame_comp_of_injective gen H Fin.val_injective hfin4
      (fun _ _ => pure 0) (fun _ => toyRsa33.publicKey) hH coinCollFin4Forger hpptCoin⟩

/-! ### 2. Random-target `RSAOneWay` reduction vs. `1`-query blinding separations -/

example :
    (zeroQueryTargetToRSAInverter idTargetForger).IsPPT ∧
    (∀ gen : RSAGen, RSAOneWay gen →
      Negligible fun n => Game.succProbability (rsaTargetEufCmaGame gen idTargetForger n)) ∧
    Game.succProbability (rsaTargetEufCmaGame constGen33 idTargetForger 0) = 3 / 11 ∧
    Game.succProbability (rsaInversionGame constGen33
      (zeroQueryTargetToRSAInverter idTargetForger) 0) = 3 / 11 ∧
    Game.succProbability (rsaTargetEufCmaGame constGen33 idTargetForger 0) ≤
      Game.succProbability (rsaInversionGame constGen33
        (zeroQueryTargetToRSAInverter idTargetForger) 0) := by
  have hpptRun : IsPPTOn encRSAInput encNat fun x =>
      (idTargetForger x.secParam x.publicKey x.challenge).run fun _ => pure 0 := by
    simpa [idTargetForger] using
      (RSAInput.computableInPolyTime_challenge_val ComputableInPolyTime.id').isPPTOn
  have hpptInv := isPPT_zeroQueryTargetToRSAInverter idTargetForger hpptRun
  have hzero : ∀ n, rsaTargetWithinQueries n 0 idTargetForger :=
    fun _ _ _ => OracleComp.IsCostBounded.pure _ 0
  have hcard :
      (Finset.univ.filter fun x : Fin (3 * 11) => x.val ^ 3 % 33 = x.val).card = 9 := by
    decide
  have hsum :
      (∑ x : Fin (3 * 11), (33 : ℝ≥0∞)⁻¹ *
          if x.val ^ 3 % 33 = x.val then 1 else 0) = (9 : ℝ≥0∞) * 33⁻¹ := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcard]
    norm_num
  have hprob (p : Game) (hp : p true = (9 : ℝ≥0∞) * 33⁻¹) :
      Game.succProbability p = 3 / 11 := by
    simp only [Game.succProbability, hp, ENNReal.toNNReal_mul, ENNReal.toNNReal_ofNat,
      ENNReal.toNNReal_inv]
    norm_num
  have htar33 :
      Game.succProbability (rsaTargetEufCmaGame constGen33 idTargetForger 0) = 3 / 11 := by
    refine hprob _ ?_
    have hmod : ∀ a : Fin (3 * 11), a.val % (3 * 11) = a.val := fun a => Nat.mod_eq_of_lt a.isLt
    simpa [rsaTargetEufCmaGame, constGen33, idTargetForger, unhashedRSASignature, rsaSignature,
      toyRsa33, RSADesc.modulus, rsaEval, freshMessage, ProbOracleComp.runLogWith,
      ProbOracleComp.runState, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, hmod,
      eq_comm] using hsum
  have hinv33 :
      Game.succProbability (rsaInversionGame constGen33
        (zeroQueryTargetToRSAInverter idTargetForger) 0) = 3 / 11 := by
    refine hprob _ ?_
    rw [rsaInversionGame_eq]
    have hmod : ∀ a : Fin (3 * 11),
        a.val ^ 3 % (3 * 11) % (3 * 11) = a.val ^ 3 % (3 * 11) :=
      fun a => Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    simpa [constGen33, zeroQueryTargetToRSAInverter, idTargetForger, toyRsa33, RSADesc.modulus,
      RSAPublicKey.eval, rsaEval, ProbOracleComp.run_pure, PMF.bind_apply,
      PMF.uniformOfFintype_apply, tsum_fintype, Fin.ext_iff, hmod] using hsum
  exact ⟨hpptInv,
    fun _ hRSA => RSAOneWay.negligible_rsaTargetEufCmaGame_of_isQueryBounded_zero hRSA
      idTargetForger hzero hpptRun,
    htar33, hinv33,
    succProbability_rsaTargetEufCmaGame_le_of_isQueryBounded_zero constGen33
      idTargetForger 0 (hzero 0)⟩

example :
    ¬ Game.SuccWithin (rsaTargetEufCmaGame constGen33) rsaTargetWithinQueries
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin (rsaTargetEufCmaGame fun _ => PMF.pure toyRsa6) rsaTargetWithinQueries
      (fun _ _ => (3 / 4 : ℝ≥0)) ∧
    Game.succProbability (rsaTargetEufCmaGame (fun _ => PMF.pure toyRsa33)
      (rsaTargetBlindForger fun pk =>
        if hN : 0 < pk.N then rsaUnitSampler pk hN else pure 0) 0) = 32 / 33 ∧
    Game.succProbability (rsaTargetEufCmaGame (fun _ => PMF.pure toyRsa6)
      (rsaTargetBlindForger fun pk =>
        if hN : 0 < pk.N then rsaUnitSampler pk hN else pure 0) 0) = 5 / 6 := by
  have h56 : 1 - (toyRsa6.modulus : ℝ≥0)⁻¹ = 5 / 6 := by
    simp only [RSADesc.modulus, toyRsa6]
    norm_cast
    exact (eq_tsub_of_add_eq (by norm_num)).symm
  have h3233 : 1 - (toyRsa33.modulus : ℝ≥0)⁻¹ = 32 / 33 := by
    simp only [RSADesc.modulus, toyRsa33]
    norm_cast
    exact (eq_tsub_of_add_eq (by norm_num)).symm
  exact ⟨Game.SuccWithin.not_of_lt (ε := fun _ _ => (1 / 2 : ℝ≥0)) 0 1
      (rsaTargetBlindForger fun pk => pure (pk.N - 1))
      (isQueryBounded_rsaTargetBlindForger _ 0)
      (by rw [succProbability_rsaTargetEufCmaGame_blindSubOne_eq_one]; norm_num),
    Game.SuccWithin.not_of_lt (ε := fun _ _ => (3 / 4 : ℝ≥0)) 0 1
      (rsaTargetBlindForger fun pk =>
        if hN : 0 < pk.N then rsaUnitSampler pk hN else pure 0)
      (isQueryBounded_rsaTargetBlindForger _ 0)
      (by rw [succProbability_rsaTargetEufCmaGame_uniformUnit_eq, h56]; norm_num),
    (succProbability_rsaTargetEufCmaGame_uniformUnit_eq toyRsa33 0).trans h3233,
    (succProbability_rsaTargetEufCmaGame_uniformUnit_eq toyRsa6 0).trans h56⟩

end Cslib.Crypto.Tests.ConcreteRsaSignature
