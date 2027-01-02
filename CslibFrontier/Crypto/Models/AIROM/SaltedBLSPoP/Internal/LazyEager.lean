/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.LazyBridge
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Eager Simulation Coupling for Salted PoP-BLS

Internal helper coupling eager `compileSimWithPoP` (on `combineSimResp rSig rPop`) with the
trapdoor-free co-CDH simulation loop `saltedBLSPoPSimLoop` via `extract_cdh_of_pop_verify`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal NNReal Probability

section EagerCoupling

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Combine message-hash and PoP-hash tables into a single `SimResp` oracle table. -/
@[expose] public def combineSimResp (rSig : M → F) (rPop : G₁ → Fˣ) :
    (q : M ⊕ G₁) → SimResp F M G₁ q
  | .inl m => rSig m
  | .inr pk => rPop pk

omit [AddCommGroup G₁] [Module F G₁] in
private theorem runProgSim_eager_eq [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] {α : Type}
    (g₀ : G₀) (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀)
    (rSig : M → F) (rPop : G₁ → Fˣ) (rStar : F) (y : G₀) (idx : ℕ)
    (p : ProbOracleComp (fun _ : Salt × (M ⊕ G₁) => G₀) α) (sim : SaltedFdhSimState M) :
    (runProgSim g₀ a pk₁ H0 rStar y idx p sim).run (fun q => pure (combineSimResp rSig rPop q)) =
      (ProbOracleComp.runState p
        (saltedBLSPoPPlantOracle g₀ a pk₁ H0 rSig rPop rStar y idx)).run sim := by
  induction p using OracleComp.induction generalizing sim with
  | pure _ => rfl
  | query_bind q cont ih =>
    rcases q with n | ⟨a', m | pk⟩
    · rw [PFunctor.FreeM.bind_eq_bind, show OracleComp.query (Sum.inl n) >>= cont =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= cont by
            rw [ProbOracleComp.sample_unifFin],
        runProgSim_sample_bind]
      simp only [run_bind, run_sample, runState_bind, runState_sample]
      exact congrArg (ProbComp.unifFin n >>= ·) (funext fun u => ih u sim)
    · rw [runProgSim_bind_query, PFunctor.FreeM.bind_eq_bind, run_bind]
      change _ = (ProbOracleComp.runState
        (ProbOracleComp.query (a', Sum.inl m) >>= fun v => cont v) _).run sim
      rw [runState_bind, runState_query, StateT.run_bind]
      by_cases ha : a' = a
      · subst ha
        simp only [routeSimPop, ne_eq, not_true_eq_false, ↓reduceIte, run_bind, run_query,
          show combineSimResp rSig rPop (Sum.inl m) = rSig m from rfl, pure_bind,
          saltedBLSPoPPlantOracle, saltedFdhPlantOracle, StateT.run]
        cases hsp : sim.planted <;> split_ifs <;> simp only [run_pure, pure_bind, ih] <;> rfl
      · simp only [routeSimPop, ne_eq, ha, not_false_eq_true, ↓reduceIte,
          run_pure, pure_bind, saltedBLSPoPPlantOracle, StateT.run]
        exact ih _ sim
    · rw [runProgSim_bind_query, PFunctor.FreeM.bind_eq_bind, run_bind]
      change _ = (ProbOracleComp.runState
        (ProbOracleComp.query (a', Sum.inr pk) >>= fun v => cont v) _).run sim
      rw [runState_bind, runState_query, StateT.run_bind]
      by_cases ha : a' = a
      · subst ha
        by_cases hpk : pk = pk₁
        · subst hpk
          simp only [routeSimPop, ne_eq, not_true_eq_false, ↓reduceIte,
            run_pure, pure_bind, saltedBLSPoPPlantOracle, StateT.run]
          exact ih _ sim
        · simp only [routeSimPop, ne_eq, not_true_eq_false, hpk, ↓reduceIte,
            run_bind, run_query,
            show combineSimResp rSig rPop (Sum.inr pk) = rPop pk from rfl,
            run_pure, pure_bind, saltedBLSPoPPlantOracle, StateT.run]
          exact ih _ sim
      · simp only [routeSimPop, ne_eq, ha, not_false_eq_true, ↓reduceIte,
          run_pure, pure_bind, saltedBLSPoPPlantOracle, StateT.run]
        exact ih _ sim

private theorem checkPoPsSim_eager_eq [DecidableEq G₁] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (rSig : M → F) (rPop : G₁ → Fˣ) (y : G₀)
    (pops : G₁ → G₀) :
    ∀ pks : List G₁,
      ProbComp.eval ((checkPoPsSim pair g₁ y pops pks).run
          (fun q => pure (combineSimResp rSig rPop q))) =
        PMF.pure (pks.all fun pk => decide (pair (pops pk) g₁ = pair ((rPop pk : F) • y) pk))
  | [] => by simp [checkPoPsSim, run_pure, ProbComp.eval_pure]
  | pk :: rest => by
    have ih := checkPoPsSim_eager_eq pair g₁ rSig rPop y pops rest
    rw [checkPoPsSim, run_bind, run_query, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      List.all_cons]
    simp only [run_bind, ProbComp.eval_bind, ih, run_pure, ProbComp.eval_pure, PMF.pure_bind]
    rfl

omit [AddCommGroup G₁] [Module F G₁] in
private theorem routeSimPop_planted_val [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁]
    (g₀ : G₀) (a : Salt) (pk₁ : G₁) (H0 : Salt × (M ⊕ G₁) → G₀)
    (rSig : M → F) (rPop : G₁ → Fˣ) (rStar : F) (y : G₀) (idx : ℕ)
    (m : M) (sim' : SaltedFdhSimState M) {h sim''}
    (hh : (h, sim'') ∈ (ProbComp.eval
      ((routeSimPop g₀ a pk₁ H0 rStar y idx (a, .inl m) sim').run
        (fun q => pure (combineSimResp rSig rPop q)))).support)
    (hp : sim''.planted = some m) : h = y := by
  simp only [routeSimPop, ne_eq, not_true_eq_false, ↓reduceIte, run_bind, run_query,
    show combineSimResp rSig rPop (Sum.inl m) = rSig m from rfl, pure_bind] at hh
  cases hsp : sim'.planted with
  | some mt =>
    simp only [hsp] at hh
    split_ifs at hh hp with hs hmt <;>
      (simp only [run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
         Prod.mk.injEq] at hh
       simp_all)
  | none =>
    simp only [hsp] at hh
    split_ifs at hh hp with hs hc <;>
      (simp only [run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff,
         Prod.mk.injEq] at hh
       simp_all)

/-- Running `compileSimWithPoP` on an eager `combineSimResp` table is bounded by
`saltedBLSPoPSimLoop`. -/
public theorem compileSimWithPoP_eager_le
    [DecidableEq Salt] [DecidableEq M] [DecidableEq G₁] [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (k : ℕ) (sk : F) (a : Salt) (H0 : Salt × (M ⊕ G₁) → G₀)
    (rSig : M → F) (rPop : G₁ → Fˣ) (rStar : F) (y : G₀) (idx : ℕ)
    (B : SaltedBLSPoPOnline M G₁ Salt G₀ State) :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × G₀)) (sim : SaltedFdhSimState M),
      ProbComp.eval ((compileSimWithPoP pair g₀ g₁ k sk a H0 rStar y idx B rem log st sim).run
          (fun q => pure (combineSimResp rSig rPop q))) true ≤
        ProbComp.eval (do
          let out ← saltedBLSPoPSimLoop g₀ (sk • g₀) (sk • g₁) a H0 rSig rPop rStar y idx B
            rem st sim
          return match out with | none => false | some w => decide (w = sk • y)) true
  | rem, log, st, sim => by
    rw [compileSimWithPoP, saltedBLSPoPSimLoop, bind_assoc, run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, runProgSim_eager_eq]
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun ⟨resp, sim'⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
    cases resp with
    | forge m signers sig pops =>
      have hro : ((routeSimPop g₀ a (sk • g₁) H0 rStar y idx (a, .inl m) sim').run
          (fun q => pure (combineSimResp rSig rPop q))) =
          (saltedBLSPoPPlantOracle g₀ a (sk • g₁) H0 rSig rPop rStar y idx
            (a, .inl m)).run sim' := by
        simp only [routeSimPop, saltedBLSPoPPlantOracle, saltedFdhPlantOracle,
          ne_eq, not_true_eq_false, ↓reduceIte, run_bind, run_query, combineSimResp, pure_bind,
          StateT.run]
        cases sim'.planted <;> (dsimp only; split_ifs <;> simp [run_pure])
      dsimp only
      rw [bind_assoc]
      simp only [run_bind, ProbComp.eval_bind, PMF.bind_apply, hro]
      refine tsum_le_tsum fun ⟨h, sim''⟩ => ?_
      by_cases hp : (h, sim'') ∈ (ProbComp.eval
          ((saltedBLSPoPPlantOracle g₀ a (sk • g₁) H0 rSig rPop rStar y idx
            (a, .inl m)).run sim')).support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hbase : m ∉ log ∧ sig.salt = a ∧ sk • g₁ ∈ signers ∧ signers.Nodup ∧
            signers.length ≤ k + 1 ∧ pair sig.elem g₁ = pair h signers.sum ∧
            sim''.planted = some m
        · have hhy := routeSimPop_planted_val g₀ a (sk • g₁) H0 rSig rPop rStar y idx m sim'
            (hro ▸ hp) hbase.2.2.2.2.2.2
          rw [decide_eq_true hbase, ite_eq_left rfl, checkPoPsSim_eager_eq,
            ite_eq_left hbase.2.2.2.2.2.2]
          by_cases hpop : (signers.erase (sk • g₁)).all
              (fun pk => decide (pair (pops pk) g₁ = pair ((rPop pk : F) • y) pk)) = true
          · have hpop' := fun pk hpk => decide_eq_true_eq.mp (List.all_eq_true.mp hpop pk hpk)
            have hex := extract_cdh_of_pop_verify hpair sk y signers sig.elem rPop pops
              hbase.2.2.1 (hhy ▸ hbase.2.2.2.2.2.1) hpop'
            simp only [hex, ProbComp.eval_pure]
            rw [tsum_eq_single (some (sk • y)) (fun b hb => by simp [hb])]
            simp only [PMF.pure_apply, decide_true, ↓reduceIte, mul_one]
            split_ifs <;> norm_num
          · rw [Bool.eq_false_iff.mpr hpop]
            simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
        · simp [hbase, run_pure, ProbComp.eval_pure]
      · exact (mul_eq_zero_of_left (by simpa [PMF.mem_support_iff] using hp) _).le.trans zero_le
    | sign m st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        by_cases hpl : sim'.planted = some m
        · simp [hpl, run_pure, ProbComp.eval_pure]
        · simp only [hpl, ↓reduceIte, run_bind, run_query,
            show combineSimResp rSig rPop (Sum.inl m) = rSig m from rfl,
            ProbComp.eval_bind, ProbComp.eval_pure, pure_bind]
          simpa only [ProbComp.eval_bind, ProbComp.eval_pure] using
            compileSimWithPoP_eager_le hpair k sk a H0 rSig rPop rStar y idx B rem'
              (m :: log) (some (st', rSig m • (sk • g₀)))
              ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩

end EagerCoupling

end Cslib.Crypto.AIROM.SaltedBLSPoP
