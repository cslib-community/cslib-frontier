/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.CoronFork
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.ZeroQuery
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SqrtExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `(P, T)`-`BF-ROM` Unforgeability Reduction for Salted Anonymous Credentials

Proves the conditional `(P, T)`-`BF-ROM` unforgeability reduction step for `SaltedAnonCred` from
the trapdoor-free Coron+Forking co-CDH target game `anonCredCoCdhGame`:

`Pr[bfromGame O (anonCredForgeExp pair g1 q) B]`
`  <= P / |Salt| + ((q + 1) * T + 1) / |F| + sqrt(((q + 1) * T + 1) * (3 * (2 * q + 1)) * eps)`

whenever `Game.succProbability (anonCredCoCdhGame pair g0 hg0 g1 q T O B) <= eps`.

This is a conditional reduction step (not a standalone computational security theorem): it takes an
explicit upper bound `eps` on the proof-built target game `anonCredCoCdhGame`, without supplying an
adversary complexity class or concrete pairing-group co-CDH hardness.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.eval_resampleSaltSlice_forgeLoop_eq`: exact salt-slice
  resampling to `memoForkProg` equivalence.
* `Cslib.Crypto.AIROM.SaltedAnonCred.eval_coCdhBody_reindex`: Coron attribute-base reindexing of
  `anonCredCoCdhGame`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.bfrom_anonCredForge_le_of_coCdh_le`: conditional `(P, T)`-
  `BF-ROM` unforgeability reduction step.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.OracleComp Cslib.Probability Cslib.ProbOracleComp

section BFROMReduction

/-- For every fixed off-slice oracle table `H0`, running the salt-slice-resampled forgery loop
has the exact same Boolean distribution as sampling `(a, sk, hIss, hIssChal, hPad)`, derandomizing
`anonCredRealLoop`, and testing acceptance of `forkingAlgorithm 0 ((q + 1) * T + 1)` on
`memoForkProg`. -/
public theorem eval_resampleSaltSlice_forgeLoop_eq {F G₀ G₁ Gₜ Salt Attr Ctx State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ProbComp.eval ((resampleSaltSlice fun a => do
        let sk ← ProbOracleComp.sample ($ᵗ (IssuerSK F))
        anonCredForgeLoop pair g₁ sk a B q [] none).run fun x => pure (H₀ x)) =
      ProbComp.eval (do
        let a ← $ᵗ Salt
        let sk ← $ᵗ (IssuerSK F)
        let hIss ← $ᵗ (Attr → NonZero G₀)
        let hIssChal ← $ᵗ (Attr → F)
        let hPad ← $ᵗ (ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
        let det ← derandomize (anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B q [] none)
        let h ← $ᵗ (Fin ((q + 1) * T + 1) → F)
        return (forkingAlgorithm 0 ((q + 1) * T + 1) (fun _ : Unit =>
          memoForkProg pair g₁ (sk.pkOf g₁) hIss det) () h).1.isSome) := by
  have hrun_eq (a : Salt) (sk : IssuerSK F) (hIss : Attr → NonZero G₀)
      (hIssChal : Attr → F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀) :
      ((PMF.uniformOfFintype (ShowCommit Attr G₀ Gₜ Ctx → F)).bind fun hFs =>
        ProbComp.eval ((anonCredForgeLoop pair g₁ sk a B q [] none).run fun x =>
          pure (splice4 a H₀ hIss hIssChal hPad hFs x))) =
      (ProbComp.eval (derandomize (anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B q []
        none))).bind fun det =>
      (PMF.uniformOfFintype (Fin ((q + 1) * T + 1) → F)).bind fun h =>
      PMF.pure (forkingAlgorithm 0 ((q + 1) * T + 1) (fun _ : Unit =>
        memoForkProg pair g₁ (sk.pkOf g₁) hIss det) () h).1.isSome := by
    simp_rw [run_forgeLoop_eq_realLoop, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_run_eq_eval_derandomize, ProbComp.eval_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun det hdet => ?_
    have hqb := isQueryBounded_of_mem_support_derandomize
      (isQueryBounded_anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad hB q [] none) hdet
    have hacc := memoFork_accept_eq pair g₁ (sk.pkOf g₁) hIss hqb
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hacc
    convert hacc
    cases ‹Option _› <;> rfl
  simp only [resampleSaltSlice, run_bind, run_sample, run_simulate_saltSlice, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun sk => ?_)
  rw [← Probability.PMF.uniformOfFintype_map_equiv splitSlice4Equiv.symm, PMF.bind_map]
  simp only [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun hIss =>
    congrArg (PMF.bind _) (funext fun hIssChal =>
    congrArg (PMF.bind _) (funext fun hPad => ?_)))
  simpa only [splice4] using hrun_eq a sk hIss hIssChal hPad

/-- Reindexing the inner body of `anonCredCoCdhGame` for a fixed off-slice oracle `H0` so that the
uniform attribute-base table `hIss : Attr -> NonZero G0` is sampled before `hIssChal`, `hPad`, and
`target`, with `rTbl = (coronHash ...).symm hIss`. -/
public theorem eval_coCdhBody_reindex {F G₀ G₁ Gₜ Salt Attr Ctx State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁) (q T : ℕ)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ProbComp.eval (anonCredCoCdhBody pair g₀ (gen_ne_zero_of_bijective hg₀) g₁ q T H₀ B) =
      ProbComp.eval (do
        let a ← $ᵗ Salt
        let sk ← $ᵗ (IssuerSK F)
        let hIss ← $ᵗ (Attr → NonZero G₀)
        let hIssChal ← $ᵗ (Attr → F)
        let hPad ← $ᵗ (ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
        let target ← $ᵗ (NonZero G₀)
        let coin ← $ᵗ (Attr → Fin (2 * q + 1))
        let rTbl := (Equiv.ofBijective _ (coronHash_bijective (q := q) hg₀ target coin)).symm hIss
        let det ← derandomize (anonCredSimLoop (q := q) g₀ (gen_ne_zero_of_bijective hg₀)
          ((sk.skX : F) • g₀) (sk.pkOf g₁) sk.skY target coin rTbl a H₀ hIssChal hPad B q [] none)
        let h ← $ᵗ (Fin ((q + 1) * T + 1) → F)
        let h' ← $ᵗ (Fin ((q + 1) * T + 1) → F)
        return simCoCdhCheck pair g₁ sk target rTbl
          (coronHash g₀ (gen_ne_zero_of_bijective hg₀) target coin rTbl) det h h') := by
  unfold anonCredCoCdhBody
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun sk => ?_))
  symm
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun hIssChal => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun hPad => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun target => ?_)
  have hre := eval_coron_reindex (q := q) hg₀ target (fun coin rTbl => do
    let det ← derandomize (anonCredSimLoop (q := q) g₀ (gen_ne_zero_of_bijective hg₀)
      ((sk.skX : F) • g₀) (sk.pkOf g₁) sk.skY target coin rTbl a H₀ hIssChal hPad B q [] none)
    let h ← $ᵗ (Fin ((q + 1) * T + 1) → F)
    let h' ← $ᵗ (Fin ((q + 1) * T + 1) → F)
    return simCoCdhCheck pair g₁ sk target rTbl
      (coronHash g₀ (gen_ne_zero_of_bijective hg₀) target coin rTbl) det h h')
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hre
  convert hre

private theorem bind_apply_toReal_le_mul {α β : Type} [Finite α] (μ : PMF α) (p q : α → PMF β)
    (b : β) {c : ℝ} (h : ∀ a, (p a b).toReal ≤ c * (q a b).toReal) :
    ((μ.bind p) b).toReal ≤ c * ((μ.bind q) b).toReal := by
  have := Fintype.ofFinite α
  rw [Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- **Conditional `(P, T)`-`BF-ROM` Unforgeability Reduction Step.** Against any `P`-bit-fixing
oracle `O` and adaptive `q`-issuance-query forger `B` making at most `T` random-oracle queries
per round, if the trapdoor-free Coron+Forking co-CDH target game succeeds with probability at most
`eps`, then `B` wins `anonCredForgeExp` with probability at most
`P / |Salt| + ((q + 1) * T + 1) / |F| + sqrt(((q + 1) * T + 1) * (3 * (2 * q + 1)) * eps)`. -/
public theorem bfrom_anonCredForge_le_of_coCdh_le {F G₀ G₁ Gₜ Salt Attr Ctx State : Type}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {P q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded T) {eps : ℝ}
    (hCoCdh : (Game.succProbability (anonCredCoCdhGame pair g₀ (gen_ne_zero_of_bijective hg₀)
      g₁ q T O B) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (anonCredForgeExp pair g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * (3 * (2 * q + 1) : ℝ) * eps) := by
  let hg₀_ne := gen_ne_zero_of_bijective hg₀
  let N : ℝ := ((q + 1) * T + 1 : ℕ)
  let prog a :=
    ProbOracleComp.sample ($ᵗ (IssuerSK F)) >>= fun sk => anonCredForgeLoop pair g₁ sk a B q [] none
  let U (α : Type) [Fintype α] [Nonempty α] := PMF.uniformOfFintype α
  let realAvg : PMF Bool := O.toPMF.bind fun H₀ => (U Salt).bind fun a =>
    (U (IssuerSK F)).bind fun sk => (U (Attr → NonZero G₀)).bind fun hIss =>
    (U (Attr → F)).bind fun hIssChal => (U (ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)).bind
    fun hPad => (ProbComp.eval (derandomize (anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B q []
      none))).bind fun det => (Forking.fork (PMF.pure ()) (forkingAlgorithm 0 ((q + 1) * T + 1)
      (fun _ : Unit => memoForkProg pair g₁ (sk.pkOf g₁) hIss det))).map Option.isSome
  have hdiff := (le_abs_self _).trans (bfrom_anonCredForge_eq_swap pair g₁ q O B ▸
    abs_evalAgainstOracle_sub_resampleSaltSlice_le O prog)
  have hfork : (Game.succProbability (evalAgainstOracle O.toPMF (resampleSaltSlice prog)) : ℝ) ≤
      N / (Fintype.card F : ℝ) + Real.sqrt (N * (realAvg true).toReal) := by
    rw [Game.coe_succProbability, evalAgainstOracle]
    simp_rw [prog, realAvg, U, N, eval_resampleSaltSlice_forgeLoop_eq pair g₁ _ hB,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have s {α : Type} := @Probability.PMF.bind_apply_toReal_le_add_sqrt α
    refine s _ _ _ _ _ (by positivity) fun H₀ _ => s _ _ _ _ _ (by positivity) fun a _ =>
      s _ _ _ _ _ (by positivity) fun sk _ => s _ _ _ _ _ (by positivity) fun hIss _ =>
      s _ _ _ _ _ (by positivity) fun hIssChal _ => s _ _ _ _ _ (by positivity) fun hPad _ =>
      s _ _ _ _ _ (by positivity) fun det _ => ?_
    simpa [Forking.accept, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind] using
      Forking.le_add_sqrt_fork (PMF.pure ()) (forkingAlgorithm 0 ((q + 1) * T + 1)
        (fun _ : Unit => memoForkProg pair g₁ (sk.pkOf g₁) hIss det))
  have hcoron : (realAvg true).toReal ≤ (3 * (2 * q + 1) : ℝ) *
      (Game.succProbability (anonCredCoCdhGame pair g₀ hg₀_ne g₁ q T O B) : ℝ) := by
    have m {α : Type} [Finite α] := @bind_apply_toReal_le_mul α Bool _
    rw [Game.coe_succProbability, anonCredCoCdhGame]
    refine m _ _ _ true fun H₀ => ?_
    simp only [eval_coCdhBody_reindex pair g₀ hg₀ g₁ q T H₀ B, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine m _ _ _ true fun a => m _ _ _ true fun sk => m _ _ _ true fun hIss =>
      m _ _ _ true fun hIC => m _ _ _ true fun hP => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (NonZero G₀)) ((ProbComp.eval _).bind _)]
    refine m _ _ _ true fun tgt => ?_
    let e (c : Attr → Fin (2 * q + 1)) := Equiv.ofBijective _ (coronHash_bijective hg₀ tgt c)
    let r c := (e c).symm hIss
    simpa only [Game.coe_succProbability, Forking.fork, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map, PMF.pure_bind, r, e] using realFork_le_avg_simCoCdh_of_coupled
        (Q := (q + 1) * T + 1) pair g₀ hg₀ g₁ hpair sk hIss tgt
        (derandomize (anonCredRealLoop sk g₁ a H₀ hIss hIC hP B q [] none))
        (fun c => derandomize (anonCredSimLoop (q := q) g₀ hg₀_ne ((sk.skX : F) • g₀) (sk.pkOf g₁)
          sk.skY tgt c (r c) a H₀ hIC hP B q [] none))
        (fun c => coupleLoop g₀ hg₀_ne sk g₁ tgt c (r c) a H₀ hIC hP B q [] none)
        (fun c => (eval_coupleLoop_fst g₀ hg₀_ne sk g₁ tgt c (r c) a H₀ hIC hP B q [] none).trans
          (congrArg (fun f => ProbComp.eval (derandomize (anonCredRealLoop sk g₁ a H₀ f hIC hP B q
            [] none))) ((e c).apply_symm_apply hIss)))
        (fun c => eval_coupleLoop_snd g₀ hg₀_ne sk g₁ tgt c (r c) a H₀ hIC hP B q [] none)
        (fun c d₁ d₂ hp => mem_support_coupleLoop_agreed g₀ hg₀_ne sk g₁ tgt c (r c) a H₀ hIC hP B
          q [] none (by simp) d₁ d₂ hp)
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hcoron.trans
    (mul_le_mul_of_nonneg_left hCoCdh (by positivity))) (Nat.cast_nonneg ((q + 1) * T + 1)))
  rw [← mul_assoc] at hsqrt
  linarith

end BFROMReduction

end Cslib.Crypto.AIROM.SaltedAnonCred
