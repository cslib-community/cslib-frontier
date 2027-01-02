/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDefs
import Mathlib.Tactic.Linarith

/-!
# Conditional `(P, T)`-`BF-ROM` DDH Invisibility / Opacity Reduction Steps

Proves the concrete `(P, T)`-`BF-ROM` conditional DDH invisibility / opacity reduction steps
against distinguishers without the confirmer secret key `skC` (with `q` adaptive signing queries
and a post-challenge stage):

* `bfrom_saltedConfirmerInvisRealIdeal_le_of_ddh_le`: conditional real-vs-random reduction step
  `Adv <= eps_ddh` given a bound on `(saltedConfirmerInvisDDHRealGame,
  saltedConfirmerInvisDDHRandGame)`.
* `bfrom_saltedConfirmerInvisLR_le_of_ddh_le`: conditional left-vs-right reduction step
  `Adv <= 2 * eps_ddh` via the triangle inequality through the ideal random-signature game.

Per `#25914`, these are conditional reduction steps rather than standalone computational DDH
security theorems, because the DDH target games carry no adversary efficiency class or reduction
efficiency witness. Unconditional `T = 0` `BF-ROM` invisibility bounds live in
`CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisZeroQuery`, and concrete `AI-ROM`,
pure-ROM (`S = 0`), and asymptotic `Negligible` lifts plus negative witnesses live in
`CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisBounds`.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisRealIdeal_le_of_ddh_le`:
  conditional `(P, T)`-`BF-ROM` real-vs-random DDH reduction step.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisLR_le_of_ddh_le`: conditional
  `(P, T)`-`BF-ROM` left-vs-right DDH reduction step.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp

section DDHBridge

variable {F G₀ G₁ Gₜ Salt M State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

private theorem eval_ddhLoop_real_eq (g₀ : G₀) (g₁ : G₁) (sel : Req → M)
    (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ∀ (rem : ℕ) (log : List M) (reply : ConfirmerInvisReply Salt G₀ State),
      ((PMF.uniformOfFintype F).bind fun r =>
        ProbComp.eval ((saltedConfirmerInvisDDHLoop g₀ g₁ sel fresh skS (skC • g₀) (r • g₀)
          ((r * skC) • g₀) a B rem log reply).run fun q => pure (H q))) =
        ProbComp.eval ((saltedConfirmerInvisRealLoop g₀ g₁ sel fresh skS skC a B rem log reply).run
          fun q => pure (H q))
  | rem, log, reply => by
    conv_lhs =>
      arg 2
      ext r
      rw [saltedConfirmerInvisDDHLoop, run_bind, ProbComp.eval_bind]
    rw [saltedConfirmerInvisRealLoop, run_bind, ProbComp.eval_bind, PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | finish b => simp [run_pure, ProbComp.eval_pure]
    | sign m st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun rSig =>
          eval_ddhLoop_real_eq g₀ g₁ sel fresh skS skC a H B rem' (m :: log) _)
    | challenge req st' =>
      by_cases hf : fresh req log = true
      · simp only [hf, ↓reduceIte, run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform, mul_smul]
      · simp [hf, run_pure, ProbComp.eval_pure]

private theorem eval_ddhLoop_rand_eq [Fintype G₀] (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁) (sel : Req → M)
    (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ∀ (rem : ℕ) (log : List M) (reply : ConfirmerInvisReply Salt G₀ State),
      ((PMF.uniformOfFintype F).bind fun r => (PMF.uniformOfFintype F).bind fun z =>
        ProbComp.eval ((saltedConfirmerInvisDDHLoop g₀ g₁ sel fresh skS (skC • g₀) (r • g₀)
          (z • g₀) a B rem log reply).run fun q => pure (H q))) =
        ProbComp.eval ((saltedConfirmerInvisIdealLoop g₀ g₁ fresh skS skC a B rem log reply).run
          fun q => pure (H q))
  | rem, log, reply => by
    conv_lhs =>
      arg 2
      ext r
      arg 2
      ext z
      rw [saltedConfirmerInvisDDHLoop, run_bind, ProbComp.eval_bind]
    conv_lhs =>
      arg 2
      ext r
      rw [PMF.bind_comm]
    rw [saltedConfirmerInvisIdealLoop, run_bind, ProbComp.eval_bind, PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun act => ?_)
    cases act with
    | finish b => simp [run_pure, ProbComp.eval_pure]
    | sign m st' =>
      cases rem with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ rem' =>
        simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        conv_lhs =>
          arg 2
          ext r
          rw [PMF.bind_comm]
        rw [PMF.bind_comm]
        exact congrArg (PMF.bind _) (funext fun rSig =>
          eval_ddhLoop_rand_eq g₀ hg₀ g₁ sel fresh skS skC a H B rem' (m :: log) _)
    | challenge req st' =>
      by_cases hf : fresh req log = true
      · simp only [hf, ↓reduceIte, run_bind, run_sample, run_query, pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        let eG : F ≃ G₀ := (Equiv.ofBijective (fun k : F => k • g₀) hg₀).trans
          (Equiv.addLeft ((skS : F) • (H (a, ConfirmerRoTag.msg (sel req))).1))
        have hmap : (PMF.uniformOfFintype F).map eG = PMF.uniformOfFintype G₀ :=
          Probability.PMF.uniformOfFintype_map_equiv eG
        rw [← hmap, PMF.bind_map]
        rfl
      · simp [hf, run_pure, ProbComp.eval_pure]

private theorem pmf_bind_pull2 {α β γ δ : Type} (μ₁ : PMF α) (μ₂ : PMF β) (ν : PMF γ)
    (k : α → β → γ → PMF δ) :
    (μ₁.bind fun x => μ₂.bind fun y => ν.bind fun z => k x y z) =
      ν.bind fun z => μ₁.bind fun x => μ₂.bind fun y => k x y z := by
  rw [show (fun x => μ₂.bind fun y => ν.bind fun z => k x y z) =
      fun x => ν.bind fun z => μ₂.bind fun y => k x y z from funext fun _ => PMF.bind_comm ..,
    PMF.bind_comm]

private theorem pmf_bind_pull3 {α β γ δ ε : Type} (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ)
    (ν : PMF δ) (k : α → β → γ → δ → PMF ε) :
    (μ₁.bind fun x => μ₂.bind fun y => μ₃.bind fun w => ν.bind fun z => k x y w z) =
      ν.bind fun z => μ₁.bind fun x => μ₂.bind fun y => μ₃.bind fun w => k x y w z := by
  rw [show (fun x => μ₂.bind fun y => μ₃.bind fun w => ν.bind fun z => k x y w z) =
      fun x => ν.bind fun z => μ₂.bind fun y => μ₃.bind fun w => k x y w z from
        funext fun _ => pmf_bind_pull2 .., PMF.bind_comm]

private theorem bfrom_invisSel_eq_ddhReal [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (sel : Req → M) (fresh : Req → List M → Bool) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    bfromGame O (saltedConfirmerInvisSelExp g₀ g₁ sel fresh q) B =
      saltedConfirmerInvisDDHRealGame g₀ g₁ sel fresh q O B := by
  unfold saltedConfirmerInvisDDHRealGame bfromGame evalAgainstOracle saltedConfirmerInvisSelExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  symm
  rw [pmf_bind_pull2]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  rw [pmf_bind_pull2]
  refine congrArg (PMF.bind _) (funext fun skS => congrArg (PMF.bind _) (funext fun skC => ?_))
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun a =>
    eval_ddhLoop_real_eq g₀ g₁ sel fresh skS skC a H B q [] .start)

private theorem bfrom_invisIdealSel_eq_ddhRand [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁) (sel : Req → M)
    (fresh : Req → List M → Bool) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    bfromGame O (saltedConfirmerInvisIdealSelExp g₀ g₁ fresh q) B =
      saltedConfirmerInvisDDHRandGame g₀ g₁ sel fresh q O B := by
  unfold saltedConfirmerInvisDDHRandGame bfromGame evalAgainstOracle
    saltedConfirmerInvisIdealSelExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  symm
  rw [pmf_bind_pull3]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  rw [pmf_bind_pull3]
  refine congrArg (PMF.bind _) (funext fun skS => congrArg (PMF.bind _) (funext fun skC => ?_))
  rw [pmf_bind_pull2]
  exact congrArg (PMF.bind _) (funext fun a =>
    eval_ddhLoop_rand_eq g₀ hg₀ g₁ sel fresh skS skC a H B q [] .start)

/-- **Conditional `(P, T)`-`BF-ROM` Real-vs-Random Invisibility Reduction Step.** Under `#25914`,
this is a conditional reduction step given a bound `eps_ddh` on the trapdoor-free DDH target games
`(saltedConfirmerInvisDDHRealGame, saltedConfirmerInvisDDHRandGame)`. -/
public theorem bfrom_saltedConfirmerInvisRealIdeal_le_of_ddh_le [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State M) {eps_ddh : ℝ}
    (hDdh : (Game.advantage
      (saltedConfirmerInvisDDHRealGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O B)
      (saltedConfirmerInvisDDHRandGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O B) : ℝ) ≤
      eps_ddh) :
    (Game.advantage (bfromGame O (saltedConfirmerInvisRealExp g₀ g₁ q) B)
      (bfromGame O (saltedConfirmerInvisIdealExp g₀ g₁ q) B) : ℝ) ≤ eps_ddh := by
  have h1 : bfromGame O (saltedConfirmerInvisRealExp g₀ g₁ q) B =
      saltedConfirmerInvisDDHRealGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O B :=
    bfrom_invisSel_eq_ddhReal g₀ g₁ id (fun m log => decide (m ∉ log)) q O B
  have h2 : bfromGame O (saltedConfirmerInvisIdealExp g₀ g₁ q) B =
      saltedConfirmerInvisDDHRandGame g₀ g₁ id (fun m log => decide (m ∉ log)) q O B :=
    bfrom_invisIdealSel_eq_ddhRand g₀ hg₀ g₁ id (fun m log => decide (m ∉ log)) q O B
  rw [h1, h2]
  exact hDdh

/-- **Conditional `(P, T)`-`BF-ROM` Left-vs-Right Invisibility Reduction Step.** Bounds the
left-vs-right distinguishing advantage by `2 * eps_ddh` via the triangle inequality through the
ideal random-signature game. Under `#25914`, this is a conditional reduction step. -/
public theorem bfrom_saltedConfirmerInvisLR_le_of_ddh_le [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M)) {eps_ddh : ℝ}
    (hDdhL : (Game.advantage
      (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.left)
        (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O B)
      (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.left)
        (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O B) : ℝ) ≤ eps_ddh)
    (hDdhR : (Game.advantage
      (saltedConfirmerInvisDDHRealGame g₀ g₁ (fun p => p.right)
        (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O B)
      (saltedConfirmerInvisDDHRandGame g₀ g₁ (fun p => p.right)
        (fun p log => decide (p.left ∉ log ∧ p.right ∉ log)) q O B) : ℝ) ≤ eps_ddh) :
    (Game.advantage (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ false q) B)
      (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ true q) B) : ℝ) ≤ 2 * eps_ddh := by
  let fresh : ConfirmerMsgPair M → List M → Bool :=
    fun p log => decide (p.left ∉ log ∧ p.right ∉ log)
  let G_id := bfromGame O (saltedConfirmerInvisIdealSelExp g₀ g₁ fresh q) B
  have htri : (Game.advantage (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ false q) B)
      (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ true q) B) : ℝ) ≤
      (Game.advantage (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ false q) B) G_id : ℝ) +
        (Game.advantage (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ true q) B) G_id : ℝ) := by
    rw [Game.advantage_comm (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ true q) B) G_id]
    exact_mod_cast Game.advantage_triangle _ G_id _
  have hside (sel : ConfirmerMsgPair M → M)
      (hDdh : (Game.advantage (saltedConfirmerInvisDDHRealGame g₀ g₁ sel fresh q O B)
        (saltedConfirmerInvisDDHRandGame g₀ g₁ sel fresh q O B) : ℝ) ≤ eps_ddh) :
      (Game.advantage (bfromGame O (saltedConfirmerInvisSelExp g₀ g₁ sel fresh q) B) G_id : ℝ) ≤
        eps_ddh := by
    dsimp only [G_id]
    rw [bfrom_invisSel_eq_ddhReal, bfrom_invisIdealSel_eq_ddhRand g₀ hg₀ g₁ sel fresh q O B]
    exact hDdh
  have hL : (Game.advantage (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ false q) B) G_id : ℝ) ≤
      eps_ddh := by
    unfold saltedConfirmerInvisLRExp
    simpa only [Bool.false_eq_true, ↓reduceIte] using hside (fun p => p.left) hDdhL
  have hR : (Game.advantage (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ true q) B) G_id : ℝ) ≤
      eps_ddh := by
    unfold saltedConfirmerInvisLRExp
    simpa only [↓reduceIte] using hside (fun p => p.right) hDdhR
  linarith

end DDHBridge

end Cslib.Crypto.AIROM.SaltedConfirmerSig
