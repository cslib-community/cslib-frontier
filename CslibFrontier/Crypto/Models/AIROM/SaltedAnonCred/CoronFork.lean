/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Coupling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.Positivity

/-!
# Coron+Forking Target Game, Deterministic Transfer, and Coupled Extraction

Defines the trapdoor-free Coron+Forking co-CDH target game `anonCredCoCdhGame`, proves the
deterministic transfer from good real forks to co-CDH extraction (`coCdhWin_of_goodForkBool`), the
good-coin counting lower bound (`goodForkBool_card_ge`), the coupled Coron-Forking transfer
(`realFork_le_goodForkBool`, `realFork_le_avg_simCoCdh_of_coupled`), the constant-forger zero lemma,
and a closed `ZMod 3` satisfiability witness for `anonCredCoCdhGame`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.extractSimFork`: co-CDH extractor from a simulated fork.
* `Cslib.Crypto.AIROM.SaltedAnonCred.simCoCdhCheck`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.goodForkBool`: deterministic fork-check predicates.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredCoCdhGame`: trapdoor-free Coron+Forking co-CDH game.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.coCdhWin_of_goodForkBool`: deterministic soundness transfer.
* `Cslib.Crypto.AIROM.SaltedAnonCred.goodForkBool_card_ge`: Coron good-coin counting bound.
* `Cslib.Crypto.AIROM.SaltedAnonCred.realFork_le_goodForkBool`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.realFork_le_avg_simCoCdh_of_coupled`: coupled transfer bounds.
* `Cslib.Crypto.AIROM.SaltedAnonCred.succProbability_anonCredCoCdhGame_const_eq_zero`: constant
  forgers have exact probability `0` in `anonCredCoCdhGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.OracleComp Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

/-! ### Trapdoor-Free Co-CDH Target Game and Deterministic Predicates -/

/-- Extract a co-CDH solution `skX * target.val` from a successful fork of `anonCredSimLoop`,
using only `skY`, `target`, and `rTbl` (never `skX`). -/
@[expose] public def extractSimFork {F G₀ Gₜ Attr Ctx : Type} [Field F] [AddCommGroup G₀]
    [Module F G₀] {Q : ℕ} (skY : F) (target : NonZero G₀) (rTbl : Attr → Fˣ)
    (forkRes : Option (Fin Q ×
      ((Option ℕ × Option (ForkOutcome Attr Ctx G₀ Gₜ F)) × List (ShowCommit Attr G₀ Gₜ Ctx)) ×
      ((Option ℕ × Option (ForkOutcome Attr Ctx G₀ Gₜ F)) × List (ShowCommit Attr G₀ Gₜ Ctx)))) :
    Option G₀ :=
  match forkRes with
  | none => none
  | some (_, run₁, run₂) =>
    match forkOutcomeOf run₁, forkOutcomeOf run₂ with
    | some o₁, some o₂ =>
      let h := (rTbl o₁.attr : F) • target.val
      let w := anonCredExtractCoCDH skY h o₁.proof o₂.proof o₁.chal o₂.chal
      some (((rTbl o₁.attr)⁻¹ : Fˣ) • w)
    | _, _ => none

/-- Deterministic check that `extractSimFork` on a simulated fork recovers `sk.skX * target.val`. -/
@[expose] public def simCoCdhCheck {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx] {Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (target : NonZero G₀) (rTbl : Attr → Fˣ) (hIss : Attr → NonZero G₀)
    (det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))) (h h' : Fin Q → F) : Bool :=
  match extractSimFork sk.skY target rTbl
    (Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
      memoForkProg pair g₁ (sk.pkOf g₁) hIss det)) () h h') with
  | some w => decide (w = (sk.skX : F) • target.val)
  | none => false

/-- Deterministic check that `Forking.onTapes` forks on `det` with a good Coron coin assignment
(`coin o1.attr = 0` and `coin x != 0` on all logged attributes from both runs). -/
@[expose] public def goodForkBool {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx] {q Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (hIss : Attr → NonZero G₀) (coin : Attr → Fin (2 * q + 1))
    (det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))) (h h' : Fin Q → F) : Bool :=
  match Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
      memoForkProg pair g₁ pk hIss det)) () h h' with
  | none => false
  | some (_, run₁, run₂) =>
    match forkOutcomeOf run₁, forkOutcomeOf run₂ with
    | some o₁, some o₂ => decide (coin o₁.attr = 0 ∧ ∀ x ∈ o₁.log ++ o₂.log, coin x ≠ 0)
    | _, _ => false

/-- Inner `ProbComp Bool` body of `anonCredCoCdhGame` for a fixed off-slice oracle table `H0`. -/
@[expose] public noncomputable def anonCredCoCdhBody
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (hg₀ : g₀ ≠ 0) (g₁ : G₁) (q T : ℕ)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) : ProbComp Bool := do
  let a ← $ᵗ Salt
  let sk ← $ᵗ (IssuerSK F)
  let hIssChal ← $ᵗ (Attr → F)
  let hPad ← $ᵗ (ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
  let target ← $ᵗ (NonZero G₀)
  let coin ← $ᵗ (Attr → Fin (2 * q + 1))
  let rTbl ← $ᵗ (Attr → Fˣ)
  let hIss := coronHash g₀ hg₀ target coin rTbl
  let det ← derandomize (anonCredSimLoop (q := q) g₀ hg₀ ((sk.skX : F) • g₀)
    (sk.pkOf g₁) sk.skY target coin rTbl a H₀ hIssChal hPad B q [] none)
  let h ← $ᵗ (Fin ((q + 1) * T + 1) → F)
  let h' ← $ᵗ (Fin ((q + 1) * T + 1) → F)
  return simCoCdhCheck pair g₁ sk target rTbl hIss det h h'

/-- Trapdoor-free co-CDH target game induced by Coron static-table planting and the General Forking
Lemma on `anonCredSimLoop`: samples `H0 <- O.toPMF`, salt `a`, issuer secret `sk`, pads
`(hIssChal, hPad)`, target `target`, Coron tables `(coin, rTbl)`, derandomizes `anonCredSimLoop`,
runs deterministic `Forking.onTapes` on two fresh tapes `(h, h')`, and checks
`w = sk.skX * target.val`. -/
@[expose] public noncomputable def anonCredCoCdhGame
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {P : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (hg₀ : g₀ ≠ 0) (g₁ : G₁) (q T : ℕ)
    (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) : Game :=
  O.toPMF.bind fun H₀ => ProbComp.eval (anonCredCoCdhBody pair g₀ hg₀ g₁ q T H₀ B)

/-! ### Deterministic Coron + Forking Transfer and Counting -/

private theorem onTapes_runs {F K β : Type} [Field F] [DecidableEq F] {Q : ℕ}
    (p : OracleComp (fun _ : K => F) (Option ℕ × β))
    {h h' : Fin Q → F} {j : Fin Q} {run₁ run₂ : (Option ℕ × β) × List K}
    (hfork : Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit => p)) () h h' =
      some (j, run₁, run₂)) :
    run₁ = runWithAnswers 0 p (List.ofFn h) ∧
      run₂ = runWithAnswers 0 p (List.ofFn (Forking.splice j h h')) := by
  unfold Forking.onTapes forkingAlgorithm at hfork
  dsimp only at hfork
  cases hv : validIndex Q (runWithAnswers 0 p (List.ofFn h)).2.length
      (forkNamedPosition (runWithAnswers 0 p (List.ofFn h))) with
  | none => simp [hv] at hfork
  | some j₁ =>
    simp only [hv] at hfork
    split_ifs at hfork
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using hfork
    exact ⟨rfl, rfl⟩

private theorem memoCand_of_forkOutcome {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} {pk : IssuerPK G₁} {hIss : Attr → NonZero G₀}
    {det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    {answers : List F} {o : ForkOutcome Attr Ctx G₀ Gₜ F}
    (ho : forkOutcomeOf (runWithAnswers 0 (memoForkProg pair g₁ pk hIss det) answers) = some o) :
    ∃ cand : ForgeCandidate Attr Ctx G₀ Gₜ F,
      memoCandOf (runWithAnswers 0 ((OracleComp.interpret memoHandler det).run ⟨[], 0⟩) answers) =
        some cand ∧ cand.attr = o.attr ∧ cand.log = o.log := by
  unfold memoForkProg at ho
  rw [runWithAnswers_bind] at ho
  cases hr : runWithAnswers 0 ((OracleComp.interpret memoHandler det).run ⟨[], 0⟩) answers with
  | mk res qs1 =>
    rcases res with ⟨candOpt, memoSt⟩
    simp only [hr, finishMemo] at ho
    cases candOpt with
    | none => simp [forkOutcomeOf, runWithAnswersOutput] at ho
    | some cand =>
      dsimp only at ho
      cases hlu : memoSt.table.lookup (cand.proof.commitOf cand.attr cand.ctx) with
      | some entry =>
        simp only [hlu] at ho
        split_ifs at ho with hchk
        · simp only [forkOutcomeOf, runWithAnswersOutput, runWithAnswers_pure,
            Option.some.injEq] at ho
          subst ho
          exact ⟨cand, by simp [memoCandOf], rfl, rfl⟩
        · simp [forkOutcomeOf, runWithAnswersOutput] at ho
      | none =>
        simp only [hlu, runWithAnswers_map_query] at ho
        split_ifs at ho with hchk
        simp only [forkOutcomeOf, Option.some.injEq] at ho
        subst ho
        exact ⟨cand, by simp [memoCandOf], rfl, rfl⟩

/-- Whenever `detReal` and `detSim` satisfy `MemoAgreedOn coin []` and `detReal` yields a good
Coron fork on tapes `(h, h')`, `detSim` yields the exact same fork and `simCoCdhCheck` succeeds. -/
public theorem coCdhWin_of_goodForkBool {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx] {q Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (hg₀ : g₀ ≠ 0) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : IssuerSK F) (target : NonZero G₀) (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ)
    {detReal detSim : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    (hagree : MemoAgreedOn coin [] detReal detSim) (h h' : Fin Q → F)
    (hgood : goodForkBool pair g₁ (sk.pkOf g₁) (coronHash g₀ hg₀ target coin rTbl) coin
      detReal h h' = true) :
    simCoCdhCheck pair g₁ sk target rTbl
      (coronHash g₀ hg₀ target coin rTbl) detSim h h' = true := by
  set hIss := coronHash g₀ hg₀ target coin rTbl
  unfold MemoAgreedOn at hagree
  obtain ⟨_, hagree2⟩ := hagree
  unfold goodForkBool at hgood
  cases hfork : Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
      memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal)) () h h' with
  | none => simp [hfork] at hgood
  | some triple =>
    rcases triple with ⟨j, run₁, run₂⟩
    obtain ⟨o₁, o₂, ho₁, ho₂, hattr, hextr⟩ :=
      extractCoCDH_of_onTapes_eq_some pair g₁ hpair sk hIss detReal h h' hfork
    simp only [hfork, ho₁, ho₂, decide_eq_true_eq] at hgood
    obtain ⟨hc0, hall⟩ := hgood
    obtain ⟨hrun₁, hrun₂⟩ := onTapes_runs (memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal) hfork
    obtain ⟨c₁, hmc₁, ha₁, hl₁⟩ := memoCand_of_forkOutcome (hrun₁ ▸ ho₁)
    obtain ⟨c₂, hmc₂, ha₂, hl₂⟩ := memoCand_of_forkOutcome (hrun₂ ▸ ho₂)
    have hEq₁ : runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss detSim) (List.ofFn h) =
        runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal) (List.ofFn h) := by
      unfold memoForkProg
      rw [runWithAnswers_bind, runWithAnswers_bind,
        hagree2 ⟨[], 0⟩ (List.ofFn h) c₁ hmc₁ (ha₁.symm ▸ hc0)
          (fun x hx => hall x (List.mem_append_left _ (hl₁ ▸ hx)))]
    have hEq₂ : runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss detSim)
          (List.ofFn (Forking.splice j h h')) =
        runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal)
          (List.ofFn (Forking.splice j h h')) := by
      unfold memoForkProg
      rw [runWithAnswers_bind, runWithAnswers_bind,
        hagree2 ⟨[], 0⟩ (List.ofFn (Forking.splice j h h')) c₂ hmc₂
          (ha₂.symm ▸ hattr.symm ▸ hc0)
          (fun x hx => hall x (List.mem_append_right _ (hl₂ ▸ hx)))]
    have hforkSim : Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
        memoForkProg pair g₁ (sk.pkOf g₁) hIss detSim)) () h h' = some (j, run₁, run₂) := by
      unfold Forking.onTapes forkingAlgorithm at hfork ⊢
      dsimp only at hfork ⊢
      rw [hEq₁]
      cases hv : validIndex Q _ _ with
      | none => simp [hv] at hfork
      | some j₁ =>
        simp only [hv] at hfork ⊢
        split_ifs at hfork with hcond
        have hj : j₁ = j := congrArg Prod.fst (Option.some.inj hfork)
        subst hj
        rw [hEq₂]
        simpa [hcond.1, hcond.2] using hfork
    simp only [simCoCdhCheck, hforkSim, extractSimFork, ho₁, ho₂, decide_eq_true_eq]
    have hhIss : (hIss o₁.attr).val = (rTbl o₁.attr : F) • target.val := by
      simp [hIss, coronHash, hc0]
    rw [← hhIss, hextr, hhIss, Units.smul_def, ← mul_smul, ← mul_smul, mul_right_comm,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Counting lower bound: whenever `detReal` forks on tapes `(h, h')` and satisfies the issuance-log
invariant, at least `1 / (3 * (2 * q + 1))` of all Coron coin tables make `goodForkBool` true. -/
public theorem goodForkBool_card_ge {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Attr] [DecidableEq Attr] [DecidableEq Ctx] {q Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : IssuerSK F)
    (hIss : Attr → NonZero G₀)
    {detReal : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    (hinv : ∀ st ans cand,
      memoCandOf (runWithAnswers 0 ((OracleComp.interpret memoHandler detReal).run st) ans) =
        some cand → cand.attr ∉ cand.log ∧ cand.log.length ≤ q)
    (h h' : Fin Q → F)
    (hfork : (Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
      memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal)) () h h').isSome = true) :
    Fintype.card (Attr → Fin (2 * q + 1)) ≤
      3 * (2 * q + 1) * (Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
        goodForkBool pair g₁ (sk.pkOf g₁) hIss coin detReal h h' = true).card := by
  cases hf : Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
      memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal)) () h h' with
  | none => simp [hf] at hfork
  | some triple =>
    rcases triple with ⟨j, run₁, run₂⟩
    obtain ⟨o₁, o₂, ho₁, ho₂, hattr, _⟩ :=
      extractCoCDH_of_onTapes_eq_some pair g₁ hpair sk hIss detReal h h' hf
    obtain ⟨hrun₁, hrun₂⟩ := onTapes_runs (memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal) hf
    obtain ⟨c₁, hmc₁, ha₁, hl₁⟩ := memoCand_of_forkOutcome (hrun₁ ▸ ho₁)
    obtain ⟨c₂, hmc₂, ha₂, hl₂⟩ := memoCand_of_forkOutcome (hrun₂ ▸ ho₂)
    obtain ⟨hnot₁, hlen₁⟩ := hinv ⟨[], 0⟩ (List.ofFn h) c₁ hmc₁
    obtain ⟨hnot₂, hlen₂⟩ := hinv ⟨[], 0⟩ (List.ofFn (Forking.splice j h h')) c₂ hmc₂
    let S : Finset Attr := (o₁.log ++ o₂.log).toFinset
    have hnotS : o₁.attr ∉ S := by
      simp only [S, List.mem_toFinset, List.mem_append, not_or]
      exact ⟨ha₁ ▸ hl₁ ▸ hnot₁, hattr ▸ ha₂ ▸ hl₂ ▸ hnot₂⟩
    have hcardS : S.card ≤ 2 * q := by
      calc S.card ≤ (o₁.log ++ o₂.log).length := List.toFinset_card_le _
        _ = o₁.log.length + o₂.log.length := List.length_append
        _ ≤ 2 * q := by rw [← hl₁, ← hl₂]; omega
    have hcomb := card_coron_goodCoin_ge q o₁.attr S hnotS hcardS
    have hfilt : (Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
          goodForkBool pair g₁ (sk.pkOf g₁) hIss coin detReal h h' = true) =
        (Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
          coin o₁.attr = 0 ∧ ∀ x ∈ S, coin x ≠ 0) := by
      ext coin
      simp [goodForkBool, hf, ho₁, ho₂, S]
    rw [hfilt]
    exact_mod_cast hcomb

private theorem bind_apply_le_const_mul {α β : Type} (μ : PMF α) (p q : α → PMF β)
    (b : β) (c : ℝ≥0∞) (h : ∀ a ∈ μ.support, p a b ≤ c * q a b) :
    (μ.bind p) b ≤ c * (μ.bind q) b := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · exact (mul_le_mul_right (h a ha) (μ a)).trans_eq (by ring)
  · simp [show μ a = 0 by simpa [PMF.mem_support_iff] using ha]

section CoupledTransfer

variable {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Attr] [DecidableEq Attr] [DecidableEq Ctx]

/-- For any deterministic tree `detReal` satisfying `RealLoopInv q []`, the probability that
`Forking.onTapes` produces a fork is at most `3 * (2 * q + 1)` times the probability that a
uniform Coron coin assignment makes `goodForkBool` hold. -/
public theorem realFork_le_goodForkBool {q Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : IssuerSK F)
    (hIss : Attr → NonZero G₀)
    {detReal : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    (hinv : RealLoopInv q [] detReal) :
    (Game.succProbability (ProbComp.eval (do
        let h ← $ᵗ (Fin Q → F)
        let h' ← $ᵗ (Fin Q → F)
        return (Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
          memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal)) () h h').isSome)) : ℝ) ≤
      (3 * (2 * q + 1) : ℝ) *
        (Game.succProbability (ProbComp.eval (do
          let coin ← $ᵗ (Attr → Fin (2 * q + 1))
          let h ← $ᵗ (Fin Q → F)
          let h' ← $ᵗ (Fin Q → F)
          return goodForkBool pair g₁ (sk.pkOf g₁) hIss coin detReal h h')) : ℝ) := by
  rw [Game.coe_succProbability, Game.coe_succProbability]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Attr → Fin (2 * q + 1))),
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Attr → Fin (2 * q + 1))),
    Probability.PMF.bind_apply_toReal, Probability.PMF.bind_apply_toReal, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h' _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hf : (Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
      memoForkProg pair g₁ (sk.pkOf g₁) hIss detReal)) () h h').isSome = true
  · have hcard := goodForkBool_card_ge pair g₁ hpair sk hIss
      (fun st ans cand hc => (hinv st ans cand hc).2) h h' hf
    rw [hf, PMF.pure_apply_self, ENNReal.toReal_one, Probability.PMF.bind_apply_toReal]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc]
    have hpos : (0 : ℝ) < Fintype.card (Attr → Fin (2 * q + 1)) := by
      exact_mod_cast Fintype.card_pos (α := Attr → Fin (2 * q + 1))
    rw [← div_eq_mul_inv, one_le_div hpos]
    have hfilt : (Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
          true = goodForkBool pair g₁ (sk.pkOf g₁) hIss coin detReal h h') =
        Finset.univ.filter fun coin : Attr → Fin (2 * q + 1) =>
          goodForkBool pair g₁ (sk.pkOf g₁) hIss coin detReal h h' = true := by
      ext coin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
    rw [hfilt]
    exact_mod_cast hcard
  · simp only [Bool.eq_false_iff.mpr hf, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero]
    positivity

/-- **Coupled Coron-Forking Transfer.** Given a real tree sampler `dReal` and a family of couplings
`coupled coin` whose first marginal is `dReal` and whose support satisfies `MemoAgreedOn coin []`,
the real forking probability is at most `3 * (2 * q + 1)` times the average simulated co-CDH
extraction probability over uniform `coin`. -/
public theorem realFork_le_avg_simCoCdh_of_coupled {q Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : IssuerSK F)
    (hIss : Attr → NonZero G₀) (target : NonZero G₀)
    (dReal : ProbComp (OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))))
    (dSim : (Attr → Fin (2 * q + 1)) →
      ProbComp (OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
        (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))))
    (coupled : (Attr → Fin (2 * q + 1)) →
      ProbComp (OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
        (Option (ForgeCandidate Attr Ctx G₀ Gₜ F)) ×
        OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
          (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))))
    (hfst : ∀ coin, ProbComp.eval (Prod.fst <$> coupled coin) = ProbComp.eval dReal)
    (hsnd : ∀ coin, ProbComp.eval (Prod.snd <$> coupled coin) = ProbComp.eval (dSim coin))
    (hag : ∀ coin d₁ d₂, (d₁, d₂) ∈ (ProbComp.eval (coupled coin)).support →
      MemoAgreedOn coin [] d₁ d₂) :
    (Game.succProbability (ProbComp.eval (do
        let det ← dReal
        let h ← $ᵗ (Fin Q → F)
        let h' ← $ᵗ (Fin Q → F)
        return (Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
          memoForkProg pair g₁ (sk.pkOf g₁) hIss det)) () h h').isSome)) : ℝ) ≤
      (3 * (2 * q + 1) : ℝ) *
        (Game.succProbability (ProbComp.eval (do
          let coin ← $ᵗ (Attr → Fin (2 * q + 1))
          let rTbl := (Equiv.ofBijective _ (coronHash_bijective (q := q) hg₀ target coin)).symm
            hIss
          let detSim ← dSim coin
          let h ← $ᵗ (Fin Q → F)
          let h' ← $ᵗ (Fin Q → F)
          return simCoCdhCheck pair g₁ sk target rTbl
            (coronHash g₀ (gen_ne_zero_of_bijective hg₀) target coin rTbl) detSim h h')) : ℝ) := by
  set hg₀_ne := gen_ne_zero_of_bijective hg₀
  have hcast : (3 * (2 * q + 1) : ℝ) = ((3 * (2 * q + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [Game.coe_succProbability, Game.coe_succProbability, hcast, ← ENNReal.toReal_natCast,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (PMF.apply_ne_top _ _)) ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  let mid (det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))) : PMF Bool :=
    (PMF.uniformOfFintype (Attr → Fin (2 * q + 1))).bind fun coin =>
    (PMF.uniformOfFintype (Fin Q → F)).bind fun h =>
    (PMF.uniformOfFintype (Fin Q → F)).bind fun h' =>
    PMF.pure (goodForkBool pair g₁ (sk.pkOf g₁) hIss coin det h h')
  refine (bind_apply_le_const_mul _ _ mid true ((3 * (2 * q + 1) : ℕ) : ℝ≥0∞)
    fun det hdet => ?_).trans ?_
  · have hdet0 : det ∈ (ProbComp.eval (Prod.fst <$> coupled (fun _ => 0))).support := by
      rwa [hfst (fun _ => 0)]
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hdet0
    obtain ⟨⟨d₁, d₂⟩, hp, rfl⟩ := hdet0
    have hrl := realFork_le_goodForkBool (Q := Q) pair g₁ hpair sk hIss
      (hag (fun _ => 0) d₁ d₂ hp).1
    rw [Game.coe_succProbability, Game.coe_succProbability] at hrl
    have hle := ENNReal.ofReal_le_ofReal hrl
    rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), hcast, ENNReal.ofReal_natCast] at hle
    simpa only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] using hle
  · rw [PMF.bind_comm]
    refine mul_le_mul_right (Probability.PMF.bind_apply_mono_on_support _ _ fun coin _ => ?_) _
    let e := Equiv.ofBijective _ (coronHash_bijective (q := q) hg₀ target coin)
    have heqH : coronHash g₀ hg₀_ne target coin (e.symm hIss) = hIss := e.apply_symm_apply hIss
    rw [← hfst coin, ← hsnd coin, ProbComp.eval_map, ProbComp.eval_map, PMF.bind_map, PMF.bind_map]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨d₁, d₂⟩ hp =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun h _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun h' _ => ?_
    by_cases hg : goodForkBool pair g₁ (sk.pkOf g₁) hIss coin d₁ h h' = true
    · have hw := coCdhWin_of_goodForkBool pair g₀ hg₀_ne g₁ hpair sk target coin (e.symm hIss)
        (hag coin d₁ d₂ hp) h h' (heqH.symm ▸ hg)
      dsimp only [e] at hw
      simp [hg, hw]
    · simp [Bool.eq_false_iff.mpr hg]

end CoupledTransfer

/-! ### Constant-Forger Zero Theorem and Closed Satisfiability Witness -/

private theorem bind_eq_pure_false {α : Type} (μ : PMF α) (f : α → PMF Bool)
    (hf : ∀ x ∈ μ.support, f x = PMF.pure false) : μ.bind f = PMF.pure false :=
  (Probability.PMF.bind_congr_on_support μ f (fun _ => PMF.pure false) hf).trans
    (PMF.bind_const μ (PMF.pure false))

/-- Constant-forging adversaries (returning a fixed presentation without querying the random
oracle) achieve exact probability `0` in `anonCredCoCdhGame`. -/
public theorem succProbability_anonCredCoCdhGame_const_eq_zero
    {F G₀ G₁ Gₜ Salt Attr Ctx : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx] {P q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (hg₀ : g₀ ≠ 0) (g₁ : G₁)
    (O : BitFixingOracle (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) P)
    (attr : Attr) (ctx : Ctx) (pf : ShowProof G₀ Gₜ F) :
    Game.succProbability (anonCredCoCdhGame (State := Unit) pair g₀ hg₀ g₁ q T O
      (fun _ => pure (.forge attr ctx pf))) = 0 := by
  have hgame : anonCredCoCdhGame (State := Unit) pair g₀ hg₀ g₁ q T O
      (fun _ => pure (.forge attr ctx pf)) = PMF.pure false := by
    unfold anonCredCoCdhGame anonCredCoCdhBody
    refine bind_eq_pure_false _ _ fun H₀ _ => ?_
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine bind_eq_pure_false _ _ fun a _ => bind_eq_pure_false _ _ fun sk _ =>
      bind_eq_pure_false _ _ fun hIssChal _ => bind_eq_pure_false _ _ fun hPad _ =>
      bind_eq_pure_false _ _ fun target _ => bind_eq_pure_false _ _ fun coin _ =>
      bind_eq_pure_false _ _ fun rTbl _ => ?_
    rw [anonCredSimLoop]
    simp only [simulate_pure, pure_bind, List.not_mem_nil, ↓reduceIte]
    split_ifs <;>
    · simp only [derandomize_pure, ProbComp.eval_pure, PMF.pure_bind]
      refine bind_eq_pure_false _ _ fun h _ => bind_eq_pure_false _ _ fun h' _ => ?_
      simp [simCoCdhCheck, onTapes_pure_eq_none, extractSimFork]
  rw [hgame]
  simp [Game.succProbability]

/-- Closed witness on `ZMod 3` that `anonCredCoCdhGame` is strictly satisfiable (`> 0`) against a
2-query adversary that queries the base and challenge and uses `pk.pkX = skX` to forge. -/
private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 3) (ZMod 3)
    let O : BitFixingOracle (Unit × AnonCredQuery Unit (ZMod 3) (ZMod 3) Unit)
        (AnonCredOut (ZMod 3) (ZMod 3)) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => ⟨⟨1, one_ne_zero⟩, 0⟩ }
    let B : AnonCredForgeOnline (ZMod 3) Unit Unit Unit (ZMod 3) (ZMod 3) (ZMod 3) Unit :=
      fun c => do
        let hOut ← ProbOracleComp.query (c.salt, .issue ())
        let cOut ← ProbOracleComp.query (c.salt, .showChal ⟨(), (), hOut.elem.val, 0, 0, 0⟩)
        return .forge () () ⟨hOut.elem.val, 0, 0, 0, cOut.chal, 0, -(cOut.chal * c.pk.pkX)⟩
    0 < Game.succProbability (anonCredCoCdhGame pair (1 : ZMod 3) one_ne_zero (1 : ZMod 3)
      0 2 O B) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro pair O B
  have hmem : true ∈ (anonCredCoCdhGame pair (1 : ZMod 3) one_ne_zero (1 : ZMod 3)
      0 2 O B).support := by
    unfold anonCredCoCdhGame anonCredCoCdhBody
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and]
    refine ⟨O.vals, ?_, (), ⟨1, 0⟩, fun _ => 0, fun _ => ⟨1, one_ne_zero⟩, ⟨1, one_ne_zero⟩,
      fun _ => 0, fun _ => 1, ?_⟩
    · have hempty : O.toPMF = uniformOracle _ _ := emptyOracle_toPMF_eq_uniform O.vals
      rw [hempty]
      exact PMF.mem_support_uniformOfFintype _
    · let det0 : OracleComp (fun _ : ShowCommit Unit (ZMod 3) (ZMod 3) Unit => ZMod 3)
          (Option (ForgeCandidate Unit Unit (ZMod 3) (ZMod 3) (ZMod 3))) :=
        OracleComp.query (spec := fun _ => ZMod 3) ⟨(), (), 1, 0, 0, 0⟩ >>= fun ch =>
          pure (some ⟨(), (), ⟨1, 0, 0, 0, ch, 0, -ch⟩, []⟩)
      refine ⟨det0, ?_, fun _ => 0, fun _ => 1, ?_⟩
      · rw [anonCredSimLoop]
        simp only [B, coronHash, ↓reduceIte, Units.val_one, one_smul, simulate_bind,
          simulate_query, simulate_pure, fsSliceHandler, pure_bind,
          derandomize, derandomizeCont_bind, derandomizeCont_pure]
        change det0 ∈ (ProbComp.eval ((fun f => OracleComp.query ⟨(), (), 1, 0, 0, 0⟩ >>= f) <$>
          sampleFintype fun ch : ZMod 3 =>
            pure (pure (some ⟨(), (), ⟨1, 0, 0, 0, ch, 0, -(ch * 1)⟩, []⟩)))).support
        simp only [mul_one, ProbComp.eval_map, eval_sampleFintype_pure, ProbComp.eval_pure,
          PMF.pure_map, PMF.mem_support_pure_iff]
        rfl
      · simp only [PMF.mem_support_pure_iff]
        unfold simCoCdhCheck Forking.onTapes forkingAlgorithm memoForkProg det0
        dsimp only
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          runWithAnswers_bind, OracleComp.interpret_pure, StateT.run_pure]
        simp [StateT.run, memoHandler, runWithAnswers_map_query, runWithAnswers_pure, finishMemo,
          ShowProof.commitOf, anonCredVerifyCheck, coronHash, pair, IssuerSK.pkOf,
          forkNamedPosition, validIndex, runWithAnswersOutput, Forking.splice, List.ofFn_succ,
          extractSimFork, anonCredExtractCoCDH]
  exact ENNReal.toNNReal_pos ((PMF.mem_support_iff _ _).mp hmem) (PMF.apply_ne_top _ _)

end Cslib.Crypto.AIROM.SaltedAnonCred
