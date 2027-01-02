/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Defs
public import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-!
# Deterministic Memoizing Forking Wrapper and Extraction for `SaltedAnonCred`

Defines the deterministic memoizing-and-indexing oracle wrapper `memoForkProg` over
`OracleComp (fun _ : ShowCommit Attr G0 Gt Ctx => F)` and proves its deterministic properties
used by `SaltedAnonCred.Reduction`:

* Query bound `isQueryBounded_memoForkProg`: wrapping a `Q`-query program uses at most `Q + 1`
  queries to the fresh-answer oracle.
* Exact `runWithAnswers` table invariant (`runWithAnswers_memoForkProg_inv`): whenever
  `memoForkProg` names query index `j` and outputs `o`, query `j` of the execution was
  `o.proof.commitOf o.attr o.ctx`, its challenge `o.chal` equals `answers.getD j 0`, and
  `anonCredVerifyCheck` accepts `o.proof` at `o.chal`.
* Deterministic fork extraction (`extractCoCDH_of_onTapes_eq_some`): every successful deterministic
  fork (`Forking.onTapes`) yields two accepting presentations for the same `ShowCommit` under
  distinct challenges `c1 != c2`, so `anonCredExtractCoCDH` recovers `skX * (hIss o1.attr)`.
* Constant-candidate non-forkability (`onTapes_pure_eq_none`): a candidate independent of the
  challenge cannot accept at two distinct challenges, so `Forking.onTapes` returns `none`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.ForgeCandidate`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.ForkOutcome`: structured candidate and forked-outcome records.
* `Cslib.Crypto.AIROM.SaltedAnonCred.memoHandler`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.memoForkProg`: memoizing-and-indexing `OracleComp` wrapper.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_memoForkProg`: query-count bound.
* `Cslib.Crypto.AIROM.SaltedAnonCred.extractCoCDH_of_onTapes_eq_some`: deterministic co-CDH
  extraction from any successful `Forking.onTapes` fork.
* `Cslib.Crypto.AIROM.SaltedAnonCred.onTapes_pure_eq_none`: constant candidates never fork.
* `Cslib.Crypto.AIROM.SaltedAnonCred.memoFork_accept_eq`: eager-to-forking acceptance equivalence.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.OracleComp Cslib.Probability

/-! ### Candidate Records and Memoizing Handler -/

/-- Candidate forgery produced by the `ShowCommit`-slice loop before final challenge verification.
-/
public structure ForgeCandidate (Attr Ctx G₀ Gₜ F : Type) where
  /-- Forged attribute. -/
  attr : Attr
  /-- Verifier presentation context. -/
  ctx : Ctx
  /-- Submitted presentation proof. -/
  proof : ShowProof G₀ Gₜ F
  /-- Attributes queried to the issuance oracle before forging. -/
  log : List Attr
  deriving DecidableEq

/-- Verified forgery outcome returned alongside its Fiat-Shamir challenge inside `memoForkProg`. -/
public structure ForkOutcome (Attr Ctx G₀ Gₜ F : Type) where
  /-- Forged attribute. -/
  attr : Attr
  /-- Verifier presentation context. -/
  ctx : Ctx
  /-- Submitted presentation proof. -/
  proof : ShowProof G₀ Gₜ F
  /-- Fiat-Shamir challenge at `proof.commitOf attr ctx`. -/
  chal : F
  /-- Attributes queried to the issuance oracle before forging. -/
  log : List Attr
  deriving DecidableEq

/-- Memoization state for `memoHandler`: association list `(inp, chal, queryIdx)` and count of
distinct queries sent to the underlying fresh-answer oracle. -/
public structure MemoState (Key Val : Type) where
  /-- Cached `(key, value, freshQueryIndex)` entries. -/
  table : List (Key × Val × ℕ)
  /-- Number of distinct queries sent so far. -/
  count : ℕ

/-- Memoize a `ShowCommit -> F` oracle on top of a fresh-answer oracle, recording each distinct
query's index in `MemoState`. -/
@[expose] public def memoHandler {Key Val : Type} [DecidableEq Key] (k : Key) :
    StateT (MemoState Key Val) (OracleComp (fun _ : Key => Val)) Val := fun st =>
  match st.table.lookup k with
  | some entry => pure (entry.1, st)
  | none =>
    (fun v => (v, ⟨(k, v, st.count) :: st.table, st.count + 1⟩)) <$>
      OracleComp.query (spec := fun _ : Key => Val) k

/-- Final challenge check for `memoForkProg`: looks up or queries `cand.proof.commitOf` and returns
`(some idx, some outcome)` iff `anonCredVerifyCheck` accepts. -/
@[expose] public def finishMemo {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (hIss : Attr → NonZero G₀)
    (res : Option (ForgeCandidate Attr Ctx G₀ Gₜ F) × MemoState (ShowCommit Attr G₀ Gₜ Ctx) F) :
    OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option ℕ × Option (ForkOutcome Attr Ctx G₀ Gₜ F)) :=
  match res.1 with
  | none => pure (none, none)
  | some cand =>
    let inp := cand.proof.commitOf cand.attr cand.ctx
    match res.2.table.lookup inp with
    | some entry =>
      if anonCredVerifyCheck pair g₁ pk (hIss cand.attr).val entry.1 cand.proof then
        pure (some entry.2, some ⟨cand.attr, cand.ctx, cand.proof, entry.1, cand.log⟩)
      else pure (none, none)
    | none =>
      (fun c =>
        if anonCredVerifyCheck pair g₁ pk (hIss cand.attr).val c cand.proof then
          (some res.2.count, some ⟨cand.attr, cand.ctx, cand.proof, c, cand.log⟩)
        else (none, none)) <$> OracleComp.query (spec := fun _ => F) inp

/-- Deterministic memoizing-and-indexing wrapper for a `ShowCommit -> F` oracle program `det`:
answers repeated queries consistently from `MemoState` and names the fresh-query index of the
forgery's `ShowCommit` whenever verification succeeds. -/
@[expose] public def memoForkProg {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (hIss : Attr → NonZero G₀)
    (det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))) :
    OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option ℕ × Option (ForkOutcome Attr Ctx G₀ Gₜ F)) :=
  (OracleComp.interpret memoHandler det).run ⟨[], 0⟩ >>= finishMemo pair g₁ pk hIss

/-! ### Query Bound -/

private theorem isQueryBounded_interpret_memoHandler {Key Val α : Type} [DecidableEq Key]
    {det : OracleComp (fun _ : Key => Val) α} {Q : ℕ} (hdet : det.IsQueryBounded Q) :
    ∀ st : MemoState Key Val, ((OracleComp.interpret memoHandler det).run st).IsQueryBounded Q := by
  induction hdet with
  | pure a n => intro st; exact .pure (a, st) n
  | liftBind q cont n _ ih =>
    intro st
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    unfold memoHandler
    dsimp only [StateT.run]
    cases hlu : st.table.lookup q with
    | some entry =>
      simp only [pure_bind]
      exact (ih entry.1 st).mono (Nat.le_succ n)
    | none =>
      exact OracleComp.IsCostBounded.liftBind q _ n fun v =>
        ih v ⟨(q, v, st.count) :: st.table, st.count + 1⟩

/-- Wrapping a `Q`-query program in `memoForkProg` makes at most `Q + 1` fresh queries. -/
public theorem isQueryBounded_memoForkProg {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx] {Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (hIss : Attr → NonZero G₀)
    {det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    (hdet : det.IsQueryBounded Q) :
    (memoForkProg pair g₁ pk hIss det).IsQueryBounded (Q + 1) := by
  unfold memoForkProg
  refine (isQueryBounded_interpret_memoHandler hdet ⟨[], 0⟩).bind (m := 1) fun res => ?_
  unfold finishMemo
  cases res.1 with
  | none => exact .pure _ 1
  | some cand =>
    dsimp only
    cases res.2.table.lookup (cand.proof.commitOf cand.attr cand.ctx) with
    | some _ =>
      dsimp only
      split_ifs <;> exact .pure _ 1
    | none =>
      dsimp only
      rw [map_eq_bind_pure_comp]
      exact (OracleComp.IsCostBounded.query (spec := fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
        (cost := fun _ => 1) (cand.proof.commitOf cand.attr cand.ctx)).bind (m := 0) fun _ =>
          .pure _ 0

/-! ### Deterministic `runWithAnswers` Invariant and Extraction -/

private def MemoInv {Key Val : Type} [DecidableEq Key] (default : Val)
    (answers : List Val) (st : MemoState Key Val) (qs : List Key) : Prop :=
  st.count = qs.length ∧
    ∀ k v idx, st.table.lookup k = some (v, idx) →
      idx < qs.length ∧ qs[idx]? = some k ∧ v = answers[idx]?.getD default

private theorem memoHandler_preserves_inv {Key Val : Type} [DecidableEq Key] (default : Val)
    (answers : List Val) (k : Key) (st : MemoState Key Val) (qs : List Key)
    (hinv : MemoInv default answers st qs) :
    MemoInv default answers
      (runWithAnswersState (runWithAnswers default ((memoHandler k).run st)
        (answers.drop qs.length)))
      (qs ++ (runWithAnswers default ((memoHandler k).run st) (answers.drop qs.length)).2) := by
  obtain ⟨hcnt, htab⟩ := hinv
  unfold memoHandler MemoInv
  dsimp only [StateT.run]
  cases hlu : st.table.lookup k with
  | some entry =>
    simpa [runWithAnswersState, runWithAnswersOutput, List.append_nil] using ⟨hcnt, htab⟩
  | none =>
    simp only [runWithAnswers_map_query, runWithAnswersState, runWithAnswersOutput,
      List.length_append, List.length_singleton]
    refine ⟨by omega, fun k' v idx hlk => ?_⟩
    by_cases heq : k' = k
    · subst heq
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
      obtain ⟨rfl, rfl⟩ := hlk
      refine ⟨by omega, ?_, ?_⟩
      · rw [hcnt, List.getElem?_append_right (le_refl _)]
        simp
      · simp [hcnt]
    · have hne : (k' == k) = false := beq_false_of_ne heq
      simp only [List.lookup_cons, hne] at hlk
      obtain ⟨hlt, hget, hval⟩ := htab k' v idx hlk
      refine ⟨by omega, ?_, hval⟩
      rw [List.getElem?_append_left hlt]
      exact hget

/-- The optional `ForkOutcome` component returned by a `runWithAnswers` execution of `memoForkProg`.
-/
public abbrev forkOutcomeOf {β γ : Type} (out : (Option ℕ × Option β) × γ) : Option β :=
  (runWithAnswersOutput out).2

private theorem runWithAnswers_memoForkProg_inv {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁) (hIss : Attr → NonZero G₀)
    (det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F)))
    (answers : List F) {j : ℕ}
    (hpos : forkNamedPosition (runWithAnswers 0 (memoForkProg pair g₁ pk hIss det) answers) =
      some j) :
    ∃ o : ForkOutcome Attr Ctx G₀ Gₜ F,
      forkOutcomeOf (runWithAnswers 0 (memoForkProg pair g₁ pk hIss det) answers) = some o ∧
      (runWithAnswers 0 (memoForkProg pair g₁ pk hIss det) answers).2[j]? =
        some (o.proof.commitOf o.attr o.ctx) ∧
      o.chal = answers[j]?.getD 0 ∧
      anonCredVerifyCheck pair g₁ pk (hIss o.attr).val o.chal o.proof = true := by
  have hinv := runWithAnswers_run_interpret_invariant 0 memoHandler answers
    (MemoInv 0 answers) (memoHandler_preserves_inv 0 answers) det ⟨[], 0⟩ []
    ⟨rfl, fun _ _ _ h => by simp at h⟩
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hinv
  unfold memoForkProg at hpos ⊢
  rw [runWithAnswers_bind] at hpos ⊢
  rcases hr1 : runWithAnswers 0 ((OracleComp.interpret memoHandler det).run ⟨[], 0⟩) answers with
    ⟨⟨candOpt, memoSt⟩, qs1⟩
  simp only [hr1, runWithAnswersState, runWithAnswersOutput] at hinv hpos ⊢
  obtain ⟨hcnt, htab⟩ := hinv
  unfold finishMemo at hpos ⊢
  cases candOpt with
  | none => simp [forkNamedPosition, runWithAnswersOutput] at hpos
  | some cand =>
    dsimp only at hpos ⊢
    cases hlu : memoSt.table.lookup (cand.proof.commitOf cand.attr cand.ctx) with
    | some entry =>
      simp only [hlu] at hpos ⊢
      split_ifs at hpos with hchk
      · simp only [hchk, ↓reduceIte, forkNamedPosition, forkOutcomeOf, runWithAnswersOutput,
          runWithAnswers_pure, List.append_nil, Option.some.injEq] at hpos ⊢
        subst hpos
        obtain ⟨_, hget, hval⟩ := htab _ entry.1 entry.2 hlu
        exact ⟨_, rfl, hget, hval, hchk⟩
      · simp [forkNamedPosition, runWithAnswersOutput] at hpos
    | none =>
      simp only [hlu, runWithAnswers_map_query] at hpos ⊢
      split_ifs at hpos with hchk
      simp only [hchk, ↓reduceIte, forkNamedPosition, forkOutcomeOf, runWithAnswersOutput,
        Option.some.injEq] at hpos ⊢
      subst hpos
      refine ⟨_, rfl, ?_, by simp [hcnt], hchk⟩
      rw [hcnt, List.getElem?_append_right (le_refl _)]
      simp

/-- **Deterministic Fork Extraction.** Every successful fork of `memoForkProg` under
`Forking.onTapes` yields two outcomes `(o1, o2)` on the same `ShowCommit` with distinct challenges
`o1.chal != o2.chal`, and `anonCredExtractCoCDH` recovers `sk.skX * (hIss o1.attr).val`. -/
public theorem extractCoCDH_of_onTapes_eq_some {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F]
    [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx] {Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : IssuerSK F) (hIss : Attr → NonZero G₀)
    (det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F)))
    (h h' : Fin Q → F)
    {j : Fin Q}
    {run₁ run₂ : (Option ℕ × Option (ForkOutcome Attr Ctx G₀ Gₜ F)) ×
      List (ShowCommit Attr G₀ Gₜ Ctx)}
    (hfork : Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
        memoForkProg pair g₁ (sk.pkOf g₁) hIss det)) () h h' = some (j, run₁, run₂)) :
    ∃ (o₁ o₂ : ForkOutcome Attr Ctx G₀ Gₜ F),
      forkOutcomeOf run₁ = some o₁ ∧ forkOutcomeOf run₂ = some o₂ ∧ o₁.attr = o₂.attr ∧
      anonCredExtractCoCDH sk.skY (hIss o₁.attr).val o₁.proof o₂.proof o₁.chal o₂.chal =
        (sk.skX : F) • (hIss o₁.attr).val := by
  unfold Forking.onTapes forkingAlgorithm at hfork
  dsimp only at hfork
  cases hj₁ : validIndex Q (runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss det)
      (List.ofFn h)).2.length
      (forkNamedPosition (runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss det)
        (List.ofFn h))) with
  | none => simp [hj₁] at hfork
  | some j₁ =>
    simp only [hj₁] at hfork
    split_ifs at hfork with hcond
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using hfork
    obtain ⟨hpos₁, hlt₁⟩ := validIndex_eq_some hj₁
    obtain ⟨hpos₂, _⟩ := validIndex_eq_some hcond.1
    obtain ⟨o₁, ho₁, hget₁, hc₁, hchk₁⟩ :=
      runWithAnswers_memoForkProg_inv pair g₁ (sk.pkOf g₁) hIss det (List.ofFn h) hpos₁
    obtain ⟨o₂, ho₂, hget₂, hc₂, hchk₂⟩ :=
      runWithAnswers_memoForkProg_inv pair g₁ (sk.pkOf g₁) hIss det
        (List.ofFn (Forking.splice j₁ h h')) hpos₂
    have htake : (runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss det)
        (List.ofFn h)).2.take (j₁.val + 1) =
        (runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss det)
          (List.ofFn (Forking.splice j₁ h h'))).2.take (j₁.val + 1) :=
      take_runWithAnswers 0 _ (List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.length_take, List.length_ofFn] at hi
        have hlt : (⟨i, by omega⟩ : Fin Q) < j₁ := Fin.lt_def.mpr (Nat.lt_min.mp hi).1
        simp [Forking.splice, hlt])
    have hqeq : (runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss det)
        (List.ofFn h)).2[j₁.val]? =
        (runWithAnswers 0 (memoForkProg pair g₁ (sk.pkOf g₁) hIss det)
          (List.ofFn (Forking.splice j₁ h h'))).2[j₁.val]? := by
      have h1 := congrArg (·[j₁.val]?) htake
      simpa [List.getElem?_take, Nat.lt_succ_self] using h1
    have hcom : o₁.proof.commitOf o₁.attr o₁.ctx = o₂.proof.commitOf o₂.attr o₂.ctx :=
      Option.some.inj (hget₁.symm.trans (hqeq.trans hget₂))
    have hattr : o₁.attr = o₂.attr := congrArg ShowCommit.attr hcom
    have hchal₁ : o₁.chal = h j₁ := by
      rw [hc₁]
      simp [j₁.isLt]
    have hchal₂ : o₂.chal = h' j₁ := by
      rw [hc₂]
      simp [j₁.isLt, Forking.splice]
    refine ⟨o₁, o₂, ho₁, ho₂, hattr, anonCredExtractCoCDH_eq pair g₁ hpair sk (hIss o₁.attr).val
      (congrArg ShowCommit.sig1 hcom) (congrArg ShowCommit.sig2 hcom)
      (congrArg ShowCommit.commit1 hcom) (congrArg ShowCommit.commit2 hcom)
      (hchal₁.symm ▸ hchal₂.symm ▸ hcond.2) hchk₁ (hattr ▸ hchk₂)⟩

/-- A deterministic program returning a fixed candidate independent of the challenge never forks
under `Forking.onTapes`, because `sig1 != 0` admits at most one accepting challenge. -/
public theorem onTapes_pure_eq_none {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx] {Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁) (hIss : Attr → NonZero G₀)
    (cand : Option (ForgeCandidate Attr Ctx G₀ Gₜ F)) (h h' : Fin Q → F) :
    Forking.onTapes (forkingAlgorithm 0 Q (fun _ : Unit =>
      memoForkProg pair g₁ pk hIss (pure cand))) () h h' = none := by
  rcases Q with _ | Q'
  · simp [Forking.onTapes, forkingAlgorithm, validIndex]
  · cases cand with
    | none => simp [Forking.onTapes, forkingAlgorithm, memoForkProg, finishMemo, validIndex,
        forkNamedPosition, runWithAnswersOutput]
    | some c =>
      unfold Forking.onTapes forkingAlgorithm memoForkProg finishMemo
      simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind, List.lookup_nil,
        runWithAnswers_map_query, forkNamedPosition, runWithAnswersOutput, List.ofFn_succ,
        List.headD_cons]
      by_cases h1 : anonCredVerifyCheck pair g₁ pk (hIss c.attr).val (h 0) c.proof = true
      · simp only [h1, ↓reduceIte, validIndex, Option.bind_some, List.length_singleton,
          Nat.zero_lt_succ, and_self, ↓reduceDIte, Forking.splice, Fin.mk_zero, lt_irrefl]
        by_cases h2 : anonCredVerifyCheck pair g₁ pk (hIss c.attr).val (h' 0) c.proof = true
        · simp only [h2, ↓reduceIte, Option.bind_some, Nat.zero_lt_succ, and_self, ↓reduceDIte]
          have hne_false : ¬ h 0 ≠ h' 0 := by
            intro hne
            obtain ⟨hsig, hc1, _⟩ := of_decide_eq_true h1
            obtain ⟨_, hc2, _⟩ := of_decide_eq_true h2
            have hsub : (h 0 - h' 0) • c.proof.sig1 = 0 := by
              rw [sub_smul, add_left_cancel (hc1.symm.trans hc2), sub_self]
            rcases smul_eq_zero.mp hsub with h0 | hs0
            · exact hne (sub_eq_zero.mp h0)
            · exact hsig hs0
          simp [hne_false]
        · simp [h2]
      · simp [h1, validIndex]

/-! ### Eager-to-Forking Acceptance Equivalence -/

private def stripMemo {Key Val : Type} (st : MemoState Key Val) : List (Key × Val) :=
  st.table.map fun (k, v, _) => (k, v)

private theorem stripMemo_lookup {Key Val : Type} [DecidableEq Key] (k : Key)
    (l : List (Key × Val × ℕ)) :
    (l.map fun (k', v, _) => (k', v)).lookup k = (l.lookup k).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k', v, idx⟩ := entry
    simp only [List.map_cons, List.lookup_cons]
    cases k == k' <;> simp [ih]

private theorem interpret_memoHandler_map_stripMemo {Key Val α : Type} [DecidableEq Key]
    [Fintype Val] [Nonempty Val] (det : OracleComp (fun _ : Key => Val) α)
    (st : MemoState Key Val) :
    (OracleComp.interpret (fun _ => PMF.uniformOfFintype Val)
        ((OracleComp.interpret memoHandler det).run st)).map (fun (a, s) => (a, stripMemo s)) =
      (OracleComp.interpret (Cslib.memoize fun _ => PMF.uniformOfFintype Val) det).run
        (stripMemo st) := by
  set μ := fun _ : Key => PMF.uniformOfFintype Val
  induction det using OracleComp.induction generalizing st with
  | pure a => simp [PMF.pure_map, PMF.monad_pure_eq_pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    dsimp only [StateT.run]
    cases hlu : st.table.lookup q with
    | some e =>
      rw [show memoHandler q st = pure (e.1, st) by simp [memoHandler, hlu],
        Cslib.memoize_of_some μ q (stripMemo st) e.1 (by simp [stripMemo, stripMemo_lookup, hlu])]
      simpa [StateT.run, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.pure_bind] using ih e.1 st
    | none =>
      rw [show memoHandler q st = (fun v => (v, ⟨(q, v, st.count) :: st.table, st.count + 1⟩)) <$>
            OracleComp.query (spec := fun _ : Key => Val) q by simp [memoHandler, hlu],
        Cslib.memoize_of_none μ q (stripMemo st) (by simp [stripMemo, stripMemo_lookup, hlu])]
      simp only [OracleComp.interpret_map, OracleComp.interpret_query, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.monad_map_eq_map, PMF.map_bind, PMF.bind_map,
        Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _)
        (funext fun v => ih v ⟨(q, v, st.count) :: st.table, st.count + 1⟩)

/-- Every named position returned by `memoForkProg` on a `Q`-query candidate program `det` is a
valid index (`<= Q` and strictly within the query trace length) for `forkingAlgorithm 0 (Q + 1)`. -/
private theorem validIndex_memoForkProg_isSome {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [DecidableEq Attr] [DecidableEq Ctx] {Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁) (hIss : Attr → NonZero G₀)
    {det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    (hdet : det.IsQueryBounded Q) (h : Fin (Q + 1) → F) :
    (forkingAlgorithm 0 (Q + 1) (fun _ : Unit => memoForkProg pair g₁ pk hIss det) () h).1.isSome =
      (forkNamedPosition (runWithAnswers 0 (memoForkProg pair g₁ pk hIss det)
        (List.ofFn h))).isSome := by
  unfold forkingAlgorithm
  dsimp only
  set run := runWithAnswers 0 (memoForkProg pair g₁ pk hIss det) (List.ofFn h)
  cases hpos : forkNamedPosition run with
  | none => simp [validIndex]
  | some j =>
    obtain ⟨_, _, hget, _, _⟩ :=
      runWithAnswers_memoForkProg_inv pair g₁ pk hIss det (List.ofFn h) hpos
    have hlt : j < run.2.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at hget
      simp at hget
    have hlen : run.2.length ≤ Q + 1 :=
      (isQueryBounded_memoForkProg pair g₁ pk hIss hdet).length_runWithAnswers_le 0 (List.ofFn h)
    have hleQ : j ≤ Q := Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hlen)
    simp [validIndex, hleQ, hlt]

section AcceptEquiv

variable {F G₀ G₁ Gₜ Attr Ctx : Type} [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]

/-- **Eager-to-Forking Acceptance Equivalence.** Evaluating a `Q`-query deterministic candidate
program `det` against an eager uniform challenge table `hFs : ShowCommit -> F` and checking
`anonCredVerifyCheck` at `hFs (c.proof.commitOf c.attr c.ctx)` produces the exact same Boolean
distribution as running `forkingAlgorithm 0 (Q + 1)` on `memoForkProg` with a fresh uniform tape
`h : Fin (Q + 1) -> F`. -/
public theorem memoFork_accept_eq {Q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁) (hIss : Attr → NonZero G₀)
    {det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    (hdet : det.IsQueryBounded Q) :
    ProbComp.eval (do
        let hFs ← ProbComp.uniform (ShowCommit Attr G₀ Gₜ Ctx → F)
        let candOpt ← OracleComp.interpret (fun q => (pure (hFs q) : ProbComp F)) det
        return candOpt.elim false fun c => anonCredVerifyCheck pair g₁ pk (hIss c.attr).val
          (hFs (c.proof.commitOf c.attr c.ctx)) c.proof) =
      ProbComp.eval (do
        let h ← ProbComp.uniform (Fin (Q + 1) → F)
        return (forkingAlgorithm 0 (Q + 1) (fun _ : Unit =>
          memoForkProg pair g₁ pk hIss det) () h).1.isSome) := by
  let μ := fun _ : ShowCommit Attr G₀ Gₜ Ctx => PMF.uniformOfFintype F
  let verifyStep : Option (ForgeCandidate Attr Ctx G₀ Gₜ F) →
      OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F) Bool
    | none => pure false
    | some c => (fun ch => anonCredVerifyCheck pair g₁ pk (hIss c.attr).val ch c.proof) <$>
        OracleComp.query (c.proof.commitOf c.attr c.ctx)
  calc _ = ((OracleComp.interpret (Cslib.memoize μ) (det >>= verifyStep)).run []).map Prod.fst := by
        rw [← Cslib.RandomOracle.interpret_eq_memoize μ (det >>= verifyStep),
          Probability.PMF.pi_uniformOfFintype]
        simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
          ProbComp.eval_interpret, PMF.monad_bind_eq_bind, OracleComp.interpret_bind]
        refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun cand => ?_))
        cases cand <;> simp [verifyStep, OracleComp.interpret_map, OracleComp.interpret_query,
          PMF.monad_pure_eq_pure, PMF.pure_map]
    _ = (OracleComp.interpret μ (memoForkProg pair g₁ pk hIss det)).map (fun p => p.1.isSome) := by
        rw [OracleComp.interpret_bind, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind,
          show (OracleComp.interpret (Cslib.memoize μ) det).run [] = _ from
            (interpret_memoHandler_map_stripMemo det ⟨[], 0⟩).symm, PMF.bind_map, memoForkProg,
          OracleComp.interpret_bind, PMF.monad_bind_eq_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun ⟨candOpt, st⟩ => ?_)
        cases candOpt with
        | none => simp [verifyStep, finishMemo, PMF.monad_pure_eq_pure, PMF.pure_map]
        | some c =>
          simp only [verifyStep, finishMemo, Function.comp_def, OracleComp.interpret_map,
            OracleComp.interpret_query, StateT.run_map]
          dsimp only [StateT.run]
          set q := c.proof.commitOf c.attr c.ctx
          cases hlu : st.table.lookup q with
          | some entry =>
            rw [Cslib.memoize_of_some μ q (stripMemo st) entry.1
              (by simp [stripMemo, stripMemo_lookup, hlu])]
            dsimp only
            split_ifs with hchk <;> simp [hchk, PMF.monad_pure_eq_pure, PMF.monad_map_eq_map,
              PMF.pure_map]
          | none =>
            rw [Cslib.memoize_of_none μ q (stripMemo st)
              (by simp [stripMemo, stripMemo_lookup, hlu])]
            simp only [OracleComp.interpret_map, OracleComp.interpret_query, PMF.monad_bind_eq_bind,
              PMF.monad_pure_eq_pure, PMF.monad_map_eq_map, PMF.map, Function.comp_def,
              PMF.bind_bind, PMF.pure_bind]
            refine congrArg (PMF.bind _) (funext fun ch => ?_)
            split_ifs with hchk <;> simp [hchk]
    _ = _ := by
        simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
        rw [OracleComp.interpret_uniform_eq 0 (memoForkProg pair g₁ pk hIss det)
          (isQueryBounded_memoForkProg pair g₁ pk hIss hdet), PMF.map_comp]
        simpa [PMF.map, Function.comp_def] using congrArg (PMF.bind _) (funext fun h =>
          congrArg PMF.pure (validIndex_memoForkProg_isSome pair g₁ pk hIss hdet h).symm)

end AcceptEquiv

end Cslib.Crypto.AIROM.SaltedAnonCred
