/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Coron
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.Derandomize
public import CslibFrontier.Crypto.Models.AIROM.SaltedAnonCred.MemoFork
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Slice Isolation and Real-vs-Coron Loop Coupling for `SaltedAnonCred`

Isolates the Fiat-Shamir challenge slice `ShowCommit -> F` from the rest of the salted random
oracle (`fsSliceHandler`, `splitSlice4Equiv`, `splice4`), defines the real candidate loop
`anonCredRealLoop` and the trapdoor-free Coron simulation loop `anonCredSimLoop`, and couples
their derandomized decision trees via `coupleLoop` so that every execution on a good Coron coin
assignment agrees identically on `MemoFork.memoHandler`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.splitSlice4Equiv`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.splice4`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.fsSliceHandler`: slice decomposition and handler.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredRealLoop`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredSimLoop`: real and trapdoor-free Coron loops.
* `Cslib.Crypto.AIROM.SaltedAnonCred.MemoAgreedOn`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.coupleLoop`: coupled derandomization and agreement predicate.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_anonCredRealLoop`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.run_forgeLoop_eq_realLoop`: query bound and semantic match.
* `Cslib.Crypto.AIROM.SaltedAnonCred.eval_coupleLoop_fst`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.eval_coupleLoop_snd`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.mem_support_coupleLoop_agreed`: marginal laws and agreement.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.OracleComp Cslib.ProbOracleComp

/-! ### Slice Decomposition and Real / Trapdoor-Free Simulated Loops -/

/-- Decompose one salt slice `AnonCredQuery -> AnonCredOut` into `(hIss, hIssChal, hPad)` and the
Fiat-Shamir challenge table `hFs : ShowCommit -> F`. -/
@[expose] public def splitSlice4Equiv {F G₀ Gₜ Attr Ctx : Type} [Zero G₀] :
    (AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F) ≃
      ((Attr → NonZero G₀) × (Attr → F) × (ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)) ×
        (ShowCommit Attr G₀ Gₜ Ctx → F) where
  toFun s := ((fun attr => (s (.issue attr)).elem, fun attr => (s (.issue attr)).chal,
      fun inp => (s (.showChal inp)).elem),
    fun inp => (s (.showChal inp)).chal)
  invFun
    | ((hIss, hIssChal, hPad), hFs), .issue attr => ⟨hIss attr, hIssChal attr⟩
    | ((hIss, hIssChal, hPad), hFs), .showChal inp => ⟨hPad inp, hFs inp⟩
  left_inv s := by
    funext q
    cases q <;> rfl
  right_inv
    | ((_, _, _), _) => rfl

/-- Splice `(hIss, hIssChal, hPad, hFs)` onto salt slice `a` of ambient oracle `H0`. -/
@[expose] public noncomputable def splice4 {F G₀ Gₜ Salt Attr Ctx : Type} [Zero G₀] (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (hFs : ShowCommit Attr G₀ Gₜ Ctx → F) :
    Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F :=
  Function.extend (fun q => (a, q))
    (splitSlice4Equiv.symm ((hIss, hIssChal, hPad), hFs)) H₀

/-- Slice handler answering off-slice queries from `H0`, `.issue attr` from `(hIss, hIssChal)`,
and `.showChal inp` by querying `ShowCommit -> F` and pairing with `hPad`. -/
@[expose] public noncomputable def fsSliceHandler {F G₀ Gₜ Salt Attr Ctx : Type} [Zero G₀]
    [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀) :
    Salt × AnonCredQuery Attr G₀ Gₜ Ctx →
      ProbOracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F) (AnonCredOut G₀ F)
  | (a', q) =>
    if a' = a then
      match q with
      | .issue attr => pure ⟨hIss attr, hIssChal attr⟩
      | .showChal inp => (fun c => ⟨hPad inp, c⟩) <$> ProbOracleComp.query inp
    else pure (H₀ (a', q))

/-- Real candidate loop over the isolated `ShowCommit -> F` challenge oracle. -/
@[expose] public noncomputable def anonCredRealLoop
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq Attr]
    (sk : IssuerSK F) (g₁ : G₁) (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ℕ → List Attr → Option (State × G₀) →
      ProbOracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
        (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))
  | r, log, st => do
    match ← (B ⟨sk.pkOf g₁, a, st⟩).simulate (fsSliceHandler a H₀ hIss hIssChal hPad) with
    | .forge attr ctx pf =>
      if attr ∈ log then return none else return some ⟨attr, ctx, pf, log⟩
    | .issue attr u st' =>
      match r with
      | 0 => return none
      | r' + 1 =>
        let elem := ((sk.skX : F) + u * sk.skY) • (hIss attr).val
        anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B r' (attr :: log) (some (st', elem))

/-- Trapdoor-free Coron simulation loop: uses only `pk0 = skX * g0`, `pk`, and `skY` (never `skX`),
answering `.issue` queries when `coin attr != 0` via `rTbl attr * (pk0 + (u * skY) * g0)` and
accepting `.forge` candidates only when `coin attr = 0`. -/
@[expose] public noncomputable def anonCredSimLoop
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ]
    [DecidableEq Salt] [DecidableEq Attr] {q : ℕ}
    (g₀ : G₀) (hg₀ : g₀ ≠ 0) (pk0 : G₀) (pk : IssuerPK G₁) (skY : F)
    (target : NonZero G₀) (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ)
    (a : Salt) (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIssChal : Attr → F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ℕ → List Attr → Option (State × G₀) →
      ProbOracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
        (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))
  | r, log, st => do
    let hIss := coronHash g₀ hg₀ target coin rTbl
    match ← (B ⟨pk, a, st⟩).simulate (fsSliceHandler a H₀ hIss hIssChal hPad) with
    | .forge attr ctx pf =>
      if attr ∈ log then return none
      else if coin attr = 0 then return some ⟨attr, ctx, pf, log⟩
      else return none
    | .issue attr u st' =>
      match r with
      | 0 => return none
      | r' + 1 =>
        if coin attr = 0 then return none
        else
          let elem := (rTbl attr : F) • (pk0 + (u * skY) • g₀)
          anonCredSimLoop g₀ hg₀ pk0 pk skY target coin rTbl a H₀ hIssChal hPad B
            r' (attr :: log) (some (st', elem))

section RealLoopProps

private theorem run_simulate_fsSliceHandler {F G₀ Gₜ Salt Attr Ctx : Type} [Zero G₀]
    [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (hFs : ShowCommit Attr G₀ Gₜ Ctx → F) {α : Type}
    (p : ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F) α) :
    (p.simulate (fsSliceHandler a H₀ hIss hIssChal hPad)).run (fun inp => pure (hFs inp)) =
      p.run (fun x => pure (splice4 a H₀ hIss hIssChal hPad hFs x)) := by
  rw [run_simulate]
  refine congrArg p.run (funext fun ⟨a', q⟩ => ?_)
  by_cases ha : a' = a
  · subst ha
    cases q with
    | issue attr =>
      simp [fsSliceHandler, splice4, (Prod.mk_right_injective a').extend_apply, splitSlice4Equiv]
    | showChal inp =>
      simp [fsSliceHandler, splice4, (Prod.mk_right_injective a').extend_apply, splitSlice4Equiv]
  · have hnot : ¬ ∃ q', (a, q') = (a', q) := fun ⟨_, hq⟩ => ha (congrArg Prod.fst hq).symm
    simp [fsSliceHandler, splice4, ha, Function.extend_apply' _ _ _ hnot]

private theorem isQueryBounded_simulate_fsSliceHandler {F G₀ Gₜ Salt Attr Ctx : Type} [Zero G₀]
    [DecidableEq Salt] (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀) {α : Type}
    (p : ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F) α) :
    ∀ {n : ℕ}, p.IsQueryBounded n →
      (p.simulate (fsSliceHandler a H₀ hIss hIssChal hPad)).IsQueryBounded n := by
  induction p using ProbOracleComp.induction with
  | pure x => intro n _; exact .pure x n
  | sample_bind k cont ih =>
    intro n hp
    have hcont := (OracleComp.IsCostBounded.liftBind_iff.mp hp).2
    rw [simulate_bind, simulate_sample]
    simpa only [Nat.zero_add] using (IsQueryBounded.sample (ProbComp.unifFin k)).bind fun i =>
      ih i (by simpa using hcont i)
  | query_bind x cont ih =>
    intro n hp
    obtain ⟨hcost, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    simp only [Sum.elim_inr] at hcost hcont
    rw [simulate_bind, simulate_query]
    have h1 : (fsSliceHandler a H₀ hIss hIssChal hPad x).IsQueryBounded 1 := by
      rcases x with ⟨a', q⟩
      unfold fsSliceHandler
      dsimp only
      split_ifs
      · cases q with
        | issue _ => exact .pure _ 1
        | showChal inp =>
          dsimp only
          rw [map_eq_bind_pure_comp]
          exact (IsQueryBounded.query inp).bind (m := 0) fun c =>
            .pure ({ elem := hPad inp, chal := c } : AnonCredOut G₀ F) 0
      · exact .pure _ 1
    exact (h1.bind fun v => ih v (by simpa using hcont v)).mono (by omega)

variable {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- `anonCredRealLoop` makes at most `(r + 1) * T` challenge queries. -/
public theorem isQueryBounded_anonCredRealLoop [DecidableEq Salt] [DecidableEq Attr] {T : ℕ}
    (sk : IssuerSK F) (g₁ : G₁) (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)),
      (anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B r log st).IsQueryBounded ((r + 1) * T)
  | 0, log, st => by
    unfold anonCredRealLoop
    refine ((isQueryBounded_simulate_fsSliceHandler a H₀ hIss hIssChal hPad _ (hB _)).bind
      (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | forge attr _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ 0
    | issue _ _ _ => exact .pure _ 0
  | r' + 1, log, st => by
    unfold anonCredRealLoop
    have hle : T + (r' + 1) * T ≤ (r' + 2) * T := by
      have : (r' + 2) * T = T + (r' + 1) * T := by ring
      omega
    refine ((isQueryBounded_simulate_fsSliceHandler a H₀ hIss hIssChal hPad _ (hB _)).bind
      (m := (r' + 1) * T) fun resp => ?_).mono hle
    cases resp with
    | forge attr _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ _
    | issue attr u st' =>
      exact isQueryBounded_anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad hB r' (attr :: log) _

/-- Running `anonCredForgeLoop` against `splice4` equals running `anonCredRealLoop` on `hFs`
followed by `anonCredVerifyCheck`. -/
public theorem run_forgeLoop_eq_realLoop [DecidableEq G₀] [DecidableEq Gₜ]
    [DecidableEq Salt] [DecidableEq Attr]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F) (a : Salt)
    (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀) (hFs : ShowCommit Attr G₀ Gₜ Ctx → F)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)),
      (anonCredForgeLoop pair g₁ sk a B r log st).run
          (fun x => pure (splice4 a H₀ hIss hIssChal hPad hFs x)) =
        (anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B r log st).run
          (fun inp => pure (hFs inp)) >>= fun candOpt =>
            pure (match candOpt with
              | none => false
              | some c => anonCredVerifyCheck pair g₁ (sk.pkOf g₁) (hIss c.attr).val
                  (hFs (c.proof.commitOf c.attr c.ctx)) c.proof)
  | r, log, st => by
    rw [anonCredForgeLoop, anonCredRealLoop, run_bind, run_bind, bind_assoc,
      run_simulate_fsSliceHandler]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp [hmem]
      · simp [hmem, splice4, (Prod.mk_right_injective a).extend_apply, splitSlice4Equiv]
    | issue attr u st' =>
      cases r with
      | zero => simp
      | succ r' =>
        simp only [run_bind, run_query, pure_bind, splice4,
          (Prod.mk_right_injective a).extend_apply, splitSlice4Equiv, Equiv.coe_fn_symm_mk]
        exact run_forgeLoop_eq_realLoop pair g₁ sk a H₀ hIss hIssChal hPad hFs B r'
          (attr :: log) (some (st', ((sk.skX : F) + u * sk.skY) • (hIss attr).val))

end RealLoopProps

/-! ### Coupled Derandomization and Agreement Invariant -/

section Coupling

/-- Candidate component of a `runWithAnswers` execution of `memoHandler`. -/
public abbrev memoCandOf {α σ γ : Type} (out : (α × σ) × γ) : α :=
  (runWithAnswersOutput out).1

/-- Issuance-log invariant preserved along every path of a derandomized real forgery loop. -/
@[expose] public def RealLoopInv {F G₀ Gₜ Attr Ctx : Type} [Field F] [DecidableEq G₀]
    [DecidableEq Gₜ] [DecidableEq Attr] [DecidableEq Ctx] (q : ℕ) (logPrefix : List Attr)
    (det : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))) : Prop :=
  ∀ (st : MemoState (ShowCommit Attr G₀ Gₜ Ctx) F) (answers : List F) cand,
    memoCandOf (runWithAnswers 0 ((OracleComp.interpret memoHandler det).run st) answers) =
      some cand →
    (∀ a ∈ logPrefix, a ∈ cand.log) ∧ cand.attr ∉ cand.log ∧ cand.log.length ≤ q

/-- Pointwise agreement invariant on a coupled pair `(detReal, detSim)`: `detReal` preserves
the issuance log invariant (`attr not in log`, `log.length <= q`), and whenever `coin` is good on
the resulting candidate, `detSim` has the exact same `memoHandler` execution trace as `detReal`. -/
@[expose] public def MemoAgreedOn {F G₀ Gₜ Attr Ctx : Type} [Field F] [DecidableEq G₀]
    [DecidableEq Gₜ] [DecidableEq Attr] [DecidableEq Ctx] {q : ℕ} (coin : Attr → Fin (2 * q + 1))
    (logPrefix : List Attr)
    (detReal detSim : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))) : Prop :=
  RealLoopInv q logPrefix detReal ∧
    ∀ (st : MemoState (ShowCommit Attr G₀ Gₜ Ctx) F) (answers : List F) cand,
      memoCandOf (runWithAnswers 0 ((OracleComp.interpret memoHandler detReal).run st) answers) =
        some cand →
      coin cand.attr = 0 → (∀ a ∈ cand.log, coin a ≠ 0) →
      runWithAnswers 0 ((OracleComp.interpret memoHandler detSim).run st) answers =
        runWithAnswers 0 ((OracleComp.interpret memoHandler detReal).run st) answers

private theorem memoHandler_run_some {Key Val : Type} [DecidableEq Key] (k : Key)
    (st : MemoState Key Val) (entry : Val × ℕ) (hlu : st.table.lookup k = some entry) :
    (memoHandler k).run st = pure (entry.1, st) := by
  simp [memoHandler, StateT.run, hlu]

private theorem memoHandler_run_none {Key Val : Type} [DecidableEq Key] (k : Key)
    (st : MemoState Key Val) (hlu : st.table.lookup k = none) :
    (memoHandler k).run st =
      (fun v => (v, ⟨(k, v, st.count) :: st.table, st.count + 1⟩)) <$>
        OracleComp.query (spec := fun _ : Key => Val) k := by
  simp [memoHandler, StateT.run, hlu]

private theorem realLoopInv_liftBind {F G₀ Gₜ Attr Ctx : Type} [Field F] [DecidableEq G₀]
    [DecidableEq Gₜ] [DecidableEq Attr] [DecidableEq Ctx] (q : ℕ) (logPrefix : List Attr)
    (inp : ShowCommit Attr G₀ Gₜ Ctx)
    (f : F → OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F)))
    (hf : ∀ c, RealLoopInv q logPrefix (f c)) :
    RealLoopInv q logPrefix (OracleComp.query (spec := fun _ => F) inp >>= f) := by
  intro st answers cand hcand
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind] at hcand
  cases hlu : st.table.lookup inp with
  | some entry =>
    rw [memoHandler_run_some inp st entry hlu, pure_bind] at hcand
    exact hf entry.1 st answers cand hcand
  | none =>
    rw [memoHandler_run_none inp st hlu, runWithAnswers_bind, runWithAnswers_map_query] at hcand
    simp only [memoCandOf, runWithAnswersOutput, List.length_singleton, List.drop_one] at hcand
    exact hf (answers.headD 0)
      ⟨(inp, answers.headD 0, st.count) :: st.table, st.count + 1⟩ answers.tail cand hcand

private theorem memoAgreedOn_liftBind {F G₀ Gₜ Attr Ctx : Type} [Field F] [DecidableEq G₀]
    [DecidableEq Gₜ] [DecidableEq Attr] [DecidableEq Ctx] {q : ℕ}
    (coin : Attr → Fin (2 * q + 1)) (logPrefix : List Attr) (inp : ShowCommit Attr G₀ Gₜ Ctx)
    (f₁ f₂ : F → OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F)))
    (hf : ∀ c, MemoAgreedOn coin logPrefix (f₁ c) (f₂ c)) :
    MemoAgreedOn coin logPrefix
      (OracleComp.query (spec := fun _ => F) inp >>= f₁)
      (OracleComp.query (spec := fun _ => F) inp >>= f₂) := by
  refine ⟨realLoopInv_liftBind q logPrefix inp f₁ fun c => (hf c).1,
    fun st answers cand hcand hc0 hall => ?_⟩
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind] at hcand ⊢
  cases hlu : st.table.lookup inp with
  | some entry =>
    rw [memoHandler_run_some inp st entry hlu, pure_bind] at hcand ⊢
    exact (hf entry.1).2 st answers cand hcand hc0 hall
  | none =>
    rw [memoHandler_run_none inp st hlu, runWithAnswers_bind, runWithAnswers_map_query] at hcand
    simp only [memoCandOf, runWithAnswersOutput, List.length_singleton, List.drop_one] at hcand
    rw [memoHandler_run_none inp st hlu, runWithAnswers_bind, runWithAnswers_bind,
      runWithAnswers_map_query, List.length_singleton, List.drop_one, (hf (answers.headD 0)).2
      ⟨(inp, answers.headD 0, st.count) :: st.table, st.count + 1⟩ answers.tail cand hcand hc0 hall]

private theorem realLoopInv_pure_none {F G₀ Gₜ Attr Ctx : Type} [Field F] [DecidableEq G₀]
    [DecidableEq Gₜ] [DecidableEq Attr] [DecidableEq Ctx] (q : ℕ) (log : List Attr) :
    RealLoopInv q log
      (pure none : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
        (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))) := by
  intro _ _ _ hc
  simp [memoCandOf, runWithAnswersOutput] at hc

private theorem realLoopInv_pure_some {F G₀ Gₜ Attr Ctx : Type} [Field F] [DecidableEq G₀]
    [DecidableEq Gₜ] [DecidableEq Attr] [DecidableEq Ctx] {q : ℕ} {log : List Attr}
    (attr : Attr) (ctx : Ctx) (pf : ShowProof G₀ Gₜ F) (hmem : attr ∉ log) (hlen : log.length ≤ q) :
    RealLoopInv q log (pure (some ⟨attr, ctx, pf, log⟩)) := by
  intro _ _ cand hc
  simp only [OracleComp.interpret_pure, StateT.run_pure, runWithAnswers_pure, memoCandOf,
    runWithAnswersOutput, Option.some.injEq] at hc
  subst hc
  exact ⟨fun _ ha => ha, hmem, hlen⟩

private theorem realLoopInv_of_cons {F G₀ Gₜ Attr Ctx : Type} [Field F] [DecidableEq G₀]
    [DecidableEq Gₜ] [DecidableEq Attr] [DecidableEq Ctx] {q : ℕ} {attr : Attr} {log : List Attr}
    {d : OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
      (Option (ForgeCandidate Attr Ctx G₀ Gₜ F))}
    (h : RealLoopInv q (attr :: log) d) : RealLoopInv q log d :=
  fun stM ans cand hc =>
    let ⟨hsub, hnot, hle⟩ := h stM ans cand hc
    ⟨fun x hx => hsub x (List.mem_cons_of_mem attr hx), hnot, hle⟩

private theorem coron_issue_elem_eq {F G₀ Attr : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    {q : ℕ} (g₀ : G₀) (hg₀ : g₀ ≠ 0) (sk : IssuerSK F)
    (target : NonZero G₀) (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ)
    (attr : Attr) (u : F) (hcoin : coin attr ≠ 0) :
    ((sk.skX : F) + u * sk.skY) • (coronHash g₀ hg₀ target coin rTbl attr).val =
      (rTbl attr : F) • ((sk.skX : F) • g₀ + (u * sk.skY) • g₀) := by
  simp only [coronHash, hcoin, ↓reduceIte, smul_add, ← mul_smul]
  rw [← add_smul]
  congr 1
  ring

variable {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Salt] [DecidableEq Attr]

/-- Every deterministic candidate tree in the support of `derandomize (anonCredRealLoop ...)`
satisfies the freshness and issuance-log-length invariant `RealLoopInv q log`. -/
private theorem mem_support_derandomize_realLoop_inv [DecidableEq G₀] [DecidableEq Gₜ]
    [DecidableEq Ctx] (q : ℕ) (sk : IssuerSK F) (g₁ : G₁)
    (a : Salt) (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIss : Attr → NonZero G₀) (hIssChal : Attr → F)
    (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)), log.length + r ≤ q →
      ∀ d ∈ (ProbComp.eval (derandomize (anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B
          r log st))).support,
        RealLoopInv q log d
  | r, log, st, hlen => by
    unfold derandomize
    rw [anonCredRealLoop, derandomizeCont_bind]
    refine mem_support_derandomizeCont_pred (RealLoopInv q log)
      (realLoopInv_liftBind q log) _ _ fun resp d hd => ?_
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp only [hmem, ↓reduceIte, derandomizeCont_pure, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hd
        exact hd ▸ realLoopInv_pure_none q log
      · simp only [hmem, ↓reduceIte, derandomizeCont_pure, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hd
        exact hd ▸ realLoopInv_pure_some attr ctx pf hmem (by omega)
    | issue attr u st' =>
      cases r with
      | zero =>
        simp only [derandomizeCont_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
        exact hd ▸ realLoopInv_pure_none q log
      | succ r' =>
        exact realLoopInv_of_cons (mem_support_derandomize_realLoop_inv q sk g₁ a H₀ hIss hIssChal
          hPad B r' (attr :: log) _ (by simp; omega) d hd)

/-- Coupled derandomization of `anonCredRealLoop` and `anonCredSimLoop` at a fixed Coron coin
table `coin`. -/
@[expose] public noncomputable def coupleLoop {q : ℕ} (g₀ : G₀) (hg₀ : g₀ ≠ 0) (sk : IssuerSK F)
    (g₁ : G₁) (target : NonZero G₀) (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ)
    (a : Salt) (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIssChal : Attr → F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ℕ → List Attr → Option (State × G₀) →
      ProbComp (OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
        (Option (ForgeCandidate Attr Ctx G₀ Gₜ F)) ×
        OracleComp (fun _ : ShowCommit Attr G₀ Gₜ Ctx => F)
          (Option (ForgeCandidate Attr Ctx G₀ Gₜ F)))
  | r, log, st =>
    let hIss := coronHash g₀ hg₀ target coin rTbl
    derandomizePairCont
      ((B ⟨sk.pkOf g₁, a, st⟩).simulate (fsSliceHandler a H₀ hIss hIssChal hPad)) fun resp =>
      match resp with
      | .forge attr ctx pf =>
        if attr ∈ log then pure (pure none, pure none)
        else if coin attr = 0 then
          pure (pure (some ⟨attr, ctx, pf, log⟩), pure (some ⟨attr, ctx, pf, log⟩))
        else pure (pure (some ⟨attr, ctx, pf, log⟩), pure none)
      | .issue attr u st' =>
        match r with
        | 0 => pure (pure none, pure none)
        | r' + 1 =>
          if coin attr = 0 then
            let elem := ((sk.skX : F) + u * sk.skY) • (hIss attr).val
            (fun d => (d, pure none)) <$>
              derandomize (anonCredRealLoop sk g₁ a H₀ hIss hIssChal hPad B r' (attr :: log)
                (some (st', elem)))
          else
            let elem := ((sk.skX : F) + u * sk.skY) • (hIss attr).val
            coupleLoop g₀ hg₀ sk g₁ target coin rTbl a H₀ hIssChal hPad B r' (attr :: log)
              (some (st', elem))

/-- First marginal of `coupleLoop` equals `derandomize (anonCredRealLoop ...)`. -/
public theorem eval_coupleLoop_fst {q : ℕ} (g₀ : G₀) (hg₀ : g₀ ≠ 0) (sk : IssuerSK F)
    (g₁ : G₁) (target : NonZero G₀) (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ)
    (a : Salt) (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIssChal : Attr → F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)),
      ProbComp.eval (Prod.fst <$> coupleLoop g₀ hg₀ sk g₁ target coin rTbl a H₀ hIssChal hPad B
          r log st) =
        ProbComp.eval (derandomize (anonCredRealLoop sk g₁ a H₀
          (coronHash g₀ hg₀ target coin rTbl) hIssChal hPad B r log st))
  | r, log, st => by
    rw [coupleLoop, eval_derandomizePairCont_fst]
    unfold derandomize
    rw [anonCredRealLoop, derandomizeCont_bind]
    refine eval_derandomizeCont_congr _ _ _ fun resp => ?_
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp [hmem]
      · by_cases hc : coin attr = 0 <;> simp [hmem, hc]
    | issue attr u st' =>
      cases r with
      | zero => simp
      | succ r' =>
        by_cases hc : coin attr = 0
        · simp [hc]
        · simpa [hc, derandomize] using eval_coupleLoop_fst g₀ hg₀ sk g₁ target coin rTbl a H₀
            hIssChal hPad B r' (attr :: log) _

/-- Second marginal of `coupleLoop` equals `derandomize (anonCredSimLoop ...)`. -/
public theorem eval_coupleLoop_snd {q : ℕ} (g₀ : G₀) (hg₀ : g₀ ≠ 0) (sk : IssuerSK F)
    (g₁ : G₁) (target : NonZero G₀) (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ)
    (a : Salt) (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIssChal : Attr → F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)),
      ProbComp.eval (Prod.snd <$> coupleLoop g₀ hg₀ sk g₁ target coin rTbl a H₀ hIssChal hPad B
          r log st) =
        ProbComp.eval (derandomize (anonCredSimLoop (q := q) g₀ hg₀ ((sk.skX : F) • g₀)
          (sk.pkOf g₁) sk.skY target coin rTbl a H₀ hIssChal hPad B r log st))
  | r, log, st => by
    rw [coupleLoop, eval_derandomizePairCont_snd]
    unfold derandomize
    rw [anonCredSimLoop, derandomizeCont_bind]
    refine eval_derandomizeCont_congr _ _ _ fun resp => ?_
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp [hmem]
      · by_cases hc : coin attr = 0 <;> simp [hmem, hc]
    | issue attr u st' =>
      cases r with
      | zero => simp
      | succ r' =>
        by_cases hc : coin attr = 0
        · simp only [hc, ↓reduceIte, ProbComp.eval_map, PMF.map_comp, Function.comp_def,
            derandomizeCont_pure, ProbComp.eval_pure]
          exact PMF.map_const _ _
        · simp only [hc, ↓reduceIte]
          rw [coron_issue_elem_eq g₀ hg₀ sk target coin rTbl attr u hc]
          exact eval_coupleLoop_snd g₀ hg₀ sk g₁ target coin rTbl a H₀ hIssChal hPad B
            r' (attr :: log) _

/-- Every pair `(detReal, detSim)` in the support of `coupleLoop` satisfies `MemoAgreedOn`. -/
public theorem mem_support_coupleLoop_agreed [DecidableEq G₀] [DecidableEq Gₜ] [DecidableEq Ctx]
    {q : ℕ} (g₀ : G₀) (hg₀ : g₀ ≠ 0) (sk : IssuerSK F)
    (g₁ : G₁) (target : NonZero G₀) (coin : Attr → Fin (2 * q + 1)) (rTbl : Attr → Fˣ)
    (a : Salt) (H₀ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (hIssChal : Attr → F) (hPad : ShowCommit Attr G₀ Gₜ Ctx → NonZero G₀)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)), log.length + r ≤ q →
      ∀ d₁ d₂, (d₁, d₂) ∈ (ProbComp.eval (coupleLoop g₀ hg₀ sk g₁ target coin rTbl a H₀
          hIssChal hPad B r log st)).support →
        MemoAgreedOn coin log d₁ d₂
  | r, log, st, hlen => by
    rw [coupleLoop]
    refine mem_support_derandomizePairCont_rel (MemoAgreedOn coin log)
      (memoAgreedOn_liftBind coin log) _ _ fun resp d₁ d₂ hd => ?_
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp only [hmem, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        exact ⟨realLoopInv_pure_none q log, fun _ _ _ _ _ _ => rfl⟩
      · by_cases hc0 : coin attr = 0
        · simp only [hmem, hc0, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          exact ⟨realLoopInv_pure_some attr ctx pf hmem (by omega), fun _ _ _ _ _ _ => rfl⟩
        · simp only [hmem, hc0, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          refine ⟨realLoopInv_pure_some attr ctx pf hmem (by omega), fun _ _ cand hc hca _ => ?_⟩
          simp only [OracleComp.interpret_pure, StateT.run_pure, runWithAnswers_pure, memoCandOf,
            runWithAnswersOutput, Option.some.injEq] at hc
          subst hc
          exact False.elim (hc0 hca)
    | issue attr u st' =>
      cases r with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        exact ⟨realLoopInv_pure_none q log, fun _ _ _ _ _ _ => rfl⟩
      | succ r' =>
        by_cases hc0 : coin attr = 0
        · simp only [hc0, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at hd
          obtain ⟨d, hd', heq⟩ := hd
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hinv := mem_support_derandomize_realLoop_inv q sk g₁ a H₀
            (coronHash g₀ hg₀ target coin rTbl) hIssChal hPad B r' (attr :: log) _
            (by simp; omega) d hd'
          refine ⟨realLoopInv_of_cons hinv, fun stM ans cand hc _ hall => ?_⟩
          obtain ⟨hsub, _, _⟩ := hinv stM ans cand hc
          exact False.elim (hall attr (hsub attr (List.mem_cons_self ..)) hc0)
        · simp only [hc0, ↓reduceIte] at hd
          obtain ⟨hinv, hagree⟩ := mem_support_coupleLoop_agreed g₀ hg₀ sk g₁ target coin rTbl
            a H₀ hIssChal hPad B r' (attr :: log) _ (by simp; omega) d₁ d₂ hd
          exact ⟨realLoopInv_of_cons hinv, hagree⟩

end Coupling

end Cslib.Crypto.AIROM.SaltedAnonCred
