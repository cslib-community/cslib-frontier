/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.JointStateExecCut
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.RealizePPT

/-!
# Stateless query reindexing and bisimulation for joint-state `SyncSig`

Internal-namespace (`Cslib.Crypto.Protocols.UC.SyncSigJUC`) helpers supporting the joint-state
`SyncSig` execution-cut modules:

* `SyncSigJUC.{reindexProto, reindexSim, mapExec, liftEnv, reindexIdeal}`: stateless
  reply-preserving query-reindexing wrappers on protocols, adversaries, execution programs,
  environments, and ideal functionalities.
* Strict-PPT and request-cost preservation (`reindexProto_isPPT`, `reindexSim_isPPT`,
  `liftEnv_isPPT`, `liftEnv_hasPolyRequestCost`), exact execution equations
  (`eval_exec_reindexProto`, `mapExec_absorb_reindexSim`, `mapExec_run_ideal`),
  `ProtocolCap` / `RepliesFitOn` pullback (`protocolCap_reindexProto`,
  `mapExec_repliesFitOn_ideal`), and pure-step `IdealFunctionality` bisimulation under
  `QueriesSatisfy` (`pure_ideal_bisim`).

All definitions live in this library's fixed-party, static-corruption, pull-only word-port UC model
(`#6043`, `#10521`); no equivalence with interactive Turing machine UC [Canetti2020] is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

section Combinators

variable {n : ℕ} {I₁ I₂ O N₁ N₂ R Q₁ Q₂ J₁ J₂ RJ B₁ B₂ BR α : Type}

/-- Stateless query-reindexing wrapper on a protocol (preserving party outputs and net replies). -/
@[expose] def SyncSigJUC.reindexProto (fIn : I₁ → I₂) (fNet : N₁ → N₂)
    (P : Protocol n I₂ O N₂ R) : Protocol n I₁ O N₁ R :=
  fun κ C =>
    { State := (P κ C).State
      init := (P κ C).init
      handle
        | .inl (i, x) => (P κ C).handle (.inl (i, fIn x))
        | .inr nq => (P κ C).handle (.inr (fNet nq)) }

/-- Stateless query-reindexing wrapper on an adversary (preserving both reply types). -/
@[expose] def SyncSigJUC.reindexSim (fQ : Q₁ → Q₂) (gJ : J₂ → J₁)
    (S : Adversary n Q₂ R J₂ RJ) : Adversary n Q₁ R J₁ RJ :=
  fun κ C =>
    { State := (S κ C).State
      init := (S κ C).init
      handle := fun q s =>
        ProbOracleComp.simulate (fun j => queryNet (gJ j)) (((S κ C).handle (fQ q)).run s) }

/-- Translate an execution program's party and adversary queries while keeping replies unchanged. -/
@[expose] def SyncSigJUC.mapExec (fIn : I₁ → I₂) (fQ : Q₁ → Q₂)
    (prog : ProbOracleComp (execSpec n I₁ O Q₁ R) α) :
    ProbOracleComp (execSpec n I₂ O Q₂ R) α :=
  ProbOracleComp.simulate (OracleComp.sumHandler
    (fun pq => ProbOracleComp.query (spec := execSpec n I₂ O Q₂ R) (.inl (pq.1, fIn pq.2)))
    (fun q => ProbOracleComp.query (spec := execSpec n I₂ O Q₂ R) (.inr (fQ q)))) prog

/-- Lift an environment along `SyncSigJUC.mapExec`. -/
@[expose] def SyncSigJUC.liftEnv (fIn : I₁ → I₂) (fQ : Q₁ → Q₂)
    (Z : Environment n I₁ O Q₁ R) : Environment n I₂ O Q₂ R :=
  fun κ z => SyncSigJUC.mapExec fIn fQ (Z κ z)

/-- Pull back an `IdealFunctionality` along query maps `(fIn, fB)`. -/
@[expose] def SyncSigJUC.reindexIdeal (fIn : I₁ → I₂) (fB : B₁ → B₂)
    (F : IdealFunctionality n I₂ O B₂ BR) : IdealFunctionality n I₁ O B₁ BR where
  State := F.State
  init := F.init
  onInput i x := F.onInput i (fIn x)
  onBackdoor b := F.onBackdoor (fB b)

private theorem mapExec_sample_bind {β : Type} (fIn : I₁ → I₂) (fQ : Q₁ → Q₂)
    (d : ProbComp β) (k : β → ProbOracleComp (execSpec n I₁ O Q₁ R) α) :
    SyncSigJUC.mapExec fIn fQ (ProbOracleComp.sample d >>= k) =
      ProbOracleComp.sample d >>= fun a => SyncSigJUC.mapExec fIn fQ (k a) := by
  simp only [SyncSigJUC.mapExec, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]

private theorem mapExec_party_bind (fIn : I₁ → I₂) (fQ : Q₁ → Q₂) (i : Fin n) (x : I₁)
    (k : Option O → ProbOracleComp (execSpec n I₁ O Q₁ R) α) :
    SyncSigJUC.mapExec fIn fQ (ProbOracleComp.query
        (spec := execSpec n I₁ O Q₁ R) (.inl (i, x)) >>= k) =
      ProbOracleComp.query (spec := execSpec n I₂ O Q₂ R) (.inl (i, fIn x)) >>=
        fun r => SyncSigJUC.mapExec fIn fQ (k r) := by
  simp only [SyncSigJUC.mapExec, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    OracleComp.sumHandler]

private theorem mapExec_adv_bind (fIn : I₁ → I₂) (fQ : Q₁ → Q₂) (q : Q₁)
    (k : R → ProbOracleComp (execSpec n I₁ O Q₁ R) α) :
    SyncSigJUC.mapExec fIn fQ (ProbOracleComp.query
        (spec := execSpec n I₁ O Q₁ R) (.inr q) >>= k) =
      ProbOracleComp.query (spec := execSpec n I₂ O Q₂ R) (.inr (fQ q)) >>=
        fun r => SyncSigJUC.mapExec fIn fQ (k r) := by
  simp only [SyncSigJUC.mapExec, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    OracleComp.sumHandler]

private theorem runFrom_reindex_eq {S : Type} (fIn : I₁ → I₂) (fQ : Q₁ → Q₂)
    (i₁ i₂ : ProbComp S)
    (hd₁ : ∀ q, StateT S (ProbOracleComp OracleSpec.empty) (execSpec n I₁ O Q₁ R q))
    (hd₂ : ∀ q, StateT S (ProbOracleComp OracleSpec.empty) (execSpec n I₂ O Q₂ R q))
    (hP : ∀ i x s, (hd₁ (.inl (i, x))).run s = (hd₂ (.inl (i, fIn x))).run s)
    (hQ : ∀ q s, (hd₁ (.inr q)).run s = (hd₂ (.inr (fQ q))).run s)
    (prog : ProbOracleComp (execSpec n I₁ O Q₁ R) α) (s : S) :
    (Machine.mk S i₁ hd₁).runFrom prog s =
      (Machine.mk S i₂ hd₂).runFrom (SyncSigJUC.mapExec fIn fQ prog) s := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    rw [mapExec_sample_bind]
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
    exact bind_congr fun a => ih a s
  | query_bind q _ ih =>
    rcases q with ⟨i, x⟩ | q
    · rw [mapExec_party_bind]
      simp only [Machine.runFrom_bind, Machine.runFrom_query, hP]
      exact bind_congr fun y => ih y.1 y.2
    · rw [mapExec_adv_bind]
      simp only [Machine.runFrom_bind, Machine.runFrom_query, hQ]
      exact bind_congr fun y => ih y.1 y.2

private theorem repliesFitOn_reindex_of_handle {b L : ℕ} {σ S : Type}
    {p₁ : WordPort (Fin n × I₁) (Option O)} {p₂ : WordPort (Fin n × I₂) (Option O)}
    {c₁ : WordPort Q₁ R} {c₂ : WordPort Q₂ R}
    (hp : p₁.reply = p₂.reply) (hc : c₁.reply = c₂.reply)
    (fIn : I₁ → I₂) (fQ : Q₁ → Q₂) (i₁ i₂ : ProbComp S)
    (hd₁ : ∀ q, StateT S (ProbOracleComp OracleSpec.empty) (execSpec n I₁ O Q₁ R q))
    (hd₂ : ∀ q, StateT S (ProbOracleComp OracleSpec.empty) (execSpec n I₂ O Q₂ R q))
    (hP : ∀ i x s, (hd₁ (.inl (i, x))).run s = (hd₂ (.inl (i, fIn x))).run s)
    (hQ : ∀ q s, (hd₁ (.inr q)).run s = (hd₂ (.inr (fQ q))).run s)
    (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp (execSpec n I₁ O Q₁ R) α) (s : S) (sO : σ)
    (hfit : RepliesFitOn ⟨S, i₂, hd₂⟩ WordInterface.empty (WordInterface.exec p₂ c₂)
      b L o (SyncSigJUC.mapExec fIn fQ prog) s sO) :
    RepliesFitOn ⟨S, i₁, hd₁⟩ WordInterface.empty (WordInterface.exec p₁ c₁) b L o prog s sO := by
  let M₁ : Machine OracleSpec.empty (execSpec n I₁ O Q₁ R) := ⟨S, i₁, hd₁⟩
  let M₂ : Machine OracleSpec.empty (execSpec n I₂ O Q₂ R) := ⟨S, i₂, hd₂⟩
  change RepliesFitOn M₂ _ _ _ _ _ _ s sO at hfit
  change RepliesFitOn M₁ _ _ _ _ _ _ s sO
  induction prog generalizing s sO with
  | pure a => exact .pure (m := M₁) a s sO
  | liftBind op cont ih =>
    rcases op with k | (⟨i, x⟩ | q)
    · have hf : RepliesFitOn M₂ WordInterface.empty (WordInterface.exec p₂ c₂) b L o
          (.liftBind (.inl k) (fun a => SyncSigJUC.mapExec fIn fQ (cont a))) s sO := by
        rwa [show SyncSigJUC.mapExec fIn fQ (.liftBind (.inl k) cont) =
            .liftBind (.inl k) (fun a => SyncSigJUC.mapExec fIn fQ (cont a)) from
          mapExec_sample_bind fIn fQ (ProbComp.unifFin k) cont] at hfit
      exact match hf with | .coin nx => .coin (m := M₁) fun a => ih a s sO (nx a)
    · have hf : RepliesFitOn M₂ WordInterface.empty (WordInterface.exec p₂ c₂) b L o
          (.liftBind (.inr (.inl (i, fIn x))) (fun r => SyncSigJUC.mapExec fIn fQ (cont r))) s sO :=
        by
        rwa [show SyncSigJUC.mapExec fIn fQ (.liftBind (.inr (.inl (i, x))) cont) =
            .liftBind (.inr (.inl (i, fIn x))) (fun r => SyncSigJUC.mapExec fIn fQ (cont r)) from
          mapExec_party_bind fIn fQ i x cont] at hfit
      exact match hf with
      | .query fits nx =>
        .query (m := M₁) (fun y hy => by
            have hy' : y ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith WordInterface.empty b
                ((hd₂ (.inl (i, fIn x))).run s)) sO).support := by rwa [← hP i x s]
            simpa only [WordInterface.exec, WordInterface.sum, WordInterface.net, hp] using
              fits y hy')
          (fun ⟨⟨r, s'⟩, sO'⟩ hy => ih r s' sO' (nx ⟨⟨r, s'⟩, sO'⟩ (by rwa [← hP i x s])))
    · have hf : RepliesFitOn M₂ WordInterface.empty (WordInterface.exec p₂ c₂) b L o
          (.liftBind (.inr (.inr (fQ q))) (fun r => SyncSigJUC.mapExec fIn fQ (cont r))) s sO := by
        rwa [show SyncSigJUC.mapExec fIn fQ (.liftBind (.inr (.inr q)) cont) =
            .liftBind (.inr (.inr (fQ q))) (fun r => SyncSigJUC.mapExec fIn fQ (cont r)) from
          mapExec_adv_bind fIn fQ q cont] at hfit
      exact match hf with
      | .query fits nx =>
        .query (m := M₁) (fun y hy => by
            have hy' : y ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith WordInterface.empty b
                ((hd₂ (.inr (fQ q))).run s)) sO).support := by rwa [← hQ q s]
            simpa only [WordInterface.exec, WordInterface.sum, WordInterface.net, hc] using
              fits y hy')
          (fun ⟨⟨r, s'⟩, sO'⟩ hy => ih r s' sO' (nx ⟨⟨r, s'⟩, sO'⟩ (by rwa [← hQ q s])))

private theorem mapExec_eq_self_of_queriesSatisfy {I Q : Type} (fQ : Q → Q)
    {prog : ProbOracleComp (execSpec n I O Q R) α}
    (h : prog.QueriesSatisfy fun | .inl _ => True | .inr q => fQ q = q) :
    SyncSigJUC.mapExec (fun x => x) fQ prog = prog := by
  induction prog using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind d k ih =>
    rw [mapExec_sample_bind]
    exact bind_congr fun a => ih a ((OracleComp.QueriesSatisfy.liftBind_iff.mp h).2 a)
  | query_bind q k ih =>
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    rcases q with ⟨i, x⟩ | q
    · rw [mapExec_party_bind]
      exact bind_congr fun r => ih r (hc r)
    · rw [mapExec_adv_bind, hq]
      exact bind_congr fun r => ih r (hc r)

private theorem mapExec_runFrom_eq (fIn : I₁ → I₂) (fQ : Q₁ → Q₂) (gJ : J₂ → J₁) (fJ : J₁ → J₂)
    (S : Machine (netSpec J₂ RJ) (netSpec Q₂ R)) (prog : ProbOracleComp (execSpec n I₁ O Q₁ R) α)
    (s : S.State) :
    SyncSigJUC.mapExec fIn fJ ((liftAdversary (n := n) (In := I₁) (Out := O)
        ⟨S.State, S.init, fun q t =>
          ProbOracleComp.simulate (fun j => queryNet (gJ j)) ((S.handle (fQ q)).run t)⟩).runFrom
        prog s) =
      SyncSigJUC.mapExec (fun x => x) (fJ ∘ gJ)
        ((liftAdversary (n := n) (In := I₂) (Out := O) S).runFrom
          (SyncSigJUC.mapExec fIn fQ prog) s) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [mapExec_sample_bind]
    exact bind_congr fun a => ih a s
  | query_bind q _ ih =>
    rcases q with ⟨i, x⟩ | q
    · simp only [Machine.runFrom_bind, Machine.runFrom_query, liftAdversary, Machine.liftRight,
        StateT.run_lift, bind_pure_comp, bind_map_left]
      exact bind_congr fun r => ih r s
    · have hlift {β : Type} (c : ProbOracleComp (netSpec J₂ RJ) β) :
          SyncSigJUC.mapExec fIn fJ (Machine.liftRightProgram (partySpec n I₁ O)
              (ProbOracleComp.simulate (fun j => queryNet (gJ j)) c)) =
            SyncSigJUC.mapExec (fun x => x) (fJ ∘ gJ)
              (Machine.liftRightProgram (partySpec n I₂ O) c) := by
        simp only [Machine.liftRightProgram, SyncSigJUC.mapExec, ProbOracleComp.simulate,
          OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
        exact congrArg (OracleComp.interpret · c) (funext fun | .inl _ => rfl | .inr _ => rfl)
      rw [mapExec_adv_bind]
      simp only [Machine.runFrom_bind, Machine.runFrom_query, liftAdversary, Machine.liftRight,
        SyncSigJUC.mapExec, ProbOracleComp.simulate_bind]
      exact (congrArg (· >>= _) (hlift _)).trans (bind_congr fun y => ih y.1 y.2)

private noncomputable def reindexEmptyPortMap :
    WordInterface.PortMap WordInterface.empty WordInterface.empty where
  queryMap q := q.elim
  replyBack q := q.elim
  channelMap c := c.elim
  wordMap c _ := c.elim
  replyMap c _ := c.elim
  channelMap_channel q := q.elim
  wordMap_request q := q.elim
  decodeReply_replyMap q := q.elim
  wordMap_poly := by
    have heq : (fun p : WordInterface.empty.Channel × List Bool => (p.1.elim : List Bool)) =
        fun _ => [] := funext fun p => p.1.elim
    change ComputableInPolyTime (fun p : WordInterface.empty.Channel × List Bool =>
      (p.1.elim : List Bool)) _ _
    rw [heq]
    exact ComputableInPolyTime.const []
  replyMap_poly := by
    have heq : (fun p : WordInterface.empty.Channel × List Bool => (p.1.elim : List Bool)) =
        fun _ => [] := funext fun p => p.1.elim
    change ComputableInPolyTime (fun p : WordInterface.empty.Channel × List Bool =>
      (p.1.elim : List Bool)) _ _
    rw [heq]
    exact ComputableInPolyTime.const []

private noncomputable def netPortMap {j₁ : WordPort J₁ RJ} {j₂ : WordPort J₂ RJ}
    (hdec : j₂.replyDecoder.decode = j₁.replyDecoder.decode)
    (gJ : J₂ → J₁) (hg : ComputableInPolyTime gJ j₂.query j₁.query) :
    WordInterface.PortMap (WordInterface.net j₂) (WordInterface.net j₁) where
  queryMap := gJ
  replyBack _ r := r
  channelMap _ := ()
  wordMap _ w := j₁.query (gJ (j₂.queryDecoder.decode w))
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request q := by
    change j₁.query (gJ (j₂.queryDecoder.decode (j₂.query q))) = j₁.query (gJ q)
    rw [j₂.queryDecoder.decode_enc]
  decodeReply_replyMap _ w := congrFun hdec w
  wordMap_poly := (hg.encoding_comp.comp j₂.queryDecoder.computableInPolyTime).comp (.snd _ _)
  replyMap_poly := .snd _ _

private theorem runFrom_bisim_of_queriesSatisfy {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (Rel : M₁.State → M₂.State → Prop) (qPred : ι → Prop)
    (hstep : ∀ q s₁ s₂, qPred q → Rel s₁ s₂ →
      ∃ r s₁' s₂', (M₁.handle q).run s₁ = pure (r, s₁') ∧
        (M₂.handle q).run s₂ = pure (r, s₂') ∧ Rel s₁' s₂')
    {prog : ProbOracleComp E α} (hp : prog.QueriesSatisfy qPred) :
    ∀ s₁ s₂, Rel s₁ s₂ → Prod.fst <$> M₁.runFrom prog s₁ = Prod.fst <$> M₂.runFrom prog s₂ := by
  induction prog using ProbOracleComp.induction with
  | pure _ => exact fun _ _ _ => rfl
  | sample_bind _ _ ih =>
    intro s₁ s₂ hrel
    simp only [Machine.runFrom_bind, Machine.runFrom_sample, map_bind, bind_map_left]
    exact bind_congr fun a => ih a ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 a) s₁ s₂ hrel
  | query_bind q _ ih =>
    intro s₁ s₂ hrel
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    obtain ⟨r, s₁', s₂', h1, h2, hrel'⟩ := hstep q s₁ s₂ hq hrel
    simp only [Machine.runFrom_bind, Machine.runFrom_query, h1, h2, pure_bind]
    exact ih r (hc r) s₁' s₂' hrel'

private theorem repliesFitOn_bisim_of_queriesSatisfy {ι σ : Type} {E : ι → Type} {b L : ℕ}
    (M₁ M₂ : Machine OracleSpec.empty E) (iE : WordInterface E)
    (Rel : M₁.State → M₂.State → Prop) (qPred : ι → Prop)
    (hstep : ∀ q s₁ s₂, qPred q → Rel s₁ s₂ →
      ∃ r s₁' s₂', (M₁.handle q).run s₁ = pure (r, s₁') ∧
        (M₂.handle q).run s₂ = pure (r, s₂') ∧ Rel s₁' s₂')
    (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    {prog : ProbOracleComp E α} (hp : prog.QueriesSatisfy qPred) {s₁ : M₁.State} {sO : σ}
    (hfit : RepliesFitOn M₁ WordInterface.empty iE b L o prog s₁ sO) :
    ∀ s₂, Rel s₁ s₂ → RepliesFitOn M₂ WordInterface.empty iE b L o prog s₂ sO := by
  induction hfit with
  | pure a _ _ => exact fun s₂ _ => .pure a s₂ _
  | coin _ ih =>
    exact fun s₂ hrel => .coin fun u =>
      ih u ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 u) s₂ hrel
  | @query q _ s₁ sO fits _ ih =>
    intro s₂ hrel
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    obtain ⟨r, s₁', s₂', h1, h2, hrel'⟩ := hstep q s₁ s₂ hq hrel
    have hmem : ((r, s₁'), sO) ∈ (ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith WordInterface.empty b ((M₁.handle q).run s₁)) sO).support := by
      rw [runWith_lowerWith_empty, h1, Machine.closeEval_pure, PMF.pure_map]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact .query_of_run_eq_pure q s₂ s₂' h2 (fits _ hmem) (ih _ hmem (hc r) s₂' hrel')

/-! ### Public transport theorems under `SyncSigJUC` -/

/-- `SyncSigJUC.reindexProto` preserves `Protocol.IsPPT` when both query maps are polytime and reply
encodings agree. -/
theorem SyncSigJUC.reindexProto_isPPT
    {p₁ : WordPort (Fin n × I₁) (Option O)} {p₂ : WordPort (Fin n × I₂) (Option O)}
    {n₁ : WordPort N₁ R} {n₂ : WordPort N₂ R}
    (hp : p₁.reply = p₂.reply) (hn : n₁.reply = n₂.reply)
    {fIn : I₁ → I₂} {fNet : N₁ → N₂}
    (hreqP : ComputableInPolyTime (fun x : Fin n × I₁ => (x.1, fIn x.2)) p₁.query p₂.query)
    (hreqN : ComputableInPolyTime fNet n₁.query n₂.query)
    {P : Protocol n I₂ O N₂ R} (hP : P.IsPPT p₂ n₂) :
    (SyncSigJUC.reindexProto fIn fNet P).IsPPT p₁ n₁ := by
  obtain ⟨cert⟩ := hP
  let wP (w : List Bool) :=
    p₂.query ((p₁.queryDecoder.decode w).1, fIn (p₁.queryDecoder.decode w).2)
  let wN (w : List Bool) := n₂.query (fNet (n₁.queryDecoder.decode w))
  have hwP := hreqP.encoding_comp.comp p₁.queryDecoder.computableInPolyTime
  have hwN := hreqN.encoding_comp.comp n₁.queryDecoder.computableInPolyTime
  let g (p : PPTParam n) (w : List Bool) := cert.growth p (wP w) + cert.growth p (wN w)
  have hgP : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length) (fun x => g x.1 x.2) :=
    (cert.growth_poly.comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (x.1, wP x.2)) _ _).polyBounded_length).add
      (cert.growth_poly.comp (by realize_ppt : ComputableInPolyTime
        (fun x : PPTParam n × List Bool => (x.1, wN x.2)) _ _).polyBounded_length)
  have had : ∀ {β : Type} (prog : ProbOracleComp OracleSpec.empty β),
      reindexEmptyPortMap.adapt prog = prog := fun prog => by
    rw [WordInterface.PortMap.adapt,
      show (fun j => reindexEmptyPortMap.replyBack j <$>
          ProbOracleComp.query (reindexEmptyPortMap.queryMap j)) = ProbOracleComp.query from
        funext fun j => j.elim, ProbOracleComp.simulate_query_self]
  have hstep : CertifiedStep cert WordInterface.empty g
      (fun p ch w st => wordHandle (SyncSigJUC.reindexProto fIn fNet P) WordInterface.empty
        (WordInterface.protocol p₁ n₁) cert.codec p (ch, w) st) :=
    CertifiedStep.byChannel (chOut := Unit ⊕ Unit) fun ch => by
    cases ch with
    | inl _ =>
      exact (CertifiedStep.adapt cert reindexEmptyPortMap _root_.id ComputableInPolyTime.id'
        (fun _ => rfl) (fun _ => rfl) (fun _ c => c.elim) (.inl ()) wP hwP
        (fun _ _ => Nat.le_add_right _ _)).congr fun p _ w st => by
        dsimp only [wordHandle, SyncSigJUC.reindexProto, WordInterface.protocol, WordInterface.sum,
          WordInterface.net, wP, id_eq]
        rw [had, p₂.queryDecoder.decode_enc]
        refine congrArg₂ Functor.map
          (funext fun res : Option O × (P p.secParam p.corrupted).State =>
            Prod.ext (congrArg (· res.1) hp) rfl) rfl
    | inr _ =>
      exact (CertifiedStep.adapt cert reindexEmptyPortMap _root_.id ComputableInPolyTime.id'
        (fun _ => rfl) (fun _ => rfl) (fun _ c => c.elim) (.inr ()) wN hwN
        (fun _ _ => Nat.le_add_left _ _)).congr fun p _ w st => by
        dsimp only [wordHandle, SyncSigJUC.reindexProto, WordInterface.protocol, WordInterface.sum,
          WordInterface.net, wN, id_eq]
        rw [had, n₂.queryDecoder.decode_enc]
        refine congrArg₂ Functor.map
          (funext fun res : R × (P p.secParam p.corrupted).State =>
            Prod.ext (congrArg (· res.1) hn) rfl) rfl
  exact ⟨⟨cert.codec, cert.init, hstep.ppt, cert.normalize, g, hgP,
    fun p req s res hr => hstep.preserve p req.1 req.2 s res hr⟩⟩

/-- `SyncSigJUC.reindexSim` preserves `Adversary.IsPPT` when both query maps are polytime and reply
decoders/encodings agree. -/
theorem SyncSigJUC.reindexSim_isPPT
    {j₁ : WordPort J₁ RJ} {j₂ : WordPort J₂ RJ} {c₁ : WordPort Q₁ R} {c₂ : WordPort Q₂ R}
    (hj : j₂.replyDecoder.decode = j₁.replyDecoder.decode) (hc : c₁.reply = c₂.reply)
    {fQ : Q₁ → Q₂} {gJ : J₂ → J₁}
    (hf : ComputableInPolyTime fQ c₁.query c₂.query)
    (hg : ComputableInPolyTime gJ j₂.query j₁.query)
    {S : Adversary n Q₂ R J₂ RJ} (hS : S.IsPPT j₂ c₂) :
    (SyncSigJUC.reindexSim fQ gJ S).IsPPT j₁ c₁ := by
  obtain ⟨cert⟩ := hS
  let wQ (w : List Bool) := c₂.query (fQ (c₁.queryDecoder.decode w))
  have hwQ := hf.encoding_comp.comp c₁.queryDecoder.computableInPolyTime
  let pm := netPortMap hj gJ hg
  let g (p : PPTParam n) (w : List Bool) := cert.growth p (wQ w)
  have hgP : PolyBounded (fun x : PPTParam n × List Bool =>
      (encProd (encPPTParam n) encBits x).length) (fun x => g x.1 x.2) :=
    cert.growth_poly.comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam n × List Bool => (x.1, wQ x.2)) _ _).polyBounded_length
  have hstep : CertifiedStep cert (WordInterface.net j₁) g
      (fun p ch w st => wordHandle (SyncSigJUC.reindexSim fQ gJ S) (WordInterface.net j₁)
        (WordInterface.net c₁) cert.codec p (ch, w) st) :=
    (CertifiedStep.adapt cert pm _root_.id ComputableInPolyTime.id'
    (fun _ => rfl) (fun _ => rfl) (fun p _ w => List.length_take_le p.replyBound w)
    () wQ hwQ (fun _ _ => le_rfl)).congr fun p _ w st => by
      dsimp only [wordHandle, SyncSigJUC.reindexSim, WordInterface.net, wQ, id_eq, pm, netPortMap,
        WordInterface.PortMap.adapt]
      rw [c₂.queryDecoder.decode_enc]
      refine congrArg₂ Functor.map
        (funext fun res : R × (S p.secParam p.corrupted).State =>
          Prod.ext (congrArg (· res.1) hc) rfl)
        (congrArg (ProbOracleComp.lowerWith (WordInterface.net j₁) p.replyBound) ?_)
      exact congrArg (ProbOracleComp.simulate · (((S p.secParam p.corrupted).handle _).run _))
        (funext fun _ => (id_map _).symm)
  exact ⟨⟨cert.codec, cert.init, hstep.ppt, cert.normalize, g, hgP,
    fun p req s res hr => hstep.preserve p req.1 req.2 s res hr⟩⟩

/-- `SyncSigJUC.liftEnv` preserves `Environment.IsPPT` when both query maps are polytime and reply
decoders agree. -/
theorem SyncSigJUC.liftEnv_isPPT
    {p₁ : WordPort (Fin n × I₁) (Option O)} {p₂ : WordPort (Fin n × I₂) (Option O)}
    {c₁ : WordPort Q₁ R} {c₂ : WordPort Q₂ R}
    (hp : p₁.replyDecoder.decode = p₂.replyDecoder.decode)
    (hc : c₁.replyDecoder.decode = c₂.replyDecoder.decode)
    {fIn : I₁ → I₂} {fQ : Q₁ → Q₂}
    (hreqP : ComputableInPolyTime (fun x : Fin n × I₁ => (x.1, fIn x.2)) p₁.query p₂.query)
    (hreqQ : ComputableInPolyTime fQ c₁.query c₂.query)
    {Z : Environment n I₁ O Q₁ R} (hZ : Z.IsPPT p₁ c₁) :
    (SyncSigJUC.liftEnv fIn fQ Z).IsPPT p₂ c₂ := by
  let pmP := netPortMap hp (fun x : Fin n × I₁ => (x.1, fIn x.2)) hreqP
  let pmC := netPortMap hc fQ hreqQ
  let pm : WordInterface.PortMap (WordInterface.exec p₁ c₁) (WordInterface.exec p₂ c₂) :=
    { queryMap := Sum.map (fun x => (x.1, fIn x.2)) fQ
      replyBack := fun | .inl _, r => r | .inr _, r => r
      channelMap := id
      wordMap := Sum.elim pmP.wordMap pmC.wordMap
      replyMap := fun _ w => w
      channelMap_channel := fun | .inl _ => rfl | .inr _ => rfl
      wordMap_request := fun
        | .inl x => pmP.wordMap_request x
        | .inr q => pmC.wordMap_request q
      decodeReply_replyMap := fun
        | .inl x, w => pmP.decodeReply_replyMap x w
        | .inr q, w => pmC.decodeReply_replyMap q w
      wordMap_poly := by
        have hP := hreqP.encoding_comp.comp p₁.queryDecoder.computableInPolyTime
        have hQ := hreqQ.encoding_comp.comp c₁.queryDecoder.computableInPolyTime
        have hcond : ComputableInPolyTime (fun x : (Unit ⊕ Unit) × List Bool => x.1.isLeft)
            (encProd (encFinite (Unit ⊕ Unit)) encBits) encBool :=
          (ComputableInPolyTime.of_finite Sum.isLeft).comp (.fst _ _)
        have hite := ComputableInPolyTime.ite' hcond (hP.comp (.snd _ _)) (hQ.comp (.snd _ _))
        have heq : (fun x : (Unit ⊕ Unit) × List Bool =>
              if x.1.isLeft then p₂.query ((p₁.queryDecoder.decode x.2).1,
                fIn (p₁.queryDecoder.decode x.2).2)
              else c₂.query (fQ (c₁.queryDecoder.decode x.2))) =
            fun x => Sum.elim pmP.wordMap pmC.wordMap x.1 x.2 :=
          funext fun ⟨ch, _⟩ => by rcases ch with ⟨⟩ | ⟨⟩ <;> rfl
        exact heq ▸ hite
      replyMap_poly := .snd _ _ }
  refine (WordInterface.isOraclePPTOn_lowerWith_adapt pm hZ (by realize_ppt)
    (fun e _ w => List.length_take_le e.replyBound w)).of_eq fun e => by
      refine congrArg (ProbOracleComp.lowerWith _ e.replyBound) ?_
      rw [WordInterface.PortMap.adapt, SyncSigJUC.liftEnv, SyncSigJUC.mapExec]
      refine congrArg (ProbOracleComp.simulate · (Z e.secParam e.aux)) (funext fun q => ?_)
      rcases q with ⟨_, _⟩ | _ <;> exact id_map _

/-- `SyncSigJUC.liftEnv` preserves `HasPolyRequestCost` under linear query-cost expansion `K`. -/
theorem SyncSigJUC.liftEnv_hasPolyRequestCost {fIn : I₁ → I₂} {fQ : Q₁ → Q₂}
    {p₁ : WordPort (Fin n × I₁) (Option O)} {p₂ : WordPort (Fin n × I₂) (Option O)}
    {c₁ : WordPort Q₁ R} {c₂ : WordPort Q₂ R} (K : ℕ)
    (hp : ∀ i x, (p₂.query (i, fIn x)).length + 1 ≤ ((p₁.query (i, x)).length + 1) * K)
    (hc : ∀ q, (c₂.query (fQ q)).length + 1 ≤ ((c₁.query q).length + 1) * K)
    {Z : Environment n I₁ O Q₁ R} (hZ : HasPolyRequestCost p₁ c₁ Z) :
    HasPolyRequestCost p₂ c₂ (SyncSigJUC.liftEnv fIn fQ Z) := by
  obtain ⟨B, hB, hZB⟩ := hZ
  refine ⟨fun x => B x * K, by realize_ppt, fun κ z => ?_⟩
  refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
    (cost := fun
      | .inl (i, x) => (p₂.query (i, fIn x)).length + 1
      | .inr q => (c₂.query (fQ q)).length + 1)
    (fun q => by rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.query _)
    ((hZB κ z).mul_of_le (c := K) fun op => by
      rcases op with _ | (⟨i, x⟩ | q)
      · exact Nat.zero_le _
      · exact hp i x
      · exact hc q)

/-- Exact execution equality for `SyncSigJUC.reindexProto` against any adversary `A`. -/
theorem SyncSigJUC.eval_exec_reindexProto {AdvQ AdvR : Type}
    (fIn : I₁ → I₂) (fNet : N₁ → N₂) (P : Protocol n I₂ O N₂ R)
    (A : ExecAdversary n I₁ O N₁ R AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n I₁ O AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (SyncSigJUC.reindexProto fIn fNet P) A C Z κ z).eval =
      (exec P (dummyAdversary n _ _) C
        (SyncSigJUC.liftEnv fIn (Sum.map (Prod.map id fIn) fNet) (absorbAdversary C A Z))
        κ z).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_dummyAdversary]
  refine congrArg (fun c => (Machine.closeProgram c).eval)
    (bind_congr fun s => congrArg (Prod.fst <$> ·) (runFrom_reindex_eq fIn
      (Sum.map (Prod.map id fIn) fNet)
      (P κ C).init (P κ C).init
      (corruptRouter C (SyncSigJUC.reindexProto fIn fNet P κ C)).handle
      (corruptRouter C (P κ C)).handle
      (fun _ _ _ => rfl) (fun q _ => by rcases q with ⟨_, _⟩ | _ <;> rfl) _ s))

/-- `Computational.ProtocolCap` pulls back along `SyncSigJUC.reindexProto` with unchanged bound. -/
theorem SyncSigJUC.protocolCap_reindexProto {AdvQ AdvR : Type}
    {p₁ : WordPort (Fin n × I₁) (Option O)} {p₂ : WordPort (Fin n × I₂) (Option O)}
    {n₁ : WordPort N₁ R} {n₂ : WordPort N₂ R}
    (hp : p₁.reply = p₂.reply) (hn : n₁.reply = n₂.reply)
    (fIn : I₁ → I₂) (fNet : N₁ → N₂) (P : Protocol n I₂ O N₂ R)
    (A : ExecAdversary n I₁ O N₁ R AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n I₁ O AdvQ AdvR)
    (hcap : Computational.ProtocolCap p₂ n₂ P (dummyAdversary n _ _) C
      (SyncSigJUC.liftEnv fIn (Sum.map (Prod.map id fIn) fNet) (absorbAdversary C A Z))) :
    Computational.ProtocolCap p₁ n₁ (SyncSigJUC.reindexProto fIn fNet P) A C Z := by
  obtain ⟨cap, hpoly, hfit⟩ := hcap
  have hsum : (WordPort.sum p₁ n₁).reply = (WordPort.sum p₂ n₂).reply :=
    Function.Embedding.ext fun
      | .inl o => congrArg (false :: ·) (congrArg (· o) hp)
      | .inr x => congrArg (true :: ·) (congrArg (· x) hn)
  refine ⟨cap, hpoly, fun e σ o sO s₀ hs₀ => ?_⟩
  have hf := hfit e σ o sO s₀ hs₀
  rw [absorbAdversary_dummy] at hf
  exact repliesFitOn_reindex_of_handle hp hsum fIn (Sum.map (Prod.map id fIn) fNet)
    (P e.secParam C).init (P e.secParam C).init
    (corruptRouter C (SyncSigJUC.reindexProto fIn fNet P e.secParam C)).handle
    (corruptRouter C (P e.secParam C)).handle
    (fun _ _ _ => rfl) (fun q _ => by rcases q with ⟨_, _⟩ | _ <;> rfl) o _ s₀ sO hf

/-- Exact `Computational.ProtocolCap` and execution bisimulation on pure-step `IdealFunctionality`
machines behind `corruptRouter` (assuming `qPred` on queries of `prog`). -/
theorem SyncSigJUC.pure_ideal_bisim {I B : Type}
    {F₁ F₂ : IdealFunctionality n I O B BR} (Rel : F₁.State → F₂.State → Prop)
    (C : Finset (Fin n)) (κ : ℕ) (s₁₀ : F₁.State) (s₂₀ : F₂.State)
    (hi₁ : F₁.init κ C = pure s₁₀) (hi₂ : F₂.init κ C = pure s₂₀) (hrel₀ : Rel s₁₀ s₂₀)
    (qPred : (Fin n × I) ⊕ RoutedNetQ n I B → Prop)
    (hsI : ∀ i x s₁ s₂, Rel s₁ s₂ → (qPred (.inl (i, x)) ∨ qPred (.inr (.inl (i, x)))) →
      ∃ r s₁' s₂', (F₁.onInput i x).run s₁ = pure (r, s₁') ∧
        (F₂.onInput i x).run s₂ = pure (r, s₂') ∧ Rel s₁' s₂')
    (hsB : ∀ b s₁ s₂, Rel s₁ s₂ → qPred (.inr (.inr b)) →
      ∃ r s₁' s₂', (F₁.onBackdoor b).run s₁ = pure (r, s₁') ∧
        (F₂.onBackdoor b).run s₂ = pure (r, s₂') ∧ Rel s₁' s₂')
    {prog : ProbOracleComp (execSpec n I O (RoutedNetQ n I B) (RoutedNetR O BR)) Bool}
    (hp : prog.QueriesSatisfy qPred) :
    ((corruptRouter C (F₁.toProtocol κ C)).run prog =
        (corruptRouter C (F₂.toProtocol κ C)).run prog) ∧
      ∀ (party : WordPort (Fin n × I) (Option O)) (back : WordPort B BR) {b L : ℕ} {σ : Type}
        (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)) (sO : σ),
        RepliesFitOn (corruptRouter C (F₁.toProtocol κ C)) WordInterface.empty
          (WordInterface.exec party (WordPort.sum party back)) b L o prog s₁₀ sO →
        RepliesFitOn (corruptRouter C (F₂.toProtocol κ C)) WordInterface.empty
          (WordInterface.exec party (WordPort.sum party back)) b L o prog s₂₀ sO := by
  have hmap : ∀ {α β γ : Type} (f : α → β) (c : StateT γ ProbComp α) (a : α) (s s' : γ),
      c.run s = pure (a, s') →
      ((fun p => (f p.1, p.2)) <$> ProbOracleComp.sample (spec := OracleSpec.empty) (c.run s) :
        ProbOracleComp OracleSpec.empty (β × γ)) = pure (f a, s') := by
    intro _ _ _ _ _ _ _ _ h
    rw [h, ProbOracleComp.sample_pure, map_pure]
  have hstep : ∀ q s₁ s₂, qPred q → Rel s₁ s₂ →
      ∃ r s₁' s₂', ((corruptRouter C (F₁.toProtocol κ C)).handle q).run s₁ = pure (r, s₁') ∧
        ((corruptRouter C (F₂.toProtocol κ C)).handle q).run s₂ = pure (r, s₂') ∧ Rel s₁' s₂' := by
    intro q s₁ s₂ hq hrel
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | b)
    · by_cases hi : i ∈ C
      · refine ⟨none, s₁, s₂, ?_, ?_, hrel⟩ <;>
          · simp only [corruptRouter, hi, ↓reduceIte]
            rfl
      · obtain ⟨r, s₁', s₂', h1, h2, hr⟩ := hsI i x s₁ s₂ hrel (.inl hq)
        refine ⟨r, s₁', s₂', ?_, ?_, hr⟩
        · simp only [corruptRouter, IdealFunctionality.toProtocol, hi, ↓reduceIte]
          change ProbOracleComp.sample ((F₁.onInput i x).run s₁) = _
          rw [h1, ProbOracleComp.sample_pure]
        · simp only [corruptRouter, IdealFunctionality.toProtocol, hi, ↓reduceIte]
          change ProbOracleComp.sample ((F₂.onInput i x).run s₂) = _
          rw [h2, ProbOracleComp.sample_pure]
    · by_cases hi : i ∈ C
      · obtain ⟨r, s₁', s₂', h1, h2, hr⟩ := hsI i x s₁ s₂ hrel (.inr hq)
        refine ⟨.inl r, s₁', s₂', ?_, ?_, hr⟩
        · simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, hi, ↓reduceIte,
            StateT.run_map]
          exact hmap Sum.inl (F₁.onInput i x) r s₁ s₁' h1
        · simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, hi, ↓reduceIte,
            StateT.run_map]
          exact hmap Sum.inl (F₂.onInput i x) r s₂ s₂' h2
      · refine ⟨.inl none, s₁, s₂, ?_, ?_, hrel⟩ <;>
          · simp only [corruptRouter, routeNet, hi, ↓reduceIte]
            rfl
    · obtain ⟨r, s₁', s₂', h1, h2, hr⟩ := hsB b s₁ s₂ hrel hq
      refine ⟨.inr r, s₁', s₂', ?_, ?_, hr⟩
      · simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, StateT.run_map]
        exact hmap Sum.inr (F₁.onBackdoor b) r s₁ s₁' h1
      · simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, StateT.run_map]
        exact hmap Sum.inr (F₂.onBackdoor b) r s₂ s₂' h2
  refine ⟨?_, fun _ _ _ _ _ o sO hfit => repliesFitOn_bisim_of_queriesSatisfy
    (corruptRouter C (F₁.toProtocol κ C)) (corruptRouter C (F₂.toProtocol κ C))
    _ Rel qPred hstep o hp hfit s₂₀ hrel₀⟩
  simp only [Machine.run, Machine.link]
  change Machine.closeProgram (ProbOracleComp.sample (F₁.init κ C) >>= _) =
    Machine.closeProgram (ProbOracleComp.sample (F₂.init κ C) >>= _)
  simp only [hi₁, hi₂, ProbOracleComp.sample_pure]
  exact congrArg Machine.closeProgram
    (runFrom_bisim_of_queriesSatisfy (corruptRouter C (F₁.toProtocol κ C))
      (corruptRouter C (F₂.toProtocol κ C)) Rel qPred hstep hp s₁₀ s₂₀ hrel₀)

/-- Combine `SyncSigJUC.reindexSim` with `SyncSigJUC.mapExec` on `absorbAdversary`. -/
theorem SyncSigJUC.mapExec_absorb_reindexSim (fIn : I₁ → I₂) (fQ : Q₁ → Q₂)
    (gJ : J₂ → J₁) (fJ : J₁ → J₂) (S : Adversary n Q₂ R J₂ RJ) (C : Finset (Fin n))
    (Z : Environment n I₁ O Q₁ R) (κ : ℕ) (z : List Bool)
    (hfix : ((liftAdversary (n := n) (In := I₂) (Out := O) (S κ C)).link
        (SyncSigJUC.mapExec fIn fQ (Z κ z))).QueriesSatisfy
      fun | .inl _ => True | .inr q => fJ (gJ q) = q) :
    SyncSigJUC.mapExec fIn fJ (absorbAdversary C (SyncSigJUC.reindexSim fQ gJ S) Z κ z) =
      absorbAdversary C S (SyncSigJUC.liftEnv fIn fQ Z) κ z := by
  refine Eq.trans ?_ (mapExec_eq_self_of_queriesSatisfy (fJ ∘ gJ) hfix)
  simp only [absorbAdversary, SyncSigJUC.liftEnv, Machine.link, SyncSigJUC.reindexSim]
  simp only [SyncSigJUC.mapExec, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_map]
  refine bind_congr fun s => congrArg (Prod.fst <$> ·) (mapExec_runFrom_eq fIn fQ gJ fJ (S κ C)
    (Z κ z) s)

/-- Run `SyncSigJUC.reindexIdeal` behind `corruptRouter` via `SyncSigJUC.mapExec`. -/
theorem SyncSigJUC.mapExec_run_ideal (fIn : I₁ → I₂) (fB : B₁ → B₂)
    (F : IdealFunctionality n I₂ O B₂ BR) (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp (execSpec n I₁ O (RoutedNetQ n I₁ B₁) (RoutedNetR O BR)) Bool) :
    (corruptRouter C ((SyncSigJUC.reindexIdeal fIn fB F).toProtocol κ C)).run prog =
      (corruptRouter C (F.toProtocol κ C)).run
        (SyncSigJUC.mapExec fIn (Sum.map (Prod.map id fIn) fB) prog) :=
  congrArg Machine.closeProgram (bind_congr fun s => congrArg (Prod.fst <$> ·)
    (runFrom_reindex_eq fIn (Sum.map (Prod.map id fIn) fB) (F.init κ C) (F.init κ C)
      (corruptRouter C ((SyncSigJUC.reindexIdeal fIn fB F).toProtocol κ C)).handle
      (corruptRouter C (F.toProtocol κ C)).handle
      (fun _ _ _ => rfl) (fun q _ => by rcases q with ⟨_, _⟩ | _ <;> rfl) prog s))

/-- Transport `RepliesFitOn` into `SyncSigJUC.reindexIdeal` behind `corruptRouter`. -/
theorem SyncSigJUC.mapExec_repliesFitOn_ideal {b L : ℕ} {σ : Type}
    {p₁ : WordPort (Fin n × I₁) (Option O)} {p₂ : WordPort (Fin n × I₂) (Option O)}
    {b₁ : WordPort B₁ BR} {b₂ : WordPort B₂ BR}
    (hp : p₁.reply = p₂.reply) (hb : b₁.reply = b₂.reply)
    (fIn : I₁ → I₂) (fB : B₁ → B₂) (F : IdealFunctionality n I₂ O B₂ BR)
    (C : Finset (Fin n)) (κ : ℕ)
    (o : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp (execSpec n I₁ O (RoutedNetQ n I₁ B₁) (RoutedNetR O BR)) Bool)
    (s : F.State) (sO : σ)
    (hfit : RepliesFitOn (corruptRouter C (F.toProtocol κ C)) WordInterface.empty
      (WordInterface.exec p₂ (WordPort.sum p₂ b₂)) b L o
      (SyncSigJUC.mapExec fIn (Sum.map (Prod.map id fIn) fB) prog) s sO) :
    RepliesFitOn (corruptRouter C ((SyncSigJUC.reindexIdeal fIn fB F).toProtocol κ C))
      WordInterface.empty (WordInterface.exec p₁ (WordPort.sum p₁ b₁)) b L o prog s sO :=
  repliesFitOn_reindex_of_handle hp (Function.Embedding.ext fun
      | .inl o => congrArg (false :: ·) (congrArg (· o) hp)
      | .inr x => congrArg (true :: ·) (congrArg (· x) hb))
    fIn (Sum.map (Prod.map id fIn) fB) (F.init κ C) (F.init κ C)
    (corruptRouter C ((SyncSigJUC.reindexIdeal fIn fB F).toProtocol κ C)).handle
    (corruptRouter C (F.toProtocol κ C)).handle
    (fun _ _ _ => rfl) (fun q _ => by rcases q with ⟨_, _⟩ | _ <;> rfl) o prog s sO hfit


end Combinators

end Cslib.Crypto.Protocols.UC
end
