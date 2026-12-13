/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Tactic.PMFSwap

/-!
# Lazy initialization equivalence for parallel SSP packages

This module defines `Cslib.Crypto.Protocols.SSP.parFinLazy`, the lazy first-touch parallel package
combinator over an arbitrary `[DecidableEq SID]` (specializing definitionally to
`SSP.sessionSpec m E` at `SID := Fin m`), and proves:

* `Cslib.Crypto.Protocols.SSP.run_parFinLazy_eq_parFin`: over `Fin m`, running lazy `parFinLazy M`
  on any adaptive client program has the same output distribution as running eager `SSP.parFin M`.
* `Cslib.Crypto.Protocols.SSP.touchedSessions_transcript_card_le`,
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_touched_card_le`, and
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_init_touched_card_le`: any client making at
  most `b` external session queries (counting private coin samples at cost `0`) touches or
  initializes at most `b` distinct sessions in `SID`.
* `Cslib.Crypto.Protocols.SSP.eval_run_parFinLazy_eq_parFin_alloc`: for a homogeneous family
  `fun _ : SID => M₀` and any `b`-query-bounded program over `dynSessionSpec SID E`, first-touch
  slot allocation (`allocMachine`) reduces `parFinLazy` to eager `SSP.parFin` over `Fin (b + 1)`
  while preserving the exact query bound `b` (`isQueryBounded_link_allocMachine`).

Because `CslibFrontier.Crypto.Protocols.SSP.Basic` supplies `UC.Machine` via
`CslibFrontier.Crypto.Protocols.UC.Linking`, SSP callers can import this bridge without importing
the UC ideal-functionality, execution, or joint-state modules.

## Proof strategy

`run_parFinLazy_eq_parFin` is a single state simulation
(`ProbOracleComp.runWith_simulation`): a lazy state corresponds to the eager states obtained by
sampling a complete table of initial states and overriding it on the initialized sessions. An
activation of an initialized session commutes with that sampling, and a first touch is absorbed by
resampling the touched coordinate of the table (`ProbComp.eval_bind_pi_update`), so no finiteness
of the session state types is needed. For arbitrary `[DecidableEq SID]`, `allocMachine` assigns
each newly queried `sid : SID` sequentially to slots `0, ..., b - 1` of `Fin (b + 1)`, reducing
homogeneous `parFinLazy` to `Fin (b + 1)` before invoking `run_parFinLazy_eq_parFin`.

## Main definitions

* `Cslib.Crypto.Protocols.SSP.dynSessionSpec`: dynamically indexed session interface over `SID`.
* `Cslib.Crypto.Protocols.SSP.parFinLazy`: lazy first-touch parallel package runner over any
  `[DecidableEq SID]`.
* `Cslib.Crypto.Protocols.SSP.touchedSessions`: `Finset SID` of session identifiers queried along a
  transcript (characterized by `Cslib.Crypto.Protocols.SSP.mem_touchedSessions`).
* `Cslib.Crypto.Protocols.SSP.allocMachine`: first-touch slot allocator reindexing dynamic `SID`
  queries into `SSP.sessionSpec (m + 1) E`.

## Main results

* `Cslib.Crypto.Protocols.SSP.isBounded_parFinLazy`: call-budget bound `2 * t` for `parFinLazy M`,
  independent of session count.
* `Cslib.Crypto.Protocols.SSP.touchedSessions_transcript_card_le`,
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_touched_card_le`,
  `Cslib.Crypto.Protocols.SSP.mem_support_parFinLazy_init_touched_card_le`: at most `b` distinct
  sessions are queried or initialized along any `b`-bounded execution.
* `Cslib.Crypto.Protocols.SSP.run_parFinLazy_eq_parFin`: lazy first-touch initialization agrees
  in distribution with eager `SSP.parFin` initialization over `Fin m`.
* `Cslib.Crypto.Protocols.SSP.isQueryBounded_link_allocMachine`: linking through `allocMachine`
  preserves the query bound `b`.
* `Cslib.Crypto.Protocols.SSP.eval_run_parFinLazy_eq_parFin_alloc`: finite first-touch reindexing
  and lazy-vs-eager equivalence between `parFinLazy` over `[DecidableEq SID]` and eager
  `SSP.parFin` over `Fin (b + 1)`.
-/

public section

namespace Cslib.Crypto.Protocols.SSP

open UC
open OracleComp (sumHandler)

/-- Interface of dynamically indexed sessions over `SID`: a query pairs a session identifier
`sid : SID` with an `E`-query `q`, answered as `E q`. Specializes definitionally to
`SSP.sessionSpec m E` when `SID := Fin m`. -/
abbrev dynSessionSpec (SID : Type) {ιE : Type} (E : ιE → Type) : SID × ιE → Type :=
  fun q => E q.2

/-- Lazy first-touch parallel composition of a family of closed machines
`M : SID → Machine OracleSpec.empty E` over an arbitrary `[DecidableEq SID]`: each session `sid`
starts uninitialized (`none`) and samples `(M sid).init` on its first query. At `SID := Fin m`
this is the lazy variant of `SSP.parFin`. -/
@[expose] def parFinLazy {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (M : SID → Machine OracleSpec.empty E) :
    Machine OracleSpec.empty (dynSessionSpec SID E) where
  State := (sid : SID) → Option (M sid).State
  init := pure fun _ => none
  handle
    | (sid, q) => fun s => do
        let st ← match s sid with
          | some st => pure st
          | none => ProbOracleComp.sample (M sid).init
        let (r, st') ← ((M sid).handle q).run st
        return (r, Function.update s sid (some st'))

/-- Every activation of `parFinLazy M` makes at most `2 * t` calls when each `M sid` is
`t`-bounded (at most `t` for first-touch initialization plus `t` for the activation itself). -/
theorem isBounded_parFinLazy {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    {M : SID → Machine OracleSpec.empty E} {t : ℕ} (hM : ∀ sid, (M sid).IsBounded t) :
    (parFinLazy M).IsBounded (2 * t) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun ⟨sid, q⟩ s => ?_⟩
  dsimp only [parFinLazy, StateT.run]
  cases s sid with
  | none =>
    have hinit : OracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := OracleSpec.empty) (M sid).init) t :=
      Machine.isQueryBounded_sample (hM sid).1
    exact (hinit.bind fun st => ((hM sid).2 q st).bind_pure).mono (by omega)
  | some st =>
    simp only [pure_bind]
    exact ((hM sid).2 q st).bind_pure.mono (by omega)

/-- The `Finset SID` of session identifiers queried along a transcript over
`probOracleSpec (dynSessionSpec SID E)`. -/
@[expose] def touchedSessions {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (t : OracleComp.Transcript (probOracleSpec (dynSessionSpec SID E))) : Finset SID :=
  (t.filterMap fun entry =>
    match entry.fst with
    | .inl _ => none
    | .inr (sid, _) => some sid).toFinset

/-- A session identifier `sid` belongs to `touchedSessions t` if and only if some external query
to `sid` appears in the transcript `t`. -/
@[simp] theorem mem_touchedSessions {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (t : OracleComp.Transcript (probOracleSpec (dynSessionSpec SID E))) (sid : SID) :
    sid ∈ touchedSessions t ↔
      ∃ (q : ιE) (r : E q), (⟨Sum.inr (sid, q), r⟩ :
        (p : ℕ ⊕ (SID × ιE)) × probOracleSpec (dynSessionSpec SID E) p) ∈ t := by
  simp only [touchedSessions, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k | ⟨sid', q⟩, r⟩, hmem, hsome⟩
    · simp at hsome
    · simp only [Option.some.injEq] at hsome
      subst hsome
      exact ⟨q, r, hmem⟩
  · rintro ⟨q, r, hmem⟩
    exact ⟨⟨Sum.inr (sid, q), r⟩, hmem, rfl⟩

/-- Along any supported run of a program making at most `b` external calls (counting private coin
samples at cost `0`) against a stateful oracle over `probOracleSpec (dynSessionSpec SID E)`, the
`Finset SID` of touched session IDs has cardinality at most `b`. -/
theorem touchedSessions_transcript_card_le {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} {State γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b)
    (oracle : (q : ℕ ⊕ (SID × ιE)) → StateT State PMF (probOracleSpec (dynSessionSpec SID E) q))
    {s s' : State} {res : γ}
    {t : OracleComp.Transcript (probOracleSpec (dynSessionSpec SID E))}
    (hmem : (res, s', t) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle) prog).run (s, [])).support) :
    (touchedSessions t).card ≤ b := by
  have hlen : ∀ l : OracleComp.Transcript (probOracleSpec (dynSessionSpec SID E)),
      (l.filterMap fun entry =>
        match entry.fst with
        | .inl _ => none
        | .inr (sid, _) => some sid).length =
      (l.map fun entry => Sum.elim (fun _ => 0) (fun _ => 1) entry.1).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      rcases e with ⟨_ | ⟨sid, q⟩, r⟩
      · simp [ih]
      · simp [ih, Nat.add_comm]
  exact (List.toFinset_card_le _).trans (hlen t ▸ hprog.transcript_cost_le oracle hmem)

/-- An activation of `parFinLazy M` on session `sid` takes the current state of `sid`, sampling
`(M sid).init` on first touch, runs the activation of `M sid` from it, and stores the result. -/
private theorem parFinLazy_handle_run {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (M : SID → Machine OracleSpec.empty E) (sid : SID) (e : ιE)
    (s : (sid : SID) → Option (M sid).State) :
    ((parFinLazy M).handle (sid, e)).run s = (do
      let st ← (s sid).elim (ProbOracleComp.sample (M sid).init) pure
      let x ← (M sid).handle e st
      pure (x.1, Function.update s sid (some x.2))) := by
  dsimp only [parFinLazy, StateT.run]; cases s sid <;> rfl

/-- An activation of `parFinLazy M` on session `sid` changes only the state of `sid`. -/
private theorem exists_update_of_mem_support_parFinLazy_handle {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M : SID → Machine OracleSpec.empty E) (sid : SID) (e : ιE)
    (s : (sid : SID) → Option (M sid).State) {r : E e} {s₁ : (sid : SID) → Option (M sid).State}
    (h : (r, s₁) ∈ (Machine.closeEval (((parFinLazy M).handle (sid, e)).run s)).support) :
    ∃ st', s₁ = Function.update s sid (some st') := by
  rw [parFinLazy_handle_run] at h
  obtain ⟨_, _, h⟩ := Machine.mem_support_closeEval_bind.mp h
  obtain ⟨_, _, h⟩ := Machine.mem_support_closeEval_bind.mp h
  exact ⟨_, (Prod.ext_iff.mp (Machine.mem_support_closeEval_pure.mp h)).2⟩

/-- Along any supported run of `parFinLazy M` on a program making at most `b` external calls
(counting private coin samples at cost `0`), at most `b` new sessions become initialized
(`some`). -/
theorem mem_support_parFinLazy_touched_card_le {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M : SID → Machine OracleSpec.empty E) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b)
    (S₀ : Finset SID) (s₀ : (parFinLazy M).State) (hS₀ : ∀ sid, sid ∉ S₀ → s₀ sid = none)
    {res : γ} {s' : (parFinLazy M).State}
    (hmem : (res, s') ∈ (Machine.closeEval ((parFinLazy M).runFrom prog s₀)).support) :
    ∃ S : Finset SID, S₀ ⊆ S ∧ S.card ≤ S₀.card + b ∧ ∀ sid, sid ∉ S → s' sid = none := by
  induction hprog generalizing S₀ s₀ with
  | pure a n =>
    simp only [Machine.runFrom_pure, Machine.mem_support_closeEval_pure, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact ⟨S₀, Finset.Subset.rfl, Nat.le_add_right _ _, hS₀⟩
  | liftBind q cont n hcont ih =>
    rcases q with k | ⟨sid, e⟩
    · simp only [Sum.elim_inl, Nat.add_zero]
      erw [Machine.runFrom_bind] at hmem
      have hinl : (parFinLazy M).runFrom (OracleComp.query (Sum.inl k)) s₀ =
          (fun a => (a, s₀)) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
        rw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]
      rw [hinl, bind_map_left] at hmem
      rcases Machine.mem_support_closeEval_bind.mp hmem with ⟨a, _, ha⟩
      exact ih a S₀ s₀ hS₀ ha
    · simp only [Sum.elim_inr]
      erw [Machine.runFrom_bind, ← ProbOracleComp.query, Machine.runFrom_query] at hmem
      rcases Machine.mem_support_closeEval_bind.mp hmem with ⟨⟨r, s₁⟩, hs₁, hrest⟩
      have hupd : ∀ x, x ∉ insert sid S₀ → s₁ x = none := by
        intro x hx
        obtain ⟨_, rfl⟩ := exists_update_of_mem_support_parFinLazy_handle M sid e s₀ hs₁
        rw [Finset.mem_insert, not_or] at hx
        exact (Function.update_of_ne hx.1 _ _).trans (hS₀ x hx.2)
      obtain ⟨S, hsub, hcard, hS⟩ := ih r (insert sid S₀) s₁ hupd hrest
      refine ⟨S, (Finset.subset_insert sid S₀).trans hsub, ?_, hS⟩
      have hle : (insert sid S₀).card ≤ S₀.card + 1 := Finset.card_insert_le sid S₀
      omega

/-- Starting from the initial all-`none` state of `parFinLazy M`, any supported run of a program
making at most `b` external calls (counting private coin samples at cost `0`) leaves at most `b`
distinct sessions initialized. -/
theorem mem_support_parFinLazy_init_touched_card_le {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M : SID → Machine OracleSpec.empty E) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b)
    {res : γ} {s' : (parFinLazy M).State}
    (hmem : (res, s') ∈ (Machine.closeEval ((parFinLazy M).runFrom prog (fun _ => none))).support) :
    ∃ S : Finset SID, S.card ≤ b ∧ ∀ sid, (s' sid).isSome → sid ∈ S := by
  obtain ⟨S, _, hcard, hnone⟩ :=
    mem_support_parFinLazy_touched_card_le M hprog ∅ _ (fun _ _ => rfl) hmem
  refine ⟨S, by simpa using hcard, fun sid hsome => ?_⟩
  by_contra hnot
  simp [hnone sid hnot] at hsome

/-- Lazy first-touch initialization agrees in distribution with eager `SSP.parFin` initialization
for any adaptive client `program`. A lazy state `s` corresponds to the eager states obtained by
sampling a full table `t` of initial states and keeping `s j` wherever session `j` is initialized;
first touches are absorbed by resampling one coordinate of the table
(`ProbComp.eval_bind_pi_update`). -/
theorem run_parFinLazy_eq_parFin {m : ℕ} {ιE : Type} {E : ιE → Type} {α : Type}
    (M : Fin m → Machine OracleSpec.empty E) (program : ProbOracleComp (sessionSpec m E) α) :
    ((parFinLazy M).run program).eval = ((parFin M).run program).eval := by
  let fill (s : (j : Fin m) → Option (M j).State) (t : (j : Fin m) → (M j).State) :
      (j : Fin m) → (M j).State :=
    fun j => (s j).getD (t j)
  let relate (s : (j : Fin m) → Option (M j).State) : PMF ((j : Fin m) → (M j).State) :=
    (ProbComp.eval (OracleComp.pi fun j => (M j).init)).map (fill s)
  have hfill (s : (j : Fin m) → Option (M j).State) (t : (j : Fin m) → (M j).State) (j : Fin m)
      (st : (M j).State) :
      fill (Function.update s j (some st)) t = Function.update (fill s t) j st :=
    funext fun i => Function.apply_update (fun i (o : Option (M i).State) => o.getD (t i)) s j _ i
  let eager (q : Fin m × ιE) (t : (j : Fin m) → (M j).State) :
      PMF (sessionSpec m E q × ((j : Fin m) → (M j).State)) :=
    (Machine.closeEval ((M q.1).handle q.2 (t q.1))).map fun x => (x.1, Function.update t q.1 x.2)
  have hStep : ∀ (q : Fin m × ιE) (s : (j : Fin m) → Option (M j).State),
      (Machine.closeEval (((parFinLazy M).handle q).run s)).bind
        (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (eager q) := by
    rintro ⟨j, e⟩ s
    simp only [relate, eager, parFinLazy_handle_run, Machine.closeEval_bind,
      Machine.closeEval_pure, ← PMF.bind_pure_comp, Function.comp_def]
    simp only [PMF.bind_bind, PMF.pure_bind, hfill]
    cases hs : s j with
    | some st =>
      -- An initialized session: the activation commutes with sampling the table.
      have hst (t : (j : Fin m) → (M j).State) : fill s t j = st := by simp [fill, hs]
      simp only [Option.elim_some, Machine.closeEval_pure, pmf_norm, hst]
      pmf_swap
    | none =>
      -- A first touch: the fresh initial state becomes coordinate `j` of a resampled table.
      have hupd (t : (j : Fin m) → (M j).State) (x : (M j).State) :
          fill s (Function.update t j x) = Function.update (fill s t) j ((s j).getD x) :=
        funext fun i => Function.apply_update (fun i (o : (M i).State) => (s i).getD o) t j x i
      conv_rhs => rw [← ProbComp.eval_bind_pi_update _ j]
      simp only [Option.elim_none, Machine.closeEval_sample, pmf_norm, hupd, hs,
        Option.getD_none, Function.update_self, Function.update_idem, ← PMF.bind_pure_comp]
      pmf_swap
  have heager : (fun q t => Machine.closeEval (((parFin M).handle q).run t)) = eager :=
    funext fun _ => funext fun _ => Machine.closeEval_map _ _
  rw [eval_run_eq_runWith_of_pure_init (parFinLazy M) (fun _ => none) (ProbComp.eval_pure _),
    eval_run_eq_runWith, heager]
  have hfst :=
    ProbOracleComp.runWith_map_fst_simulation _ eager relate hStep program (fun _ => none)
  simp only [relate, fill, PMF.bind_map, Function.comp_def, Option.getD_none] at hfst
  exact hfst

/-! ### Finite first-touch allocator and lazy-vs-eager equivalence -/

section Allocator

/-- First-touch slot allocator mapping dynamic `sid : SID` into `Fin (m + 1)` using `seen`. -/
@[expose] def allocSlot {SID : Type} [DecidableEq SID] (m : ℕ) (seen : List SID) (sid : SID) :
    Fin (m + 1) × List SID :=
  match seen.idxOf? sid with
  | some k => if hk : k < m + 1 then (⟨k, hk⟩, seen) else (Fin.last m, seen)
  | none =>
    if hlen : seen.length < m then (⟨seen.length, Nat.lt_succ_of_lt hlen⟩, seen ++ [sid])
    else (Fin.last m, seen)

/-- First-touch allocator translating dynamic queries over `dynSessionSpec SID E` into fixed-arity
queries over `SSP.sessionSpec (m + 1) E`. Up to `m` distinct session identifiers receive sequential
indices `0, ..., m - 1`, and `Fin.last m` serves as an unreachable fallback slot. -/
@[expose] def allocMachine (SID : Type) [DecidableEq SID] (m : ℕ) {ιE : Type} (E : ιE → Type) :
    Machine (sessionSpec (m + 1) E) (dynSessionSpec SID E) where
  State := List SID
  init := pure []
  handle
    | (sid, q) => fun seen => do
        let (j, seen') := allocSlot m seen sid
        let r ← ProbOracleComp.query (spec := sessionSpec (m + 1) E) (j, q)
        return (r, seen')

/-- Linking a `b`-query-bounded program through `allocMachine` preserves the exact query bound `b`,
because `allocMachine` makes no initialization calls and forwards each external query with one
external call. -/
theorem isQueryBounded_link_allocMachine {SID : Type} [DecidableEq SID] (m : ℕ)
    {ιE : Type} (E : ιE → Type) {γ : Type} {prog : ProbOracleComp (dynSessionSpec SID E) γ}
    {b : ℕ} (h : OracleComp.IsQueryBounded prog b) :
    OracleComp.IsQueryBounded ((allocMachine SID m E).link prog) b := by
  have hrun : ∀ (seen : List SID) {α : Type} (p : ProbOracleComp (dynSessionSpec SID E) α)
      {k : ℕ} (hp : OracleComp.IsQueryBounded p k),
      OracleComp.IsQueryBounded (Prod.fst <$> (allocMachine SID m E).runFrom p seen) k := by
    intro seen α p k hp
    induction hp generalizing seen with
    | pure a n =>
      erw [Machine.runFrom_pure, map_pure]
      exact OracleComp.IsCostBounded.pure _ _
    | liftBind q cont n hcont ih =>
      rcases q with r | ⟨sid, e⟩
      · erw [Machine.runFrom_bind]
        have hs : (allocMachine SID m E).runFrom (OracleComp.query (Sum.inl r)) seen =
            (fun a => (a, seen)) <$> ProbOracleComp.sample (ProbComp.unifFin r) := by
          erw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]; rfl
        erw [hs, bind_map_left, map_bind]
        rw [ProbOracleComp.sample_unifFin]
        have hbind : OracleComp.IsQueryBounded
            (OracleComp.query (Sum.inl r) >>= fun a =>
              Prod.fst <$> (allocMachine SID m E).runFrom (cont a) seen) (1 + n) :=
          (OracleComp.IsCostBounded.query (cost := fun _ => (1 : ℕ)) (Sum.inl r)).bind fun a => by
            simpa only [ProbComp.unifFin] using ih a seen
        exact hbind.mono (by omega)
      · erw [Machine.runFrom_bind]
        have hq : (allocMachine SID m E).runFrom (OracleComp.query (Sum.inr (sid, e))) seen =
            (fun r => (r, (allocSlot m seen sid).2)) <$>
              ProbOracleComp.query (spec := sessionSpec (m + 1) E)
                ((allocSlot m seen sid).1, e) := by
          erw [← ProbOracleComp.query, Machine.runFrom_query]
          dsimp only [allocMachine, StateT.run]
          rw [bind_pure_comp]
        erw [hq, bind_map_left, map_bind]
        have hbind : OracleComp.IsQueryBounded
            (OracleComp.query (Sum.inr ((allocSlot m seen sid).1, e)) >>= fun a =>
              Prod.fst <$> (allocMachine SID m E).runFrom (cont a) (allocSlot m seen sid).2)
            (1 + n) :=
          (OracleComp.IsCostBounded.query (cost := fun _ => (1 : ℕ))
            (Sum.inr ((allocSlot m seen sid).1, e))).bind fun a => ih a (allocSlot m seen sid).2
        exact hbind.mono (by omega)
  change OracleComp.IsQueryBounded
    (ProbOracleComp.sample (pure ([] : List SID)) >>=
      fun s₀ => Prod.fst <$> (allocMachine SID m E).runFrom prog s₀) b
  rw [ProbOracleComp.sample_pure, pure_bind]
  exact hrun [] prog h

private structure AllocInv {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (M₀ : Machine OracleSpec.empty E) (m : ℕ) (seen : List SID)
    (sDyn : SID → Option M₀.State) (sFin : Fin (m + 1) → Option M₀.State) : Prop where
  nodup : seen.Nodup
  len_le : seen.length ≤ m
  unseen_none : ∀ sid, sid ∉ seen → sDyn sid = none
  agree : ∀ (k : ℕ) (hk : k < seen.length),
    sFin ⟨k, Nat.lt_of_lt_of_le hk (len_le.trans (Nat.le_succ m))⟩ = sDyn seen[k]
  tail_none : ∀ (k : ℕ) (hk : k < m + 1), seen.length ≤ k → sFin ⟨k, hk⟩ = none

private theorem allocInv_update_existing {SID : Type} [DecidableEq SID] {ιE : Type}
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty E} {m : ℕ} {seen : List SID}
    {sDyn : SID → Option M₀.State} {sFin : Fin (m + 1) → Option M₀.State}
    (hinv : AllocInv M₀ m seen sDyn sFin) {k : ℕ} (hk : k < seen.length) (st' : M₀.State) :
    AllocInv M₀ m seen (Function.update sDyn seen[k] (some st'))
      (Function.update sFin ⟨k, Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))⟩
        (some st')) := by
  refine ⟨hinv.nodup, hinv.len_le, ?_, ?_, ?_⟩
  · intro sid hnot
    have hne : sid ≠ seen[k] := fun h => hnot (h ▸ List.getElem_mem hk)
    rw [Function.update_of_ne hne]
    exact hinv.unseen_none sid hnot
  · intro i hi
    by_cases hik : i = k
    · subst hik; simp
    · have hne_idx :
          (⟨i, Nat.lt_of_lt_of_le hi (hinv.len_le.trans (Nat.le_succ m))⟩ : Fin (m + 1)) ≠
            ⟨k, Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))⟩ :=
        fun h => hik (Fin.mk.inj h)
      have hne_val : seen[i] ≠ seen[k] := by
        intro h
        have hfin : (⟨i, hi⟩ : Fin seen.length) = ⟨k, hk⟩ :=
          (List.nodup_iff_injective_getElem.mp hinv.nodup) h
        exact hik (Fin.mk.inj hfin)
      rw [Function.update_of_ne hne_idx, Function.update_of_ne hne_val]
      exact hinv.agree i hi
  · intro i hi hlen
    have hne_idx :
        (⟨i, hi⟩ : Fin (m + 1)) ≠
          ⟨k, Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))⟩ := by
      intro h
      have := Fin.mk.inj h
      omega
    rw [Function.update_of_ne hne_idx]
    exact hinv.tail_none i hi hlen

private theorem allocInv_insert_fresh {SID : Type} [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    {M₀ : Machine OracleSpec.empty E} {m : ℕ} {seen : List SID}
    {sDyn : SID → Option M₀.State} {sFin : Fin (m + 1) → Option M₀.State}
    (hinv : AllocInv M₀ m seen sDyn sFin) {sid : SID} (hnot : sid ∉ seen)
    (hlt : seen.length < m) (st' : M₀.State) :
    AllocInv M₀ m (seen ++ [sid]) (Function.update sDyn sid (some st'))
      (Function.update sFin ⟨seen.length, Nat.lt_succ_of_lt hlt⟩ (some st')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hinv.nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact fun heq => hnot (heq ▸ ha)
  · simp; omega
  · intro x hx
    simp only [List.mem_append, List.mem_singleton, not_or] at hx
    rw [Function.update_of_ne hx.2]
    exact hinv.unseen_none x hx.1
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < seen.length
    · have hne_idx :
          (⟨i, Nat.lt_of_lt_of_le hi (by have := hinv.len_le; omega)⟩ : Fin (m + 1)) ≠
            ⟨seen.length, Nat.lt_succ_of_lt hlt⟩ := fun h => by
        have := Fin.mk.inj h; omega
      have hget : (seen ++ [sid])[i] = seen[i] := List.getElem_append_left hil
      have hne_val : seen[i] ≠ sid := fun h => hnot (h ▸ List.getElem_mem hil)
      rw [hget, Function.update_of_ne hne_idx, Function.update_of_ne hne_val]
      exact hinv.agree i hil
    · have hieq : i = seen.length := by omega
      subst hieq
      simp
  · intro i hi hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hne_idx : (⟨i, hi⟩ : Fin (m + 1)) ≠ ⟨seen.length, Nat.lt_succ_of_lt hlt⟩ := fun h => by
      have := Fin.mk.inj h; omega
    rw [Function.update_of_ne hne_idx]
    exact hinv.tail_none i hi (by omega)

private theorem closeEval_runFrom_parFinLazy_eq_alloc {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M₀ : Machine OracleSpec.empty E) (m : ℕ) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ} {b : ℕ}
    (hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b)
    (seen : List SID) (sDyn : SID → Option M₀.State) (sFin : Fin (m + 1) → Option M₀.State)
    (hinv : AllocInv M₀ m seen sDyn sFin) (hrem : seen.length + b ≤ m) :
    Machine.closeEval (Prod.fst <$> (parFinLazy fun _ => M₀).runFrom prog sDyn) =
      Machine.closeEval (Prod.fst <$>
        ((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).runFrom prog (seen, sFin)) := by
  induction hb generalizing seen sDyn sFin with
  | pure a n => rfl
  | liftBind q cont n hcont ih =>
    rcases q with k | ⟨sid, e⟩
    · simp only [Sum.elim_inl, Nat.add_zero] at hrem
      erw [Machine.runFrom_bind, Machine.runFrom_bind]
      have hinl₁ : (parFinLazy fun _ => M₀).runFrom (OracleComp.query (Sum.inl k)) sDyn =
          (fun a => (a, sDyn)) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
        erw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]; rfl
      have hinl₂ : ((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).runFrom
          (OracleComp.query (Sum.inl k)) (seen, sFin) =
          (fun a => (a, (seen, sFin))) <$> ProbOracleComp.sample (ProbComp.unifFin k) := by
        erw [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample]; rfl
      erw [hinl₁, hinl₂, bind_map_left, bind_map_left, map_bind, map_bind]
      conv_lhs => erw [Machine.closeEval_bind]
      conv_rhs => erw [Machine.closeEval_bind]
      dsimp only
      refine congrArg _ (funext fun a => ?_)
      exact ih a seen sDyn sFin hinv hrem
    · simp only [Sum.elim_inr] at hrem
      erw [Machine.runFrom_bind, Machine.runFrom_bind,
        ← ProbOracleComp.query, Machine.runFrom_query, Machine.runFrom_query]
      have hslot : ∀ j seen' (hmatch : allocSlot m seen sid = (j, seen')),
          (((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).handle (sid, e)).run
            (seen, sFin) =
          (fun x => (x.1, (seen', x.2))) <$>
            ((parFinLazy fun _ => M₀).handle (j, e)).run sFin := by
        intro j seen' hmatch
        dsimp only [Machine.comp, allocMachine, StateT.run]
        rw [hmatch]
        erw [Machine.runFrom_bind, Machine.runFrom_query]
        erw [map_bind, ← bind_pure_comp]
        rfl
      have hStep : ∀ (j : Fin (m + 1)) (seen' : List SID),
          allocSlot m seen sid = (j, seen') → sFin j = sDyn sid →
          (∀ st', AllocInv M₀ m seen' (Function.update sDyn sid (some st'))
            (Function.update sFin j (some st'))) →
          seen'.length + n ≤ m →
          Machine.closeEval (Prod.fst <$> (((parFinLazy fun _ => M₀).handle (sid, e)).run sDyn >>=
            fun x => (parFinLazy fun _ => M₀).runFrom (cont x.1) x.2)) =
          Machine.closeEval (Prod.fst <$>
            ((((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).handle (sid, e)).run
              (seen, sFin) >>= fun x =>
                ((allocMachine SID m E).comp (parFinLazy fun _ => M₀)).runFrom (cont x.1) x.2)) :=
        fun j seen' halloc hj hinv' hrem' => by
          erw [hslot j seen' halloc]
          rw [parFinLazy_handle_run, parFinLazy_handle_run]
          erw [hj]
          conv_lhs => erw [map_bind, bind_assoc, Machine.closeEval_bind]
          conv_rhs => erw [map_bind, bind_map_left, bind_assoc, Machine.closeEval_bind]
          refine congrArg _ (funext fun st => ?_)
          conv_lhs => simp only [bind_assoc, pure_bind]; erw [Machine.closeEval_bind]
          conv_rhs => simp only [bind_assoc, pure_bind]; erw [Machine.closeEval_bind]
          refine congrArg _ (funext fun ⟨r, st'⟩ => ?_)
          exact ih r seen' (Function.update sDyn sid (some st'))
            (Function.update sFin j (some st')) (hinv' st') hrem'
      cases hfind : seen.idxOf? sid with
      | some k =>
        obtain ⟨hk, hget, _⟩ := List.idxOf?_eq_some_iff.mp hfind
        have hklt : k < m + 1 := Nat.lt_of_lt_of_le hk (hinv.len_le.trans (Nat.le_succ m))
        have halloc : allocSlot m seen sid = (⟨k, hklt⟩, seen) := by simp [allocSlot, hfind, hklt]
        exact hStep _ seen halloc (hget ▸ hinv.agree k hk)
          (fun st' => by rw [← hget]; exact allocInv_update_existing hinv hk st') (by omega)
      | none =>
        have hnot : sid ∉ seen := List.idxOf?_eq_none_iff.mp hfind
        have hlt : seen.length < m := by omega
        have halloc : allocSlot m seen sid =
            (⟨seen.length, Nat.lt_succ_of_lt hlt⟩, seen ++ [sid]) := by
          simp [allocSlot, hfind, hlt]
        exact hStep _ (seen ++ [sid]) halloc
          ((hinv.tail_none seen.length (Nat.lt_succ_of_lt hlt) le_rfl).trans
            (hinv.unseen_none sid hnot).symm)
          (fun st' => allocInv_insert_fresh hinv hnot hlt st') (by simp; omega)

/-- Variant of `eval_run_parFinLazy_eq_parFin_alloc` requiring only a cost bound on non-coin
oracle queries (`Sum.elim (fun _ => 0) (fun _ => 1)`). -/
theorem eval_run_parFinLazy_eq_parFin_alloc_of_costBounded {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M₀ : Machine OracleSpec.empty E) (b : ℕ) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog b) :
    ((parFinLazy fun _ : SID => M₀).run prog).eval =
      ((parFin fun _ : Fin (b + 1) => M₀).run ((allocMachine SID b E).link prog)).eval := by
  have hinit : AllocInv M₀ b ([] : List SID) (fun _ => none) (fun _ => none) :=
    ⟨List.nodup_nil, Nat.zero_le b, fun _ _ => rfl, fun k hk => by simp at hk, fun _ _ _ => rfl⟩
  have hcomp : ((parFinLazy fun _ : SID => M₀).run prog).eval =
      (((allocMachine SID b E).comp (parFinLazy fun _ : Fin (b + 1) => M₀)).run prog).eval := by
    simp only [Machine.run, Machine.link]
    have hL : (parFinLazy fun _ : SID => M₀).init = pure fun _ => none := rfl
    have hR : ((allocMachine SID b E).comp (parFinLazy fun _ : Fin (b + 1) => M₀)).init =
        pure ([], fun _ => none) := by
      simp [Machine.comp, allocMachine, parFinLazy]
    erw [hL, hR, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
    exact closeEval_runFrom_parFinLazy_eq_alloc M₀ b hprog [] _ _ hinit (by simp)
  rw [hcomp, Machine.run_comp, run_parFinLazy_eq_parFin]

/-- **Lazy-vs-eager finite reindexing equivalence:** running `parFinLazy (fun _ => M₀)` on any
`b`-query-bounded dynamic-SID program gives the exact same output distribution as running eager
`SSP.parFin (fun (_ : Fin (b + 1)) => M₀)` on the first-touch reindexed program
`(allocMachine SID b E).link prog`. -/
theorem eval_run_parFinLazy_eq_parFin_alloc {SID : Type} [DecidableEq SID]
    {ιE : Type} {E : ιE → Type} (M₀ : Machine OracleSpec.empty E) (b : ℕ) {γ : Type}
    {prog : ProbOracleComp (dynSessionSpec SID E) γ}
    (hprog : OracleComp.IsQueryBounded prog b) :
    ((parFinLazy fun _ : SID => M₀).run prog).eval =
      ((parFin fun _ : Fin (b + 1) => M₀).run ((allocMachine SID b E).link prog)).eval :=
  eval_run_parFinLazy_eq_parFin_alloc_of_costBounded M₀ b
    (hprog.of_le fun q => by cases q <;> simp)

end Allocator

end Cslib.Crypto.Protocols.SSP
