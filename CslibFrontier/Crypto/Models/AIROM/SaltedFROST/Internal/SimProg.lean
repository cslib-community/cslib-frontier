/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.Table
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Trapdoor-Free Forking Simulator Programs for Salted FROST

Defines the deterministic-interface `ProbOracleComp` simulator programs `frostSimProg` (`EUF-CMA`)
and `frostKoaSimProg` (`EUF-KOA`) emitting external queries in `FrostROInput Party G M -> F`, so
`Cslib.ProbOracleComp.coinLaw_bind_runWith_fixCoins` and
`Cslib.OracleComp.toReal_le_add_sqrt_fork_of_le` apply directly.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.FrostSimState`: lazy table, query-index map, counter,
  and log.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.simRunAdv`: indexed lazy-table runner for adversary
  callbacks.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.frostSimLoop`, `frostSimProg`, `frostKoaSimProg`:
  trapdoor-free simulator programs returning `(namedQueryIdx, (R, z, m))`.
* `Cslib.Crypto.AIROM.SaltedFROST.Internal.FrostSimInv`: extraction invariant between the state
  and the answered queries.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.Internal.isQueryBounded_frostSimProg`,
  `isQueryBounded_frostKoaSimProg`: external query bounds `(q + 1) * T + 1` and `T + 1`.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST.Internal

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal ENNReal Probability

/-! ### Simulator State and Indexed Runner -/

/-- State of the trapdoor-free indexed lazy-table simulator. -/
public structure FrostSimState (Party G M F : Type) where
  /-- Cached or programmed salt-`a` oracle entries. -/
  tbl : FrostTable Party G M F
  /-- Index of each adversary-queried (non-programmed) salt-`a` input. -/
  idx : FrostROInput Party G M → Option ℕ
  /-- Number of fresh external queries emitted so far. -/
  nextIdx : ℕ
  /-- Messages signed in previous honest signing queries. -/
  log : List M

/-- Initial empty simulator state. -/
@[expose] public def FrostSimState.empty {Party G M F : Type} : FrostSimState Party G M F :=
  ⟨fun _ => none, fun _ => none, 0, []⟩

/-- Run a single adversary computation through the indexed lazy-table handler, emitting external
queries only on uncached salt-`a` inputs. -/
@[expose] public def simRunAdv {Party G Salt M F α : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M] [DecidableEq Salt]
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) :
    ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α →
      FrostSimState Party G M F →
      ProbOracleComp (fun _ : FrostROInput Party G M => F) (α × FrostSimState Party G M F)
  | .pure v, st => pure (v, st)
  | .liftBind (.inl k) cont, st => do
    let c ← ProbOracleComp.sample (ProbComp.unifFin k)
    simRunAdv a H0 (cont c) st
  | .liftBind (.inr (a', x)) cont, st =>
    if a' = a then
      match st.tbl x with
      | some v => simRunAdv a H0 (cont v) st
      | none => do
        let v ← ProbOracleComp.query x
        let st' : FrostSimState Party G M F :=
          { tbl := Function.update st.tbl x (some v)
            idx := Function.update st.idx x (some st.nextIdx)
            nextIdx := st.nextIdx + 1
            log := st.log }
        simRunAdv a H0 (cont v) st'
    else
      simRunAdv a H0 (cont (H0 (a', x))) st

/-- Query budget preservation for `simRunAdv`. -/
public theorem isQueryBounded_simRunAdv {Party G Salt M F α : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M] [DecidableEq Salt]
    {T : ℕ} (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    {prog : ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α}
    (hprog : prog.IsQueryBounded T) (st : FrostSimState Party G M F) :
    (simRunAdv a H0 prog st).IsQueryBounded T := by
  induction hprog generalizing st with
  | pure v n => exact .pure _ n
  | liftBind q cont _ _ hih =>
    cases q with
    | inl k =>
      change (do
        let c ← ProbOracleComp.sample (ProbComp.unifFin k)
        simRunAdv a H0 (cont c) st).IsQueryBounded _
      exact ((IsQueryBounded.sample (ProbComp.unifFin k)).bind fun c => hih c st).mono (by simp)
    | inr p =>
      rcases p with ⟨a', x⟩
      change (simRunAdv a H0 (PFunctor.FreeM.liftBind (Sum.inr (a', x)) cont) st).IsQueryBounded _
      rw [simRunAdv.eq_def]
      dsimp only
      by_cases ha : a' = a
      · rw [ite_eq_left ha]
        cases htx : st.tbl x with
        | some v =>
          exact (hih v st).mono (by
            change _ ≤ _ + 1
            omega)
        | none =>
          exact ((IsQueryBounded.query x).bind fun v =>
            hih v { tbl := Function.update st.tbl x (some v)
                    idx := Function.update st.idx x (some st.nextIdx)
                    nextIdx := st.nextIdx + 1
                    log := st.log }).mono (Nat.add_comm _ _).le
      · rw [ite_eq_right ha]
        exact (hih _ st).mono (by
          change _ ≤ _ + 1
          omega)

/-! ### Step Equations for `simRunAdv` -/

section SimRunAdvSteps

variable {Party G Salt M F α : Type}
  [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M] [DecidableEq Salt]
  (a : Salt) (H0 : Salt × FrostROInput Party G M → F)

/-- `simRunAdv` returns a pure value together with the unchanged state. -/
public theorem simRunAdv_pure (v : α) (st : FrostSimState Party G M F) :
    simRunAdv a H0 (pure v) st = pure (v, st) := by
  rw [simRunAdv.eq_def]
  rfl

/-- `simRunAdv` forwards a private uniform draw unchanged. -/
public theorem simRunAdv_sample_bind (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    (st : FrostSimState Party G M F) :
    simRunAdv a H0 (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) st =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun c => simRunAdv a H0 (cont c) st := by
  rw [ProbOracleComp.sample_unifFin, simRunAdv.eq_def]
  rfl

/-- `simRunAdv` answers a foreign-salt query from the base oracle `H0`. -/
public theorem simRunAdv_query_bind_of_ne {a' : Salt} (ha : a' ≠ a) (x : FrostROInput Party G M)
    (cont : F → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    (st : FrostSimState Party G M F) :
    simRunAdv a H0 (ProbOracleComp.query (a', x) >>= cont) st =
      simRunAdv a H0 (cont (H0 (a', x))) st := by
  change simRunAdv a H0 (.liftBind (.inr (a', x)) cont) st = _
  rw [simRunAdv]
  simp only [ha, ↓reduceIte]

/-- `simRunAdv` answers a cached salt-`a` query from the table. -/
public theorem simRunAdv_query_bind_of_some {x : FrostROInput Party G M} {v : F}
    (cont : F → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    {st : FrostSimState Party G M F} (hx : st.tbl x = some v) :
    simRunAdv a H0 (ProbOracleComp.query (a, x) >>= cont) st = simRunAdv a H0 (cont v) st := by
  change simRunAdv a H0 (.liftBind (.inr (a, x)) cont) st = _
  rw [simRunAdv]
  simp only [↓reduceIte, hx]

/-- `simRunAdv` answers a single cached salt-`a` query from the table. -/
public theorem simRunAdv_query_of_some {x : FrostROInput Party G M} {v : F}
    {st : FrostSimState Party G M F} (hx : st.tbl x = some v) :
    simRunAdv a H0 (ProbOracleComp.query (a, x)) st = pure (v, st) := by
  rw [← bind_pure (ProbOracleComp.query (a, x)), simRunAdv_query_bind_of_some a H0 _ hx,
    simRunAdv_pure]

/-- `simRunAdv` forwards a fresh salt-`a` query and records its index. -/
public theorem simRunAdv_query_bind_of_none {x : FrostROInput Party G M}
    (cont : F → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) α)
    {st : FrostSimState Party G M F} (hx : st.tbl x = none) :
    simRunAdv a H0 (ProbOracleComp.query (a, x) >>= cont) st =
      ProbOracleComp.query x >>= fun v => simRunAdv a H0 (cont v)
        { tbl := Function.update st.tbl x (some v)
          idx := Function.update st.idx x (some st.nextIdx)
          nextIdx := st.nextIdx + 1
          log := st.log } := by
  change simRunAdv a H0 (.liftBind (.inr (a, x)) cont) st = _
  rw [simRunAdv]
  simp only [↓reduceIte, hx]

end SimRunAdvSteps

/-! ### Simulator State Well-Formedness -/

/-- Well-formedness of a simulator state: every query index is below the counter, and every
cached entry is either indexed or was programmed for a signed message. -/
public structure FrostSimState.WF {Party G M F : Type} (st : FrostSimState Party G M F) :
    Prop where
  /-- Every indexed entry has index strictly below `st.nextIdx`. -/
  idx_lt : ∀ x j, st.idx x = some j → j < st.nextIdx
  /-- Every cached entry is indexed or belongs to a signed message. -/
  tbl_covered : ∀ x v, st.tbl x = some v → (st.idx x).isSome ∨ x.msg ∈ st.log

/-- The empty simulator state is well formed. -/
public theorem FrostSimState.wf_empty {Party G M F : Type} :
    (FrostSimState.empty : FrostSimState Party G M F).WF :=
  ⟨fun _ _ h => by simp [FrostSimState.empty] at h,
   fun _ _ h => by simp [FrostSimState.empty] at h⟩

/-- Recording a fresh indexed entry preserves well-formedness. -/
public theorem FrostSimState.WF.fresh {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M]
    {st : FrostSimState Party G M F} (h : st.WF) (x : FrostROInput Party G M) (v : F) :
    ({ tbl := Function.update st.tbl x (some v)
       idx := Function.update st.idx x (some st.nextIdx)
       nextIdx := st.nextIdx + 1
       log := st.log } : FrostSimState Party G M F).WF := by
  refine ⟨fun y j hj => ?_, fun y w hy => ?_⟩
  · by_cases heq : y = x
    · subst heq
      simp only [Function.update_self, Option.some.injEq] at hj
      subst hj
      exact Nat.lt_succ_self _
    · simp only [Function.update_of_ne heq] at hj
      exact Nat.lt_succ_of_lt (h.idx_lt y j hj)
  · by_cases heq : y = x
    · subst heq
      exact Or.inl (by simp)
    · simp only [Function.update_of_ne heq] at hy ⊢
      exact h.tbl_covered y w hy

/-- Programming a signing session for a newly logged message preserves well-formedness. -/
public theorem FrostSimState.WF.writeSession {Party G M F : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M]
    {st : FrostSimState Party G M F} (h : st.WF) (quorum : Finset Party) (pk : G) (m : M)
    (B : CommitList Party G) (R : G) (rho : Party → F) (c : F) :
    ({ tbl := writeSession st.tbl quorum pk m B R rho c
       idx := st.idx
       nextIdx := st.nextIdx
       log := m :: st.log } : FrostSimState Party G M F).WF := by
  refine ⟨h.idx_lt, fun x v hx => ?_⟩
  by_cases hm : x.msg = m
  · exact Or.inr (hm ▸ List.mem_cons_self)
  · dsimp only at hx
    rw [writeSession_of_msg_ne st.tbl quorum pk B R rho c hm] at hx
    exact (h.tbl_covered x v hx).imp_right (List.mem_cons_of_mem m)

/-! ### Simulator Programs and Query Bounds -/

section SimPrograms

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [DecidableEq G]
  [Nonempty Salt] [DecidableEq Salt]
  [DecidableEq M]

/-- Trapdoor-free adaptive `EUF-CMA` simulator program returning `(namedIdx, (R, z, m))`. -/
@[expose] public noncomputable def frostSimLoop
    (params : Shamir.Params F Party) (I : Finset Party) (g pk : G)
    (C : Fin (params.threshold + 1) → G) (cs : I → F) (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ℕ → Option (FrostSignReply Party G F State) → FrostSimState Party G M F →
      ProbOracleComp (fun _ : FrostROInput Party G M => F) (Option ℕ × (G × F × M))
  | rem, reply, st => do
    let (resp, st1) ← simRunAdv a H0 (Badv ⟨C, cs, a, reply⟩) st
    match resp with
    | .forge m sig =>
      let (c, st2) ← simRunAdv a H0 (ProbOracleComp.query (a, .sig pk sig.R m)) st1
      let ok := decide (m ∉ st1.log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • pk)
      return (if ok then st2.idx (.sig pk sig.R m) else none, (sig.R, sig.z, m))
    | .sign quorum m corruptCommits nextState =>
      match rem with
      | 0 => return (none, (0, 0, m))
      | rem' + 1 =>
        if params.threshold + 1 ≤ quorum.card then
          let c ← ProbOracleComp.sample ($ᵗ F)
          let rho ← ProbOracleComp.sample ($ᵗ (Party → F))
          let e ← ProbOracleComp.sample ($ᵗ (Party → F))
          let z ← ProbOracleComp.sample ($ᵗ (Party → F))
          let vk := fun i => Shamir.Feldman.evalCommit C (params.point i)
          let honestC : Party → CommitPair G := fun i =>
            ⟨z i • g - rho i • (e i • g) - (c * shamirWeight params quorum i) • vk i, e i • g⟩
          let commits := mergeCommits I honestC corruptCommits
          let B := toCommitList quorum commits
          let R := groupCommit quorum commits rho
          if sessionBad st1.tbl quorum pk m B R then
            return (none, (0, 0, m))
          else
            let st3 : FrostSimState Party G M F :=
              { tbl := writeSession st1.tbl quorum pk m B R rho c
                idx := st1.idx
                nextIdx := st1.nextIdx
                log := m :: st1.log }
            let rep : FrostSignReply Party G F State :=
              { state := nextState
                honestCommits := fun i => if i ∈ quorum ∧ i ∉ I then some (honestC i) else none
                honestShares := fun i => if i ∈ quorum ∧ i ∉ I then some (z i) else none }
            frostSimLoop params I g pk C cs a H0 Badv rem' (some rep) st3
        else
          return (none, (0, 0, m))

/-- Entry point for the trapdoor-free `EUF-CMA` simulator program. -/
@[expose] public noncomputable def frostSimProg
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F) (q : ℕ)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ProbOracleComp (fun _ : FrostROInput Party G M => F) (Option ℕ × (G × F × M)) :=
  let C := Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J
  let cs : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
  frostSimLoop params I g pk C cs a H0 Badv q none FrostSimState.empty

/-- Entry point for the trapdoor-free `EUF-KOA` simulator program. -/
@[expose] public noncomputable def frostKoaSimProg
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F)
    (Badv : SaltedFrostKoaOnline F Party G Salt M params I) :
    ProbOracleComp (fun _ : FrostROInput Party G M => F) (Option ℕ × (G × F × M)) := do
  let C := Shamir.Feldman.interpCoeffCommitOfShares params g J pk σ_J
  let cs : I → F := fun i => σ_J ⟨i.val, hIJ i.property⟩
  let ((m, sig), st1) ← simRunAdv a H0 (Badv ⟨C, cs, a⟩) FrostSimState.empty
  let (c, st2) ← simRunAdv a H0 (ProbOracleComp.query (a, .sig pk sig.R m)) st1
  let ok := decide (sig.salt = a ∧ sig.z • g = sig.R + c • pk)
  return (if ok then st2.idx (.sig pk sig.R m) else none, (sig.R, sig.z, m))

omit [Nonempty Salt] in
private theorem isQueryBounded_frostSimLoop {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g pk : G)
    (C : Fin (params.threshold + 1) → G) (cs : I → F) (a : Salt)
    (H0 : Salt × FrostROInput Party G M → F)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    ∀ (rem : ℕ) (reply : Option (FrostSignReply Party G F State))
      (st : FrostSimState Party G M F),
      (frostSimLoop params I g pk C cs a H0 Badv rem reply st).IsQueryBounded
        ((rem + 1) * T + 1)
  | rem, reply, st => by
    unfold frostSimLoop
    refine ((isQueryBounded_simRunAdv a H0 (hB _) st).bind (m := rem * T + 1)
      fun (resp, st1) => ?_).mono (by
        ring_nf
        omega)
    cases resp with
    | forge m sig =>
      exact ((isQueryBounded_simRunAdv a H0
        (IsQueryBounded.query (a, .sig pk sig.R m)) st1).bind (m := 0)
        fun _ => .pure _ 0).mono (Nat.le_add_left 1 (rem * T))
    | sign quorum m corruptCommits nextState =>
      cases rem with
      | zero => exact .pure _ _
      | succ rem' =>
        dsimp only
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · rw [ite_eq_left hauth]
          refine ((IsQueryBounded.sample ($ᵗ F)).bind fun c =>
            (IsQueryBounded.sample ($ᵗ (Party → F))).bind fun rho =>
              (IsQueryBounded.sample ($ᵗ (Party → F))).bind fun e =>
                (IsQueryBounded.sample ($ᵗ (Party → F))).bind (m := (rem' + 1) * T + 1) fun z =>
                  ?_).mono (by
              simp only [Nat.zero_add]
              ring_nf
              omega)
          split_ifs
          · exact .pure _ _
          · exact isQueryBounded_frostSimLoop params I g pk C cs a H0 hB rem' _ _
        · rw [ite_eq_right hauth]
          exact .pure _ _

omit [Nonempty Salt] in
/-- `frostSimProg` makes at most `(q + 1) * T + 1` external queries. -/
public theorem isQueryBounded_frostSimProg {q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (frostSimProg params I J hIJ g pk a H0 σ_J q Badv).IsQueryBounded ((q + 1) * T + 1) :=
  isQueryBounded_frostSimLoop params I g pk _ _ a H0 hB q none FrostSimState.empty

omit [Fintype F] [Nonempty Salt] in
/-- `frostKoaSimProg` makes at most `T + 1` external queries. -/
public theorem isQueryBounded_frostKoaSimProg {T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (g pk : G) (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (σ_J : J → F)
    {Badv : SaltedFrostKoaOnline F Party G Salt M params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (frostKoaSimProg params I J hIJ g pk a H0 σ_J Badv).IsQueryBounded (T + 1) := by
  unfold frostKoaSimProg
  refine ((isQueryBounded_simRunAdv a H0 (hB _) FrostSimState.empty).bind fun ((m, sig), st1) =>
    (isQueryBounded_simRunAdv a H0 (IsQueryBounded.query (a, .sig pk sig.R m)) st1).bind
      fun _ => .pure _ 0).mono (by omega)

/-! ### Extraction Invariant for `runWithAnswers` -/

/-- State invariant connecting cached table entries, query indices, signed log, and recorded
external query trace under `runWithAnswers`. -/
public structure FrostSimInv (default : F) (answers0 : List F)
    (queries : List (FrostROInput Party G M)) (st : FrostSimState Party G M F) : Prop
    extends st.WF where
  /-- `st.nextIdx` equals the number of external queries emitted so far. -/
  nextIdx_eq : st.nextIdx = queries.length
  /-- Every indexed entry matches the recorded query and answer in `answers0`. -/
  idx_spec : ∀ x j, st.idx x = some j →
    queries[j]? = some x ∧ st.tbl x = some (answers0.getD j default)

omit [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]
  [DecidableEq G] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M] in
/-- `FrostSimState.empty` satisfies `FrostSimInv` against an empty query list. -/
public theorem frostSimInv_empty (default : F) (answers0 : List F) :
    FrostSimInv (Party := Party) (G := G) (M := M) default answers0 [] FrostSimState.empty :=
  ⟨FrostSimState.wf_empty, rfl, fun _ _ h => by simp [FrostSimState.empty] at h⟩

omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] [Nonempty Salt] [DecidableEq Salt] in
/-- Recording a fresh query answered by the next list entry preserves `FrostSimInv`. -/
public theorem frostSimInv_step_fresh (default : F) (answers0 : List F)
    {queries : List (FrostROInput Party G M)} {st : FrostSimState Party G M F}
    (hinv : FrostSimInv default answers0 queries st)
    {x : FrostROInput Party G M} :
    FrostSimInv default answers0 (queries ++ [x])
      { tbl := Function.update st.tbl x (some (answers0.getD st.nextIdx default))
        idx := Function.update st.idx x (some st.nextIdx)
        nextIdx := st.nextIdx + 1
        log := st.log } := by
  refine ⟨hinv.toWF.fresh x _, by simp [hinv.nextIdx_eq], fun y j hj => ?_⟩
  by_cases heq : y = x
  · subst heq
    simp only [Function.update_self, Option.some.injEq] at hj
    subst hj
    refine ⟨?_, by simp⟩
    rw [List.getElem?_append_right hinv.nextIdx_eq.symm.le, hinv.nextIdx_eq, Nat.sub_self]
    rfl
  · simp only [Function.update_of_ne heq] at hj ⊢
    obtain ⟨hqj, htj⟩ := hinv.idx_spec y j hj
    have hlt : j < queries.length := hinv.nextIdx_eq ▸ hinv.idx_lt y j hj
    exact ⟨by rwa [List.getElem?_append_left hlt], htj⟩

omit [Field F] [Fintype F] [AddCommGroup G] [Module F G] [Nonempty Salt] [DecidableEq Salt] in
/-- Programming a fresh signing session preserves `FrostSimInv`. -/
public theorem frostSimInv_writeSession (default : F) (answers0 : List F)
    {queries : List (FrostROInput Party G M)} {st : FrostSimState Party G M F}
    (hinv : FrostSimInv default answers0 queries st)
    {quorum : Finset Party} {pk : G} {m : M} {B : CommitList Party G} {R : G}
    (hfresh : sessionBad st.tbl quorum pk m B R = false) (rho : Party → F) (c : F) :
    FrostSimInv default answers0 queries
      { tbl := writeSession st.tbl quorum pk m B R rho c
        idx := st.idx
        nextIdx := st.nextIdx
        log := m :: st.log } := by
  simp only [sessionBad, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists,
    not_and] at hfresh
  refine ⟨hinv.toWF.writeSession quorum pk m B R rho c, hinv.nextIdx_eq, fun x j hj => ?_⟩
  obtain ⟨hqj, htj⟩ := hinv.idx_spec x j hj
  refine ⟨hqj, ?_⟩
  cases x with
  | rho i m' B' =>
    by_cases h : i ∈ quorum ∧ m' = m ∧ B' = B
    · rcases h with ⟨hi, rfl, rfl⟩
      exact absurd (by simp [htj]) (hfresh.1 i hi)
    · simp [writeSession, h, htj]
  | sig pk' R' m' =>
    by_cases h : pk' = pk ∧ R' = R ∧ m' = m
    · rcases h with ⟨rfl, rfl, rfl⟩
      exact absurd hfresh.2 (by simp [htj])
    · simp [writeSession, h, htj]

end SimPrograms

end Cslib.Crypto.AIROM.SaltedFROST.Internal
