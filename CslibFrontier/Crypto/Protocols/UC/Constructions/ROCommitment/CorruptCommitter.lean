/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
import CslibFrontier.Probability.PMF.Union

/-!
# Random-Oracle UC Commitment: Corrupted-Committer Straight-Line Extraction

This module provides shared real-world and ideal-world step-evaluation lemmas for
`roCommitProtocol` and `roCommitSim` (defined in
`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic`), and proves the
corrupted-committer (`C = {0}`) straight-line extraction bound
`advantage_roCommit_corruptCommitter`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_real_inl_pure`,
  `Cslib.Crypto.Protocols.UC.closeEval_real_inl_commit`,
  `Cslib.Crypto.Protocols.UC.closeEval_real_deliverOpen_query`,
  `Cslib.Crypto.Protocols.UC.closeEval_ideal_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_fcom_queryNet_inl`,
  `Cslib.Crypto.Protocols.UC.closeEval_fcom_queryNet_inr`: single-step evaluation laws.
* `Cslib.Crypto.Protocols.UC.advantage_roCommit_corruptCommitter`: concrete straight-line
  extraction bound `(pZ.eval κ).choose 2 / 2 ^ outBits κ` for `C = {0}`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

/-! ### Private list and step-evaluation helpers -/

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem eq_of_nodup_map_snd {α β : Type} {l : List (α × β)}
    (hnd : (l.map Prod.snd).Nodup) {x y : α × β} (hx : x ∈ l) (hy : y ∈ l)
    (h : x.2 = y.2) : x = y := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx_tl <;>
      rcases List.mem_cons.mp hy with rfl | hy_tl
    · rfl
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨y, hy_tl, h.symm⟩))
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨x, hx_tl, h⟩))
    · exact ih hnd.2 hx_tl hy_tl

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      rw [hk] at h
      obtain ⟨rfl⟩ := Option.some.inj h
      obtain rfl := eq_of_beq hk
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Evaluating an honest-party input on `roCommitProtocol` when `roCommitHybrid` returns a
pure value leaves `F_ro` untouched. -/
theorem closeEval_real_inl_pure (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput)
    (st st' : CommitterState ℕ ROCommitQuery × ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (r : Option CommitmentOutput)
    (h : ((roCommitHybrid saltBits κ C).handle (.inl (i, x))).run st = pure (r, st')) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inl (i, x))).run (st, ro)) = PMF.pure (r, (st', ro)) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  erw [closeEval_comp_handle]
  have hl : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle (.inl (i, x))).run st =
      pure (r, st') := by
    change liftParty (((roCommitHybrid saltBits κ C).handle (.inl (i, x))).run st) = _
    erw [h, liftParty_pure]; rfl
  erw [hl, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Evaluating honest committer `.commit b` on `roCommitProtocol` samples a salt and runs
`memoize` on `F_ro`. -/
theorem closeEval_real_inl_commit (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C) (b : Bool) (rState : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) (hsec : ro.secParam = κ) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inl (0, .commit b))).run ((.idle, rState), ro)) =
      (dyadicSample saltBits κ).eval.bind fun r =>
        (memoize (fun _ => (dyadicSample outBits κ).eval) (b, r) ro.cache).map
          fun (h, cache') =>
            ((none : Option CommitmentOutput),
              ((.committed h (b, r), rState), { ro with cache := cache' })) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ h0]
  erw [closeEval_comp_handle]
  have hhyb : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle
        (.inl (0, .commit b))).run (.idle, rState) =
      ProbOracleComp.sample (dyadicSample saltBits κ) >>= fun r =>
        queryParty (0 : Fin 2) (b, r) >>= fun mh =>
          match mh with
          | some h => pure ((none : Option CommitmentOutput), (.committed h (b, r), rState))
          | none => pure ((none : Option CommitmentOutput), (.idle, rState)) := by
    change liftParty (((roCommitHybrid saltBits κ C).handle (.inl (0, .commit b))).run
      (.idle, rState)) = _
    simp only [roCommitHybrid, h0, ↓reduceIte, StateT.run, liftParty_bind, liftParty_sample,
      liftParty_query]
    congr 1 with r
    congr 1 with mh
    cases mh <;> rfl
  erw [hhyb, Machine.runFrom_bind, Machine.runFrom_sample]
  simp only [Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
    PMF.map_bind, PMF.bind_map, Function.comp_apply]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [corruptRouter_handle_inl_of_notMem _ _ h0]
  simp only [Machine.closeEval_bind, PMF.map_bind]
  erw [closeEval_toProtocol_inl, eval_fro_onInput]
  erw [hsec, PMF.bind_map]
  rw [PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨h, cache'⟩ => ?_)
  erw [Function.comp_apply]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

/-- Evaluating `.deliverOpen o` on `roCommitProtocol` when receiver `1` is honest and
verifies against `F_ro` runs `memoize` on `F_ro`. -/
theorem closeEval_real_deliverOpen_query (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (comm : CommitterState ℕ ROCommitQuery)
    (h : ℕ) (o : ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ)
    (hsec : ro.secParam = κ)
    (hcond : (0 : Fin 2) ∈ C ∨ ∃ h', comm = .opened h' o) :
    Machine.closeEval (((corruptRouter C (roCommitProtocol saltBits outBits κ C)).handle
        (.inr (.inr (.inl (.deliverOpen o))))).run ((comm, .committed h), ro)) =
      (memoize (fun _ => (dyadicSample outBits κ).eval) o ro.cache).map fun (v, cache') =>
        ((.inr (.inl .ack) : RoutedNetR CommitmentOutput ROCommitFullNetR),
          ((comm, if v = h then .opened o.1 else .committed h), { ro with cache := cache' })) := by
  rw [corruptRouter_handle_inr_inr]
  erw [closeEval_stateMap, closeEval_comp_handle]
  have hhyb : ((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
      (NR := RoutedNetR ℕ ℕ) (roCommitHybrid saltBits κ C)).handle
        (.inr (.inl (.deliverOpen o)))).run (comm, .committed h) =
      queryParty (1 : Fin 2) o >>= fun mh =>
        pure ((.inl .ack : ROCommitFullNetR),
          (comm, if mh = some h then .opened o.1 else .committed h)) := by
    change liftParty ((Sum.inl <$> (roCommitHybrid saltBits κ C).handle
      (.inr (.deliverOpen o))).run (comm, .committed h)) = _
    have hinner : ((roCommitHybrid saltBits κ C).handle (.inr (.deliverOpen o))).run
        (comm, .committed h) =
        ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ) (1, o) >>= fun mh =>
          pure (.ack, (comm, if mh = some h then .opened o.1 else .committed h)) := by
      rcases hcond with h0 | ⟨h', rfl⟩
      · simp [roCommitHybrid, h1, h0, StateT.run]
      · by_cases h0 : (0 : Fin 2) ∈ C <;> simp [roCommitHybrid, h1, h0, StateT.run]
    erw [StateT.run_map, hinner, map_bind]
    simp only [liftParty_bind, liftParty_query]
    rfl
  erw [hhyb, Machine.runFrom_bind, Machine.runFrom_query]
  rw [corruptRouter_handle_inl_of_notMem _ _ h1]
  simp only [Machine.closeEval_bind, PMF.map_bind]
  erw [closeEval_toProtocol_inl, eval_fro_onInput]
  erw [hsec, PMF.bind_map, PMF.map_bind]
  rw [PMF.map]
  refine congrArg (PMF.bind _) (funext fun ⟨v, cache'⟩ => ?_)
  erw [Function.comp_apply]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
  simp only [Option.some.injEq]
  rfl

/-- Evaluating an honest-party input on `execMachine fcom.toProtocol (roCommitSim ...)`
reduces directly to `fcom.onInput`. -/
theorem closeEval_ideal_inl (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput) (s : ROCommitSimState) (sF : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ C).handle
        (.inl (i, x))).run (s, sF)) =
      (((fcom.onInput i x).run sF).eval).map fun (r, sF') => (r, (s, sF')) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
  erw [closeEval_toProtocol_inl]
  rfl

/-- Evaluating a corrupted-party `queryNet (.inl (i, x))` against `corruptRouter C fcom`. -/
theorem closeEval_fcom_queryNet_inl (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : CommitmentInput) (sF : CommitmentState) :
    Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (queryNet (.inl (i, x)))) sF) =
      if i ∈ C then
        (((fcom.onInput i x).run sF).eval).map fun (r, sF') => ((.inl r), sF')
      else
        PMF.pure (.inl none, sF) := by
  change Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
    (ProbOracleComp.query (.inr (.inl (i, x)))) sF) = _
  erw [Machine.runFrom_query]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
    erw [closeEval_stateMap, closeEval_toProtocol_inl]; rfl
  · simp only [hi, ↓reduceIte]
    rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    erw [closeEval_statePure]; rfl

/-- Evaluating a backdoor `queryNet (.inr q)` against `corruptRouter C fcom`. -/
theorem closeEval_fcom_queryNet_inr (κ : ℕ) (C : Finset (Fin 2))
    (q : CommitmentBackdoor) (sF : CommitmentState) :
    Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 CommitmentInput CommitmentOutput)
        (queryNet (.inr q))) sF) =
      (((fcom.onBackdoor q).run sF).eval).map fun (r, sF') => ((.inr r), sF') := by
  change Machine.closeEval ((corruptRouter C (fcom.toProtocol κ C)).runFrom
    (ProbOracleComp.query (.inr (.inr q))) sF) = _
  erw [Machine.runFrom_query, corruptRouter_handle_inr_inr]
  erw [closeEval_stateMap, closeEval_toProtocol_inr]; rfl

/-! ### Case `C = {0}`: corrupted committer (straight-line extraction) -/

private structure C0Base : Type where
  cache : List (ROCommitQuery × ℕ)
  recState : ROReceiverState
  extracted : Option Bool
  deriving DecidableEq

private def c0Forbidden (s : C0Base) : List ℕ :=
  (match s.recState, s.extracted with
   | .committed h, none => [h]
   | _, _ => []) ++ s.cache.map Prod.snd

private def c0IsBadDigest (s : C0Base) (v : ℕ) : Bool :=
  decide (v ∈ c0Forbidden s)

private noncomputable def c0Eval (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery) (s : C0Base) :
    PMF (ℕ × List (ROCommitQuery × ℕ) × Bool) :=
  match s.cache.lookup q with
  | some v => PMF.pure (v, s.cache, false)
  | none => (dyadicSample outBits κ).eval.map fun v => (v, (q, v) :: s.cache, c0IsBadDigest s v)

private theorem c0Eval_map_fst (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery) (s : C0Base) :
    (c0Eval outBits κ q s).map (fun (v, cache', _) => (v, cache')) =
      memoize (fun _ => (dyadicSample outBits κ).eval) q s.cache := by
  unfold c0Eval memoize
  cases h : s.cache.lookup q with
  | some v => simp [PMF.pure_map]
  | none => simp [PMF.map_comp]; rfl

private noncomputable def c0Step (isReal : Bool) (outBits : ℕ → ℕ) (κ : ℕ) :
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ) →
      C0Base → PMF (ROExecSpec q × (C0Base × Bool))
  | .inl (i, x), s =>
      if i = 0 then PMF.pure (none, (s, false))
      else
        let out : Option CommitmentOutput :=
          match x, s.recState with
          | .query, .committed _ => some .receipt
          | .query, .opened b => some (.opened b)
          | _, _ => none
        PMF.pure (out, (s, false))
  | .inr (.inl _), s => PMF.pure (.inl none, (s, false))
  | .inr (.inr (.inl .readCommit)), s => PMF.pure (.inr (.inl (.commitMsg none)), (s, false))
  | .inr (.inr (.inl .readOpen)), s => PMF.pure (.inr (.inl (.openMsg none)), (s, false))
  | .inr (.inr (.inl (.deliverCommit c))), s =>
      match s.recState with
      | .waiting =>
          PMF.pure (.inr (.inl .ack),
            ({ s with recState := .committed c, extracted := findPreimageBit s.cache c }, false))
      | _ => PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inl (.deliverOpen o))), s =>
      match s.recState with
      | .committed h =>
          (c0Eval outBits κ o s).map fun (v, cache', bad) =>
            let openOk : Bool :=
              if isReal then decide (v = h)
              else decide (v = h ∧ s.extracted = some o.1)
            let rec' := if openOk then .opened o.1 else .committed h
            (.inr (.inl .ack), ({ s with cache := cache', recState := rec' }, bad))
      | _ => PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inr (.inl (i, q)))), s =>
      if i = 0 then
        (c0Eval outBits κ q s).map fun (v, cache', bad) =>
          (.inr (.inr (.inl (some v))), ({ s with cache := cache' }, bad))
      else PMF.pure (.inr (.inr (.inl none)), (s, false))
  | .inr (.inr (.inr (.inr q))), s =>
      (c0Eval outBits κ q s).map fun (v, cache', bad) =>
        (.inr (.inr (.inr v)), ({ s with cache := cache' }, bad))

private def C0Inv (st : C0Base × Bool) : Prop :=
  let s := st.1
  (s.cache.map Prod.snd).Nodup ∧
  (∀ h, s.recState = .committed h → s.extracted = none → h ∉ s.cache.map Prod.snd) ∧
  (∀ h b₀, s.recState = .committed h → s.extracted = some b₀ →
    ∃ e ∈ s.cache, e.2 = h ∧ e.1.1 = b₀)

private theorem c0_real_proj (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)) (z : List Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step true outBits κ)) (Z κ z)
      ({ cache := [], recState := .waiting, extracted := none }, false)).map Prod.fst =
      (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0} Z κ z).eval := by
  rw [exec_dummyAdversary,
    eval_machine_run_of_pure_init _ _ (closeEval_real_init saltBits outBits κ {0})]
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  let rep : C0Base → (CommitterState ℕ ROCommitQuery × ROReceiverState) ×
      RandomOracleState ROCommitQuery ℕ :=
    fun s => ((.idle, s.recState), { secParam := κ, cache := s.cache })
  have hmap : (ProbOracleComp.runWith (fun q s =>
        (c0Step true outBits κ q s).map (Prod.map id Prod.fst)) (Z κ z)
        { cache := [], recState := .waiting, extracted := none }).map (Prod.map id rep) =
      ProbOracleComp.runWith (fun q st =>
        Machine.closeEval (((corruptRouter {0} (roCommitProtocol saltBits outBits κ {0})).handle
          q).run st)) (Z κ z) ((.idle, .waiting), { secParam := κ, cache := [] }) := by
    refine ProbOracleComp.runWith_map_state _ _ rep (fun q s => ?_) (Z κ z) _
    dsimp only [rep]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl
      · rw [corruptRouter_handle_inl_of_mem _ _ h0]
        erw [closeEval_statePure]
        simp only [c0Step, ↓reduceIte, PMF.pure_map]; rfl
      · have hhyb : ((roCommitHybrid saltBits κ {0}).handle (.inl (1, x))).run (.idle, s.recState) =
            pure (match x, s.recState with
              | .query, .committed _ => some .receipt
              | .query, .opened b => some (.opened b)
              | _, _ => none, (.idle, s.recState)) := by
          cases x <;> cases s.recState <;> simp [roCommitHybrid, h1, StateT.run]
        erw [closeEval_real_inl_pure saltBits outBits κ {0} h1 x (.idle, s.recState)
          (.idle, s.recState) { secParam := κ, cache := s.cache } _ hhyb]
        simp [c0Step, PMF.pure_map]
    · erw [closeEval_real_inr_inl]
      simp [c0Step, PMF.pure_map]
    · cases q with
      | readCommit =>
        erw [closeEval_real_plainNet_pure saltBits outBits κ {0} _ (.idle, s.recState)
          (.idle, s.recState) _ (.commitMsg none) (by simp [roCommitHybrid, StateT.run])]
        simp [c0Step, PMF.pure_map]
      | readOpen =>
        erw [closeEval_real_plainNet_pure saltBits outBits κ {0} _ (.idle, s.recState)
          (.idle, s.recState) _ (.openMsg none) (by simp [roCommitHybrid, StateT.run])]
        simp [c0Step, PMF.pure_map]
      | deliverCommit c =>
        cases hr : s.recState with
        | waiting =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ {0} _ (.idle, .waiting)
            (.idle, .committed c) _ .ack (by simp [roCommitHybrid, h0, h1, StateT.run])]
          simp [c0Step, hr, PMF.pure_map]
        | committed h =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ {0} _ (.idle, .committed h)
            (.idle, .committed h) _ .ack (by simp [roCommitHybrid, h1, StateT.run])]
          simp [c0Step, hr, PMF.pure_map]
        | opened b =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ {0} _ (.idle, .opened b)
            (.idle, .opened b) _ .ack (by simp [roCommitHybrid, h1, StateT.run])]
          simp [c0Step, hr, PMF.pure_map]
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ {0} _ (.idle, .waiting)
            (.idle, .waiting) _ .ack (by simp [roCommitHybrid, h1, StateT.run])]
          simp [c0Step, hr, PMF.pure_map]
        | committed h =>
          erw [closeEval_real_deliverOpen_query saltBits outBits κ {0} h1 .idle h o
            { secParam := κ, cache := s.cache } rfl (Or.inl h0)]
          simp only [c0Step, hr, ↓reduceIte, decide_eq_true_eq, PMF.map_comp]
          rw [← c0Eval_map_fst outBits κ o s, PMF.map_comp]
          rfl
        | opened b =>
          erw [closeEval_real_plainNet_pure saltBits outBits κ {0} _ (.idle, .opened b)
            (.idle, .opened b) _ .ack (by simp [roCommitHybrid, h1, StateT.run])]
          simp [c0Step, hr, PMF.pure_map]
    · erw [closeEval_real_roParty]
      rcases fin2_cases i with rfl | rfl
      · simp only [c0Step, h0, ↓reduceIte, PMF.map_comp]
        rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]
        rfl
      · simp [c0Step, h1, one_ne_zero, PMF.pure_map, Prod.map]
    · erw [closeEval_real_roBackdoor]
      simp only [c0Step, PMF.map_comp]
      rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]
      rfl
  have hflag := ProbOracleComp.runWith_withBadFlag_map_fst (c0Step true outBits κ)
    (fun q s => (c0Step true outBits κ q s).map (Prod.map id Prod.fst))
    (fun _ _ => rfl) (Z κ z) { cache := [], recState := .waiting, extracted := none } false
  have h1' := congrArg (PMF.map Prod.fst) hflag
  have h2' := congrArg (PMF.map Prod.fst) hmap
  simp only [PMF.map_comp] at h1' h2'
  exact h1'.trans h2'

private theorem c0_ideal_proj (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)) (z : List Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step false outBits κ)) (Z κ z)
      ({ cache := [], recState := .waiting, extracted := none }, false)).map Prod.fst =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) {0} Z κ z).eval := by
  rw [exec, eval_machine_run_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ {0})]
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by simp
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by simp
  let rep : C0Base → ROCommitSimState × CommitmentState := fun s =>
    ({ cache := s.cache
       recState := match s.recState with
         | .waiting => .waiting
         | .committed h => .committed h
         | .opened _ => .opened
       extracted := s.extracted },
     match s.recState with
     | .waiting => .idle
     | .committed _ =>
         .active (s.extracted.getD false)
           { opened := false, recDelivered := true, openDelivered := false }
     | .opened _ =>
         .active (s.extracted.getD false)
           { opened := true, recDelivered := true, openDelivered := true })
  let inv : C0Base → Prop := fun s => ∀ b, s.recState = .opened b → s.extracted = some b
  have hpres : ∀ q s, inv s → ∀ a s',
      (a, s') ∈ ((c0Step false outBits κ q s).map (Prod.map id Prod.fst)).support → inv s' := by
    intro q s hs a s' hm
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl <;>
        (simp only [c0Step, ↓reduceIte, one_ne_zero, PMF.pure_map, PMF.mem_support_pure_iff] at hm
         obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs)
    · simp only [c0Step, PMF.pure_map, PMF.mem_support_pure_iff] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
    · cases q with
      | readCommit | readOpen =>
        simp only [c0Step, PMF.pure_map, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      | deliverCommit c =>
        cases hr : s.recState with
        | waiting =>
          simp only [c0Step, hr, PMF.pure_map, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; intro b hb; cases hb
        | committed h | opened b₀ =>
          simp only [c0Step, hr, PMF.pure_map, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting | opened b₀ =>
          simp only [c0Step, hr, PMF.pure_map, PMF.mem_support_pure_iff] at hm
          obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
        | committed h =>
          simp only [c0Step, hr, Bool.false_eq_true, ↓reduceIte, PMF.map_comp,
            PMF.mem_support_map_iff] at hm
          obtain ⟨⟨v, cache', bad⟩, _, heq⟩ := hm
          have hs' : s' = { s with
              cache := cache'
              recState := if decide (v = h ∧ s.extracted = some o.1) then .opened o.1
                     else .committed h } := (congrArg Prod.snd heq).symm
          rw [hs']
          intro b hb
          dsimp only at hb
          by_cases hcond : v = h ∧ s.extracted = some o.1
          · simp only [decide_eq_true hcond, ↓reduceIte, ROReceiverState.opened.injEq] at hb
            rw [← hb]; exact hcond.2
          · simp only [decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte] at hb
            cases hb
    · rcases fin2_cases i with rfl | rfl
      · simp only [c0Step, ↓reduceIte, PMF.map_comp, PMF.mem_support_map_iff] at hm
        obtain ⟨⟨v, cache', bad⟩, _, heq⟩ := hm
        have hs' : s' = { s with cache := cache' } := (congrArg Prod.snd heq).symm
        rw [hs']; exact hs
      · simp only [c0Step, one_ne_zero, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff] at hm
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm; exact hs
    · simp only [c0Step, PMF.map_comp, PMF.mem_support_map_iff] at hm
      obtain ⟨⟨v, cache', bad⟩, _, heq⟩ := hm
      have hs' : s' = { s with cache := cache' } := (congrArg Prod.snd heq).symm
      rw [hs']; exact hs
  have hstep : ∀ q s, inv s →
      ((c0Step false outBits κ q s).map (Prod.map id Prod.fst)).map (fun (a, s') => (a, rep s')) =
      Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ {0}).handle
        q).run (rep s)) := by
    intro q s hs
    dsimp only [rep]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl
      · erw [execMachine_handle_inl_of_mem _ _ _ _ h0]
        erw [closeEval_statePure]
        simp only [c0Step, ↓reduceIte, PMF.pure_map]; rfl
      · erw [closeEval_ideal_inl saltBits outBits κ {0} h1 x]
        cases hr : s.recState with
        | waiting =>
          cases x <;> (simp [c0Step, hr, one_ne_zero, fcom, StateT.run, ProbComp.eval_pure,
            PMF.pure_map, Prod.map]; rfl)
        | committed h =>
          cases x <;> (simp [c0Step, hr, one_ne_zero, fcom, StateT.run, ProbComp.eval_pure,
            PMF.pure_map, Prod.map]; rfl)
        | opened b =>
          have hext : s.extracted = some b := hs b hr
          cases x <;> (simp [c0Step, hr, hext, one_ne_zero, fcom, StateT.run,
            ProbComp.eval_pure, PMF.pure_map, Prod.map]; rfl)
    · erw [closeEval_ideal_inr_inl]
      simp only [c0Step, PMF.pure_map]; rfl
    · cases q with
      | readCommit =>
        erw [closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, ↓reduceIte, StateT.run,
          Machine.liftRightProgram_pure, c0Step]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map,
          PMF.pure_map]; rfl
      | readOpen =>
        erw [closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, ↓reduceIte, StateT.run,
          Machine.liftRightProgram_pure, c0Step]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map,
          PMF.pure_map]; rfl
      | deliverCommit c =>
        cases hr : s.recState with
        | waiting =>
          erw [closeEval_comp_handle]
          simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hr, ↓reduceIte,
            StateT.run, c0Step, Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
          erw [Machine.runFrom_bind, Machine.closeEval_bind,
            closeEval_fcom_queryNet_inl κ {0} 0 _ .idle]
          simp only [h0, ↓reduceIte, fcom, StateT.run, eq_self, ProbComp.eval_pure, PMF.pure_map]
          erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
            closeEval_fcom_queryNet_inr κ {0} .deliverCommit]
          simp only [fcom, CommitmentState.committed, StateT.run, ProbComp.eval_pure, PMF.pure_map]
          erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
        | committed h | opened b =>
          erw [closeEval_comp_handle]
          simp only [liftAdversary, Machine.liftRight, roCommitSim, h1, hr, ↓reduceIte, StateT.run,
            Machine.liftRightProgram_pure, c0Step, PMF.pure_map, Prod.map]
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting | opened b =>
          erw [closeEval_comp_handle]
          simp only [liftAdversary, Machine.liftRight, roCommitSim, h1, hr, ↓reduceIte, StateT.run,
            Machine.liftRightProgram_pure, c0Step, PMF.pure_map, Prod.map]
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
        | committed h =>
          erw [closeEval_comp_handle]
          simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hr, ↓reduceIte,
            StateT.run, c0Step, Bool.false_eq_true, Machine.liftRightProgram_bind]
          erw [Machine.runFrom_bind, Machine.closeEval_bind, closeEval_simROEval]
          simp only [PMF.map_bind, PMF.bind_map, Function.comp_apply, PMF.map_comp]
          rw [← c0Eval_map_fst outBits κ o s, PMF.bind_map, PMF.map]
          refine congrArg (PMF.bind _) (funext fun ⟨v, cache', bad⟩ => ?_)
          dsimp only [Function.comp_apply, Prod.map]
          by_cases hcond : v = h ∧ s.extracted = some o.1
          · simp only [hcond.1, hcond.2, and_self, decide_true, ↓reduceIte,
              Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
            erw [Machine.runFrom_bind, Machine.closeEval_bind,
              closeEval_fcom_queryNet_inl κ {0} 0 .openCom]
            simp only [h0, ↓reduceIte, fcom, StateT.run, eq_self, ProbComp.eval_pure, PMF.pure_map]
            erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
              closeEval_fcom_queryNet_inr κ {0} .deliverOpen]
            simp only [fcom, StateT.run, Bool.true_and, ↓reduceIte, ProbComp.eval_pure,
              PMF.pure_map]
            erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
          · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte,
              Machine.liftRightProgram_pure]
            erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [closeEval_ideal_roParty]
      rcases fin2_cases i with rfl | rfl
      · simp only [c0Step, h0, ↓reduceIte, PMF.map_comp]
        rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]; rfl
      · simp [c0Step, h1, one_ne_zero, PMF.pure_map, Prod.map]; rfl
    · erw [closeEval_ideal_roBackdoor]
      simp only [c0Step, PMF.map_comp]
      rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]; rfl
  have hinv0 : inv { cache := [], recState := .waiting, extracted := none } := fun _ h => by cases h
  have hmap := ProbOracleComp.runWith_map_state_of_invariant
    (fun q s => (c0Step false outBits κ q s).map (Prod.map id Prod.fst))
    (fun q st => Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ
      {0}).handle q).run st)) rep inv hpres hstep (Z κ z)
    { cache := [], recState := .waiting, extracted := none } hinv0
  have hflag := ProbOracleComp.runWith_withBadFlag_map_fst (c0Step false outBits κ)
    (fun q s => (c0Step false outBits κ q s).map (Prod.map id Prod.fst))
    (fun _ _ => rfl) (Z κ z) { cache := [], recState := .waiting, extracted := none } false
  have h1' := congrArg (PMF.map Prod.fst) hflag
  have h2' := congrArg (PMF.map Prod.fst) hmap
  simp only [PMF.map_comp] at h1' h2'
  exact h1'.trans h2'

/-- When committer `0` is corrupted (`C = {0}`), `roCommitProtocol` and `fcom` with `roCommitSim`
have distinguishing advantage at most `(pZ.eval κ).choose 2 / 2 ^ outBits κ`. -/
theorem advantage_roCommit_corruptCommitter (saltBits outBits : ℕ → ℕ)
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    advantage (roCommitProtocol saltBits outBits) fcom.toProtocol
      (dummyAdversary 2 _ _) (roCommitSim saltBits outBits) {0} Z κ z ≤
      ((pZ.eval κ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ := by
  let s₀ : C0Base × Bool := ({ cache := [], recState := .waiting, extracted := none }, false)
  let h₁ := OracleComp.withBadFlag (c0Step true outBits κ)
  let h₂ := OracleComp.withBadFlag (c0Step false outBits κ)
  have hinv₁ : ∀ q st, C0Inv st → ¬OracleComp.FlagBad st → ∀ a st',
      (a, st') ∈ (h₁ q st).support → ¬OracleComp.FlagBad st' → C0Inv st' := by
    intro q ⟨s, flag⟩ hinv hnf a ⟨s', flag'⟩ hmem hnf'
    have hfl : flag = false := Bool.eq_false_iff.mpr hnf
    have hfl' : flag' = false := Bool.eq_false_iff.mpr hnf'
    subst hfl; subst hfl'
    have hstep_mem : (a, (s', false)) ∈ (c0Step true outBits κ q s).support := by
      simpa [h₁, OracleComp.withBadFlag] using hmem
    obtain ⟨hnd, hnone, hsome⟩ := hinv
    have hc0 : ∀ {q₀ : ROCommitQuery} {v : ℕ} {cache' : List (ROCommitQuery × ℕ)},
        (v, cache', false) ∈ (c0Eval outBits κ q₀ s).support →
        (cache'.map Prod.snd).Nodup ∧
        (∀ h, s.recState = .committed h → s.extracted = none → h ∉ cache'.map Prod.snd) ∧
        (∀ h b₀, s.recState = .committed h → s.extracted = some b₀ →
          ∃ e ∈ cache', e.2 = h ∧ e.1.1 = b₀) := by
      intro q₀ v cache' hv
      unfold c0Eval at hv
      cases hlook : s.cache.lookup q₀ with
      | some v₀ =>
        rw [hlook, PMF.mem_support_pure_iff] at hv
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj hv
        exact ⟨hnd, hnone, hsome⟩
      | none =>
        rw [hlook, PMF.mem_support_map_iff] at hv
        obtain ⟨v', _, heq⟩ := hv
        obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
        obtain ⟨rfl, hbd⟩ := Prod.mk.inj h2
        have hnotmem : v' ∉ c0Forbidden s := by
          simpa [c0IsBadDigest, decide_eq_false_iff_not] using hbd
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hmem' => hnotmem (List.mem_append_right _ hmem'), hnd⟩
        · intro h hrec hext hmem'
          rw [List.map_cons, List.mem_cons] at hmem'
          rcases hmem' with rfl | hmem'
          · exact hnotmem (List.mem_append_left _ (by simp [hrec, hext]))
          · exact hnone h hrec hext hmem'
        · intro h b₀ hrec hext
          obtain ⟨e, he, he2, he1⟩ := hsome h b₀ hrec hext
          exact ⟨e, List.mem_cons_of_mem _ he, he2, he1⟩
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl <;>
        (simp only [c0Step, ↓reduceIte, one_ne_zero, PMF.mem_support_pure_iff] at hstep_mem
         obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem
         obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
         exact ⟨hnd, hnone, hsome⟩)
    · simp only [c0Step, PMF.mem_support_pure_iff] at hstep_mem
      obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
      exact ⟨hnd, hnone, hsome⟩
    · cases q with
      | readCommit | readOpen =>
        simp only [c0Step, PMF.mem_support_pure_iff] at hstep_mem
        obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
        exact ⟨hnd, hnone, hsome⟩
      | deliverCommit c =>
        cases hr : s.recState with
        | waiting =>
          simp only [c0Step, hr, PMF.mem_support_pure_iff] at hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
          refine ⟨hnd, ?_, ?_⟩
          · intro h hrec hext hmem'
            obtain rfl := ROReceiverState.committed.inj hrec
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem'
            have hfind : s.cache.find? (fun p => p.2 == e.2) = none := by
              simpa [findPreimageBit] using hext
            have hne := List.find?_eq_none.mp hfind e he
            simp at hne
          · intro h b₀ hrec hext
            obtain rfl := ROReceiverState.committed.inj hrec
            simp only [findPreimageBit, Option.map_eq_some_iff] at hext
            obtain ⟨e, hfind, rfl⟩ := hext
            exact ⟨e, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind, rfl⟩
        | committed h | opened b =>
          simp only [c0Step, hr, PMF.mem_support_pure_iff] at hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
          exact ⟨hnd, hnone, hsome⟩
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting | opened b =>
          simp only [c0Step, hr, PMF.mem_support_pure_iff] at hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
          exact ⟨hnd, hnone, hsome⟩
        | committed h =>
          simp only [c0Step, hr, ↓reduceIte, PMF.mem_support_map_iff] at hstep_mem
          obtain ⟨⟨v, cache', bad⟩, hv, heq⟩ := hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
          obtain ⟨hnd', hnone', hsome'⟩ := hc0 hv
          refine ⟨hnd', ?_, ?_⟩
          · intro h' hrec hext
            by_cases hvh : v = h
            · simp [hvh] at hrec
            · simp only [hvh, decide_false, Bool.false_eq_true, ↓reduceIte,
                ROReceiverState.committed.injEq] at hrec
              subst hrec; exact hnone' h hr hext
          · intro h' b₀ hrec hext
            by_cases hvh : v = h
            · simp [hvh] at hrec
            · simp only [hvh, decide_false, Bool.false_eq_true, ↓reduceIte,
                ROReceiverState.committed.injEq] at hrec
              subst hrec; exact hsome' h b₀ hr hext
    · rcases fin2_cases i with rfl | rfl
      · simp only [c0Step, ↓reduceIte, PMF.mem_support_map_iff] at hstep_mem
        obtain ⟨⟨v, cache', bad⟩, hv, heq⟩ := hstep_mem
        obtain ⟨_, hs'⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
        exact hc0 hv
      · simp only [c0Step, one_ne_zero, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_mem
        obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
        exact ⟨hnd, hnone, hsome⟩
    · simp only [c0Step, PMF.mem_support_map_iff] at hstep_mem
      obtain ⟨⟨v, cache', bad⟩, hv, heq⟩ := hstep_mem
      obtain ⟨_, hs'⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
      exact hc0 hv
  have habsorb₁ : ∀ q st, OracleComp.FlagBad st → ∀ x ∈ (h₁ q st).support,
      OracleComp.FlagBad x.2 := by
    intro q ⟨s, flag⟩ hbad x hx
    have hfl : flag = true := hbad
    subst hfl
    simp only [h₁, OracleComp.withBadFlag, PMF.mem_support_map_iff] at hx
    obtain ⟨⟨_, _, _⟩, _, rfl⟩ := hx
    simp [OracleComp.FlagBad]
  have hagree : ∀ q st, C0Inv st → ¬OracleComp.FlagBad st → ∀ a st',
      ¬OracleComp.FlagBad st' → h₁ q st (a, st') = h₂ q st (a, st') := by
    intro q ⟨s, flag⟩ hinv hnf a ⟨s', flag'⟩ hnf'
    have hfl : flag = false := Bool.eq_false_iff.mpr hnf
    have hfl' : flag' = false := Bool.eq_false_iff.mpr hnf'
    subst hfl; subst hfl'
    have hrew : ∀ (b : Bool),
        OracleComp.withBadFlag (c0Step b outBits κ) q (s, false) (a, (s', false)) =
          c0Step b outBits κ q s (a, (s', false)) := fun b => by
      simp only [OracleComp.withBadFlag, Bool.false_or]
      have hid : (Prod.map id (Prod.map id (fun x : Bool => x)) :
          ROExecSpec q × C0Base × Bool → ROExecSpec q × C0Base × Bool) = id := by
        funext ⟨_, _, _⟩; rfl
      rw [hid, PMF.map_id]
    dsimp only [h₁, h₂]
    rw [hrew true, hrew false]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl <;> rfl
    · rfl
    · cases q with
      | readCommit | readOpen => rfl
      | deliverCommit c => cases s.recState <;> rfl
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting | opened _ => simp [c0Step, hr]
        | committed h =>
          obtain ⟨hnd, hnone, hsome⟩ := hinv
          dsimp only [c0Step]
          rw [hr]
          unfold c0Eval
          cases hlook : s.cache.lookup o with
          | some v =>
            simp only [PMF.pure_map]
            by_cases hvh : v = h
            · subst hvh
              have hmem : (o, v) ∈ s.cache := mem_of_lookup_eq_some hlook
              have hvalmem : v ∈ s.cache.map Prod.snd := List.mem_map.mpr ⟨(o, v), hmem, rfl⟩
              have hext : s.extracted = some o.1 := by
                cases he : s.extracted with
                | none => exact False.elim (hnone v hr he hvalmem)
                | some b₀ =>
                  obtain ⟨e, hemem, he2, he1⟩ := hsome v b₀ hr he
                  have heq := eq_of_nodup_map_snd hnd hmem hemem he2.symm
                  rw [← he1, ← heq]
              simp [hext]
            · simp [hvh]
          | none =>
            simp only [PMF.map_comp, PMF.map_apply]
            refine tsum_congr fun v => ?_
            by_cases hbd : c0IsBadDigest s v = true
            · have hne : ∀ (r₁ : ROReceiverState),
                  (a, (s', false)) ≠ (.inr (.inl .ack),
                    ({ s with cache := (o, v) :: s.cache, recState := r₁ },
                      c0IsBadDigest s v)) := by
                intro r₁ hEq
                have hflagEq := congrArg (fun p : ROExecSpec _ × (C0Base × Bool) => p.2.2) hEq
                simp [hbd] at hflagEq
              simp [hne]
            · have hnotmem : v ∉ c0Forbidden s := by
                simpa [c0IsBadDigest, decide_eq_true_eq] using hbd
              have hvh : v ≠ h := by
                intro rfl
                cases he : s.extracted with
                | none => exact hnotmem (List.mem_append_left _ (by simp [hr, he]))
                | some b₀ =>
                  obtain ⟨e, hemem, he2, _⟩ := hsome v b₀ hr he
                  exact hnotmem (List.mem_append_right _ (List.mem_map.mpr ⟨e, hemem, he2⟩))
              simp [hvh]
    · rcases fin2_cases i with rfl | rfl <;> rfl
    · rfl
  have hinv0 : C0Inv s₀ := ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hclose := closeTo_runWith_of_untilBad_inv h₁ h₂ C0Inv OracleComp.FlagBad
    hinv₁ habsorb₁ hagree (Z κ z) hinv0 (by simp [OracleComp.FlagBad, s₀])
  let size : C0Base × Bool → ℕ := fun st => (c0Forbidden st.1).length
  have hstep_bad : ∀ q st, ¬OracleComp.FlagBad st →
      (h₁ q st).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
        size st * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
    intro q ⟨s, flag⟩ hnf
    have hfl : flag = false := Bool.eq_false_iff.mpr hnf
    subst hfl
    have heval : ∀ (q₀ : ROCommitQuery) (f : ℕ × List (ROCommitQuery × ℕ) × Bool →
        ROExecSpec q × (C0Base × Bool)),
        (∀ t, (f t).2.2 = t.2.2) →
        ((c0Eval outBits κ q₀ s).map f).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
          size (s, false) * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
      intro q₀ f hf
      unfold c0Eval
      cases hlook : s.cache.lookup q₀ with
      | some v =>
        rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply]
        simp [OracleComp.FlagBad, hf]
      | none =>
        rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
        have hset : (f ∘ fun v => (v, (q₀, v) :: s.cache, c0IsBadDigest s v)) ⁻¹'
            {x | OracleComp.FlagBad x.2} = {v | v ∈ c0Forbidden s} := by
          ext v; simp [OracleComp.FlagBad, hf, c0IsBadDigest]
        rw [hset]
        exact toOuterMeasure_dyadicSample_mem_list_le outBits κ (c0Forbidden s)
    have hpure : ∀ (a : ROExecSpec q) (s' : C0Base),
        (PMF.pure (a, (s', false))).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
          size (s, false) * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := fun a s' => by
      rw [PMF.toOuterMeasure_pure_apply]; simp [OracleComp.FlagBad]
    dsimp only [h₁, OracleComp.withBadFlag]
    simp only [Bool.false_or]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl <;>
        (dsimp only [c0Step]; simp only [↓reduceIte, one_ne_zero, PMF.pure_map]; exact hpure _ _)
    · dsimp only [c0Step]; rw [PMF.pure_map]; exact hpure _ _
    · cases q with
      | readCommit | readOpen => dsimp only [c0Step]; rw [PMF.pure_map]; exact hpure _ _
      | deliverCommit c =>
        cases hr : s.recState <;> (dsimp only [c0Step]; rw [hr, PMF.pure_map]; exact hpure _ _)
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting | opened _ => dsimp only [c0Step]; rw [hr, PMF.pure_map]; exact hpure _ _
        | committed h =>
          dsimp only [c0Step]; rw [hr, PMF.map_comp]
          exact heval o _ (fun _ => rfl)
    · rcases fin2_cases i with rfl | rfl
      · dsimp only [c0Step]; simp only [↓reduceIte, PMF.map_comp]
        exact heval q _ (fun _ => rfl)
      · dsimp only [c0Step]; simp only [one_ne_zero, ↓reduceIte, PMF.pure_map]
        exact hpure _ _
    · dsimp only [c0Step]; rw [PMF.map_comp]
      exact heval q _ (fun _ => rfl)
  have hgrow : ∀ q st, ¬OracleComp.FlagBad st → ∀ x ∈ (h₁ q st).support,
      ¬OracleComp.FlagBad x.2 → size x.2 ≤ size st + 1 := by
    intro q ⟨s, flag⟩ hnf ⟨a, ⟨s', flag'⟩⟩ hmem hnf'
    have hfl : flag = false := Bool.eq_false_iff.mpr hnf
    have hfl' : flag' = false := Bool.eq_false_iff.mpr hnf'
    subst hfl; subst hfl'
    have hstep_mem : (a, (s', false)) ∈ (c0Step true outBits κ q s).support := by
      simpa [h₁, OracleComp.withBadFlag] using hmem
    have hlen_eval : ∀ {q₀ : ROCommitQuery} {v : ℕ} {cache' : List (ROCommitQuery × ℕ)} {b : Bool},
        (v, cache', b) ∈ (c0Eval outBits κ q₀ s).support → cache'.length ≤ s.cache.length + 1 := by
      intro q₀ v cache' b hv
      unfold c0Eval at hv
      cases hlook : s.cache.lookup q₀ with
      | some v₀ =>
        rw [hlook, PMF.mem_support_pure_iff] at hv
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj hv; omega
      | none =>
        rw [hlook, PMF.mem_support_map_iff] at hv
        obtain ⟨v', _, heq⟩ := hv
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj heq; simp
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases fin2_cases i with rfl | rfl <;>
        (simp only [c0Step, ↓reduceIte, one_ne_zero, PMF.mem_support_pure_iff] at hstep_mem
         obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem
         obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
         exact Nat.le_succ _)
    · simp only [c0Step, PMF.mem_support_pure_iff] at hstep_mem
      obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem
      obtain ⟨rfl, _⟩ := Prod.mk.inj hs'; exact Nat.le_succ _
    · cases q with
      | readCommit | readOpen =>
        simp only [c0Step, PMF.mem_support_pure_iff] at hstep_mem
        obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem
        obtain ⟨rfl, _⟩ := Prod.mk.inj hs'; exact Nat.le_succ _
      | deliverCommit c =>
        cases hr : s.recState with
        | waiting =>
          simp only [c0Step, hr, PMF.mem_support_pure_iff] at hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
          dsimp only [size, c0Forbidden]
          cases findPreimageBit s.cache c <;> simp [hr]
        | committed h | opened b =>
          simp only [c0Step, hr, PMF.mem_support_pure_iff] at hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem
          obtain ⟨rfl, _⟩ := Prod.mk.inj hs'; exact Nat.le_succ _
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting | opened b =>
          simp only [c0Step, hr, PMF.mem_support_pure_iff] at hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem
          obtain ⟨rfl, _⟩ := Prod.mk.inj hs'; exact Nat.le_succ _
        | committed h =>
          simp only [c0Step, hr, ↓reduceIte, PMF.mem_support_map_iff] at hstep_mem
          obtain ⟨⟨v, cache', bad⟩, hv, heq⟩ := hstep_mem
          obtain ⟨_, hs'⟩ := Prod.mk.inj heq
          obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
          have hl := hlen_eval hv
          dsimp only [size, c0Forbidden]
          by_cases hvh : v = h <;> cases s.extracted <;> simp [hr, hvh] <;> omega
    · rcases fin2_cases i with rfl | rfl
      · simp only [c0Step, ↓reduceIte, PMF.mem_support_map_iff] at hstep_mem
        obtain ⟨⟨v, cache', bad⟩, hv, heq⟩ := hstep_mem
        obtain ⟨_, hs'⟩ := Prod.mk.inj heq; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
        have hl := hlen_eval hv
        dsimp only [size, c0Forbidden]; simp; omega
      · simp only [c0Step, one_ne_zero, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_mem
        obtain ⟨_, hs'⟩ := Prod.mk.inj hstep_mem
        obtain ⟨rfl, _⟩ := Prod.mk.inj hs'; exact Nat.le_succ _
    · simp only [c0Step, PMF.mem_support_map_iff] at hstep_mem
      obtain ⟨⟨v, cache', bad⟩, hv, heq⟩ := hstep_mem
      obtain ⟨_, hs'⟩ := Prod.mk.inj heq; obtain ⟨rfl, _⟩ := Prod.mk.inj hs'
      have hl := hlen_eval hv
      dsimp only [size, c0Forbidden]; simp; omega
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le size (((2 : ℝ≥0∞) ^ outBits κ)⁻¹)
    hstep_bad hgrow (probIsQueryBounded_of_polyBounded (hZ κ z)) (s := s₀)
    (by simp [OracleComp.FlagBad, s₀])
  have hsz0 : size s₀ = 0 := rfl
  rw [hsz0, mul_zero, zero_add] at hbad
  have hclose' := hclose.mono hbad
  have hadv := advantage_le_of_closeTo_div_two_pow hclose'
  rw [c0_real_proj, c0_ideal_proj] at hadv
  exact hadv

end Cslib.Crypto.Protocols.UC

end
