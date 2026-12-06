/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.Union

/-!
# Random-Oracle UC Commitment: Corrupted-Committer Straight-Line Extraction

This module proves the corrupted-committer (`C = {0}`) straight-line extraction bound
`advantage_roCommit_corruptCommitter` for `roCommitProtocol` and `roCommitSim`. The protocol,
the simulator and the single-step evaluation laws of the two executions are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_roCommit_corruptCommitter`: concrete straight-line
  extraction bound `(pZ.eval κ).choose 2 / 2 ^ outBits κ` for `C = {0}`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal NNReal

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

private def C0Inv (s : C0Base) : Prop :=
  (s.cache.map Prod.snd).Nodup ∧
  (∀ h, s.recState = .committed h → s.extracted = none → h ∉ s.cache.map Prod.snd) ∧
  (∀ h b₀, s.recState = .committed h → s.extracted = some b₀ →
    ∃ e ∈ s.cache, e.2 = h ∧ e.1.1 = b₀)

/-- Every step of `c0Step` either answers purely, leaving the state unchanged or recording a
delivered commitment, or post-processes one evaluation of `c0Eval` by a map that keeps the
evaluation's cache and bad indicator and either keeps the receiver state or opens the commitment
to the sampled digest. -/
private theorem c0Step_cases (isReal : Bool) (outBits : ℕ → ℕ) (κ : ℕ)
    (q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
    (s : C0Base) :
    (∃ a s', c0Step isReal outBits κ q s = PMF.pure (a, (s', false)) ∧
      (s' = s ∨ s.recState = .waiting ∧
        ∃ c, s' = { s with recState := .committed c, extracted := findPreimageBit s.cache c })) ∨
    ∃ q₀ f, c0Step isReal outBits κ q s = (c0Eval outBits κ q₀ s).map f ∧ ∀ t,
      (f t).2.2 = t.2.2 ∧ ((f t).2.1 = { s with cache := t.2.1 } ∨
        (f t).2.1 = { s with cache := t.2.1, recState := .opened q₀.1 } ∧
          s.recState = .committed t.1 ∧ (isReal = true ∨ s.extracted = some q₀.1)) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
  · by_cases hi : i = 0 <;> simp only [c0Step, hi, ↓reduceIte] <;>
      exact .inl ⟨_, _, rfl, .inl rfl⟩
  · exact .inl ⟨_, _, rfl, .inl rfl⟩
  · obtain ⟨cache, rec, ext⟩ := s
    cases q with
    | readCommit | readOpen => exact .inl ⟨_, _, rfl, .inl rfl⟩
    | deliverCommit c =>
      cases rec
      · exact .inl ⟨_, _, rfl, .inr ⟨rfl, c, rfl⟩⟩
      all_goals exact .inl ⟨_, _, rfl, .inl rfl⟩
    | deliverOpen o =>
      cases rec with
      | committed h =>
        refine .inr ⟨o, _, rfl, fun ⟨v, cache', bad⟩ => ⟨rfl, ?_⟩⟩
        by_cases hv : v = h <;> cases isReal <;> by_cases he : ext = some o.1 <;> simp [hv, he]
      | _ => exact .inl ⟨_, _, rfl, .inl rfl⟩
  · by_cases hi : i = 0 <;> simp only [c0Step, hi, ↓reduceIte]
    · exact .inr ⟨q, _, rfl, fun _ => ⟨rfl, .inl rfl⟩⟩
    · exact .inl ⟨_, _, rfl, .inl rfl⟩
  · exact .inr ⟨q, _, rfl, fun _ => ⟨rfl, .inl rfl⟩⟩

/-- The support form of `c0Step_cases`. -/
private theorem c0Step_support {isReal : Bool} {outBits : ℕ → ℕ} {κ : ℕ}
    {q : (Fin 2 × CommitmentInput) ⊕ RoutedNetQ 2 CommitmentInput ROCommitFullNetQ}
    {s s' : C0Base} {a : ROExecSpec q} {b : Bool}
    (h : (a, (s', b)) ∈ (c0Step isReal outBits κ q s).support) :
    (s' = s ∧ b = false) ∨
    (s.recState = .waiting ∧
      ∃ c, s' = { s with recState := .committed c, extracted := findPreimageBit s.cache c }) ∨
    ∃ q₀ v cache', (v, cache', b) ∈ (c0Eval outBits κ q₀ s).support ∧
      (s' = { s with cache := cache' } ∨
        s' = { s with cache := cache', recState := .opened q₀.1 } ∧
          s.recState = .committed v ∧ (isReal = true ∨ s.extracted = some q₀.1)) := by
  rcases c0Step_cases isReal outBits κ q s with ⟨a', s'', he, hs⟩ | ⟨q₀, f, he, hf⟩
  · rw [he, PMF.mem_support_pure_iff] at h
    cases h
    exact hs.elim (fun hs => .inl ⟨hs, rfl⟩) fun hs => .inr (.inl hs)
  · rw [he, PMF.mem_support_map_iff] at h
    obtain ⟨⟨v, cache', b'⟩, ht, hft⟩ := h
    obtain ⟨hb, hst⟩ := hf (v, cache', b')
    rw [hft] at hb hst
    dsimp only at hb hst
    subst hb
    exact .inr (.inr ⟨q₀, v, cache', ht, hst⟩)

/-- A fresh `c0Eval` sample that does not raise the bad flag preserves `C0Inv`. -/
private theorem C0Inv.eval {outBits : ℕ → ℕ} {κ : ℕ} {q₀ : ROCommitQuery} {s : C0Base} {v : ℕ}
    {cache' : List (ROCommitQuery × ℕ)} (hinv : C0Inv s)
    (hv : (v, cache', false) ∈ (c0Eval outBits κ q₀ s).support) :
    C0Inv { s with cache := cache' } := by
  obtain ⟨hnd, hnone, hsome⟩ := hinv
  unfold c0Eval at hv
  cases hlook : s.cache.lookup q₀ with
  | some v₀ =>
    rw [hlook, PMF.mem_support_pure_iff] at hv
    cases hv
    exact ⟨hnd, hnone, hsome⟩
  | none =>
    rw [hlook, PMF.mem_support_map_iff] at hv
    obtain ⟨v', _, heq⟩ := hv
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, hbd⟩ := heq
    have hnotmem : v' ∉ c0Forbidden s := by
      simpa [c0IsBadDigest, decide_eq_false_iff_not] using hbd
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hnotmem (List.mem_append_right _ hm), hnd⟩, ?_, ?_⟩
    · intro h (hrec : s.recState = _) (hext : s.extracted = none) hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hnotmem (List.mem_append_left _ (by simp [hrec, hext]))
      · exact hnone h hrec hext hm
    · intro h b₀ hrec hext
      obtain ⟨e, he, he2, he1⟩ := hsome h b₀ hrec hext
      exact ⟨e, List.mem_cons_of_mem _ he, he2, he1⟩

/-- Under `C0Inv`, an unflagged oracle answer on `o` that hits the pending commitment `h` means
the bit of `o` was already extracted. -/
private theorem C0Inv.extracted_eq {outBits : ℕ → ℕ} {κ : ℕ} {o : ROCommitQuery} {s : C0Base}
    {h : ℕ} {cache' : List (ROCommitQuery × ℕ)} (hinv : C0Inv s) (hr : s.recState = .committed h)
    (hv : (h, cache', false) ∈ (c0Eval outBits κ o s).support) : s.extracted = some o.1 := by
  obtain ⟨hnd, hnone, hsome⟩ := hinv
  unfold c0Eval at hv
  cases hlook : s.cache.lookup o with
  | some v =>
    rw [hlook, PMF.mem_support_pure_iff] at hv
    obtain rfl : h = v := congrArg Prod.fst hv
    have hmem : (o, h) ∈ s.cache := List.mem_of_lookup_eq_some hlook
    cases he : s.extracted with
    | none => exact absurd (List.mem_map.mpr ⟨(o, h), hmem, rfl⟩) (hnone h hr he)
    | some b₀ =>
      obtain ⟨e, hemem, he2, he1⟩ := hsome h b₀ hr he
      rw [← he1, ← List.inj_on_of_nodup_map hnd hmem hemem he2.symm]
  | none =>
    rw [hlook, PMF.mem_support_map_iff] at hv
    obtain ⟨v', -, heq⟩ := hv
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -, hbd⟩ := heq
    have hnotmem : v' ∉ c0Forbidden s := by simpa [c0IsBadDigest] using hbd
    exfalso
    cases he : s.extracted with
    | none => exact hnotmem (List.mem_append_left _ (by simp [hr, he]))
    | some b₀ =>
      obtain ⟨e, hemem, he2, _⟩ := hsome v' b₀ hr he
      exact hnotmem (List.mem_append_right _ (List.mem_map.mpr ⟨e, hemem, he2⟩))

/-- Opening the commitment preserves `C0Inv`. -/
private theorem C0Inv.opened {s : C0Base} (hinv : C0Inv s) (b : Bool) :
    C0Inv { s with recState := .opened b } :=
  ⟨hinv.1, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- Delivering a commitment `c`, with the bit extracted from the cache, preserves `C0Inv`. -/
private theorem C0Inv.deliverCommit {s : C0Base} (hinv : C0Inv s) (c : ℕ) :
    C0Inv { s with recState := .committed c, extracted := findPreimageBit s.cache c } := by
  refine ⟨hinv.1, ?_, ?_⟩
  · rintro h hrec hext hm
    obtain rfl := ROReceiverState.committed.inj hrec
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have hfind : s.cache.find? (fun p => p.2 == e.2) = none := by
      simpa [findPreimageBit] using hext
    simpa using List.find?_eq_none.mp hfind e he
  · intro h b₀ hrec hext
    obtain rfl := ROReceiverState.committed.inj hrec
    simp only [findPreimageBit, Option.map_eq_some_iff] at hext
    obtain ⟨e, hfind, rfl⟩ := hext
    exact ⟨e, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind, rfl⟩

/-- Dropping the bad flag of the flagged game: its output marginal is that of the unflagged
steps, in the real game (`isReal = true`) and in the ideal game (`isReal = false`) alike. -/
private theorem c0_runWith_map_fst (isReal : Bool) (outBits : ℕ → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp ROExecSpec α) (s : C0Base) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step isReal outBits κ)) prog
      (s, false)).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q s => (c0Step isReal outBits κ q s).map (Prod.map id Prod.fst)) prog s).map
        Prod.fst := by
  have h := congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_withBadFlag_map_fst (c0Step isReal outBits κ)
      (fun q s => (c0Step isReal outBits κ q s).map (Prod.map id Prod.fst))
      (fun _ _ => rfl) prog s false)
  simp only [PMF.map_comp] at h
  exact h

private theorem c0_real_proj (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)) (z : List Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step true outBits κ)) (Z κ z)
      ({ cache := [], recState := .waiting, extracted := none }, false)).map Prod.fst =
      (exec (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) {0} Z κ z).eval := by
  rw [exec_dummyAdversary,
    SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_real_init saltBits outBits κ {0})]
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
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [corruptRouter_handle_inl_of_mem _ _ h0]
        erw [StateT.run_pure, Machine.closeEval_pure]
        simp only [c0Step, ↓reduceIte, PMF.pure_map]; rfl
      · cases x <;> cases hr : s.recState <;>
        refine Eq.trans ?_
          (closeEval_real_inl_pure saltBits outBits κ {0} h1 _ _ _ _ _ (by exact rfl)).symm <;>
        simp [c0Step, hr, PMF.pure_map]
    · erw [closeEval_real_inr_inl]
      simp [c0Step, PMF.pure_map]
    · cases q <;> cases hr : s.recState
      case deliverOpen.committed o h =>
        erw [closeEval_real_deliverOpen_query saltBits outBits κ {0} h1 .idle h o
          { secParam := κ, cache := s.cache } rfl (Or.inl h0)]
        simp only [c0Step, hr, ↓reduceIte, decide_eq_true_eq, PMF.map_comp]
        rw [← c0Eval_map_fst outBits κ o s, PMF.map_comp]
        rfl
      -- Every other network message is a pure step of the receiver.
      all_goals
        refine Eq.trans ?_
          (closeEval_real_plainNet_pure saltBits outBits κ {0} _ _ _ _ _ (by exact rfl)).symm
        simp [c0Step, hr, PMF.pure_map]
    · erw [closeEval_real_roParty]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [c0Step, h0, ↓reduceIte, PMF.map_comp]
        rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]
        rfl
      · simp [c0Step, h1, one_ne_zero, PMF.pure_map, Prod.map]
    · erw [closeEval_real_roBackdoor]
      simp only [c0Step, PMF.map_comp]
      rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]
      rfl
  have h2' := congrArg (PMF.map Prod.fst) hmap
  simp only [PMF.map_comp] at h2'
  exact (c0_runWith_map_fst true outBits κ (Z κ z) _).trans h2'

private theorem c0_ideal_proj (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput ROCommitFullNetQ)
      (RoutedNetR CommitmentOutput ROCommitFullNetR)) (z : List Bool) :
    (ProbOracleComp.runWith (OracleComp.withBadFlag (c0Step false outBits κ)) (Z κ z)
      ({ cache := [], recState := .waiting, extracted := none }, false)).map Prod.fst =
      (exec fcom.toProtocol (roCommitSim saltBits outBits) {0} Z κ z).eval := by
  rw [exec, SSP.eval_run_eq_runWith_of_pure_init _ _ (closeEval_ideal_init saltBits outBits κ {0})]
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
    obtain ⟨⟨a, s', b⟩, hm', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    cases heq
    rcases c0Step_support hm' with
      ⟨rfl, -⟩ | ⟨-, c, rfl⟩ | ⟨q₀, v, cache', -, rfl | ⟨rfl, -, h | h⟩⟩
    · exact hs
    · intro b hb; cases hb
    · exact hs
    · cases h
    · intro b hb; cases hb; exact h
  have hstep : ∀ q s, inv s →
      ((c0Step false outBits κ q s).map (Prod.map id Prod.fst)).map (fun (a, s') => (a, rep s')) =
      Machine.closeEval (((execMachine fcom.toProtocol (roCommitSim saltBits outBits) κ {0}).handle
        q).run (rep s)) := by
    intro q s hs
    dsimp only [rep]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · erw [execMachine_handle_inl_of_mem _ _ _ _ h0]
        erw [StateT.run_pure, Machine.closeEval_pure]
        simp only [c0Step, ↓reduceIte, PMF.pure_map]; rfl
      · erw [closeEval_execMachine_ideal_inl_of_notMem fcom (roCommitSim saltBits outBits) κ h1 x]
        obtain ⟨cache, rec, ext⟩ := s
        cases rec
        case' opened b => obtain rfl := hs b rfl
        all_goals cases x <;> (simp [c0Step, one_ne_zero, fcom, fcomVal, ValComState.stepInput,
          ValComState.receiverView, StateT.run, ProbComp.eval_pure, PMF.pure_map, Prod.map]; rfl)
    · erw [closeEval_ideal_inr_inl]
      simp only [c0Step, PMF.pure_map]; rfl
    · cases q <;> cases hr : s.recState
      case deliverCommit.waiting c =>
        erw [Machine.closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hr, ↓reduceIte,
          StateT.run, c0Step, Machine.liftRightProgram_bind, Machine.liftRightProgram_pure]
        erw [Machine.runFrom_bind, Machine.closeEval_bind,
          closeEval_ideal_queryNet_inl fcom κ {0} 0 _ .idle]
        simp only [h0, ↓reduceIte, fcom, fcomVal, ValComState.stepInput, StateT.run, eq_self,
          ProbComp.eval_pure, PMF.pure_map]
        erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
          closeEval_ideal_queryNet_inr fcom κ {0} .deliverCommit]
        simp only [fcom, fcomVal, ValComState.stepBackdoor, ValComState.applyDeliverCommit,
          ValComState.committed, StateT.run, ProbComp.eval_pure, PMF.pure_map]
        erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
      case deliverOpen.committed o h =>
        erw [Machine.closeEval_comp_handle]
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
            closeEval_ideal_queryNet_inl fcom κ {0} 0 .openCom]
          simp only [h0, ↓reduceIte, fcom, fcomVal, ValComState.stepInput, ValComState.applyOpen,
            StateT.run, eq_self, ProbComp.eval_pure, PMF.pure_map]
          erw [PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
            closeEval_ideal_queryNet_inr fcom κ {0} .deliverOpen]
          simp only [fcom, fcomVal, ValComState.stepBackdoor, ValComState.applyDeliverOpen,
            StateT.run, Bool.true_and, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
          erw [PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte,
            Machine.liftRightProgram_pure]
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
      -- The remaining network messages leave the simulator idle.
      all_goals
        erw [Machine.closeEval_comp_handle]
        simp only [liftAdversary, Machine.liftRight, roCommitSim, h0, h1, hr, ↓reduceIte,
          StateT.run, Machine.liftRightProgram_pure, c0Step, PMF.pure_map, Prod.map]
        erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
    · erw [closeEval_ideal_roParty]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [c0Step, h0, ↓reduceIte, PMF.map_comp]
        rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]; rfl
      · simp [c0Step, h1, one_ne_zero, PMF.pure_map, Prod.map]; rfl
    · erw [closeEval_ideal_roBackdoor]
      simp only [c0Step, PMF.map_comp]
      rw [← c0Eval_map_fst outBits κ q s, PMF.map_comp]; rfl
  have hinv0 : inv { cache := [], recState := .waiting, extracted := none } := fun _ h => by cases h
  exact (c0_runWith_map_fst false outBits κ (Z κ z) _).trans
    (ProbOracleComp.runWith_map_fst_of_invariant
      (fun q s => (c0Step false outBits κ q s).map (Prod.map id Prod.fst))
      (fun q st => Machine.closeEval (((execMachine fcom.toProtocol
        (roCommitSim saltBits outBits) κ {0}).handle q).run st)) rep inv hpres hstep (Z κ z)
      { cache := [], recState := .waiting, extracted := none } hinv0)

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
  have hinv₁ : ∀ q st, C0Inv st.1 → ¬OracleComp.FlagBad st → ∀ a st',
      (a, st') ∈ (h₁ q st).support → ¬OracleComp.FlagBad st' → C0Inv st'.1 := by
    rintro q ⟨s, flag⟩ hinv hnf a ⟨s', flag'⟩ hmem hnf'
    obtain rfl := Bool.eq_false_iff.mpr hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf'
    simp only [h₁, OracleComp.withBadFlag_false] at hmem
    rcases c0Step_support hmem with ⟨rfl, -⟩ | ⟨-, c, rfl⟩ | ⟨q₀, v, cache', hv, rfl | ⟨rfl, -⟩⟩
    · exact hinv
    · exact hinv.deliverCommit c
    · exact hinv.eval hv
    · exact (hinv.eval hv).opened q₀.1
  have habsorb₁ : ∀ q st, OracleComp.FlagBad st → ∀ x ∈ (h₁ q st).support,
      OracleComp.FlagBad x.2 := (OracleComp.isFlagMonotone_withBadFlag _).absorb
  have hagree : ∀ q st, C0Inv st.1 → ¬OracleComp.FlagBad st → ∀ a st',
      ¬OracleComp.FlagBad st' → h₁ q st (a, st') = h₂ q st (a, st') := by
    rintro q ⟨s, flag⟩ hinv hnf a ⟨s', flag'⟩ hnf'
    obtain rfl := Bool.eq_false_iff.mpr hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf'
    simp only [h₁, h₂, OracleComp.withBadFlag_false]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨q | ⟨⟨i, q⟩ | q⟩⟩⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · rfl
    · cases q with
      | readCommit | readOpen => rfl
      | deliverCommit c => cases s.recState <;> rfl
      | deliverOpen o =>
        cases hr : s.recState with
        | waiting | opened _ => simp [c0Step, hr]
        | committed h =>
          -- The two openings differ only on an unflagged answer `h`, where `C0Inv` has already
          -- extracted the opened bit.
          dsimp only [c0Step]
          rw [hr, PMF.map_apply, PMF.map_apply]
          refine tsum_congr fun ⟨v, cache', bad⟩ => ?_
          by_cases ht : (v, cache', bad) ∈ (c0Eval outBits κ o s).support
          · cases bad
            · by_cases hv : v = h
              · subst hv
                have he : s.extracted = some o.1 := hinv.extracted_eq hr ht
                simp [he]
              · simp [hv]
            · simp
          · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · rfl
  have hinv0 : C0Inv s₀.1 :=
    ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hclose := ProbOracleComp.closeTo_runWith_of_untilBad_inv h₁ h₂ (fun st => C0Inv st.1)
    OracleComp.FlagBad hinv₁ habsorb₁ hagree (Z κ z) hinv0 (by simp [OracleComp.FlagBad, s₀])
  let size : C0Base × Bool → ℕ := fun st => (c0Forbidden st.1).length
  have hstep_bad : ∀ q st, ¬OracleComp.FlagBad st →
      (h₁ q st).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
        size st * ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ := by
    rintro q ⟨s, flag⟩ hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf
    simp only [h₁, OracleComp.withBadFlag_false]
    rcases c0Step_cases true outBits κ q s with ⟨a, s', he, -⟩ | ⟨q₀, f, he, hf⟩
    · rw [he, PMF.toOuterMeasure_pure_apply]
      simp [OracleComp.FlagBad]
    rw [he]
    unfold c0Eval
    cases s.cache.lookup q₀ with
    | some v =>
      rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply]
      simp [OracleComp.FlagBad, (hf _).1]
    | none =>
      rw [PMF.map_comp, PMF.toOuterMeasure_map_apply]
      have hset : (f ∘ fun v => (v, (q₀, v) :: s.cache, c0IsBadDigest s v)) ⁻¹'
          {x | OracleComp.FlagBad x.2} = {v | v ∈ c0Forbidden s} := by
        ext v; simp [OracleComp.FlagBad, (hf _).1, c0IsBadDigest]
      rw [hset]
      exact toOuterMeasure_dyadicSample_mem_list_le outBits κ (c0Forbidden s)
  have hgrow : ∀ q st, ¬OracleComp.FlagBad st → ∀ x ∈ (h₁ q st).support,
      ¬OracleComp.FlagBad x.2 → size x.2 ≤ size st + 1 := by
    rintro q ⟨s, flag⟩ hnf ⟨a, ⟨s', flag'⟩⟩ hmem hnf'
    obtain rfl := Bool.eq_false_iff.mpr hnf
    obtain rfl := Bool.eq_false_iff.mpr hnf'
    simp only [h₁, OracleComp.withBadFlag_false] at hmem
    rcases c0Step_support hmem with ⟨rfl, -⟩ | ⟨hr, c, rfl⟩ | ⟨q₀, v, cache', hv, rfl | ⟨rfl, -⟩⟩
    · exact Nat.le_succ _
    · dsimp only [size, c0Forbidden]
      cases findPreimageBit s.cache c <;> simp [hr]
    all_goals
      have hl : cache'.length ≤ s.cache.length + 1 := by
        unfold c0Eval at hv
        cases hlook : s.cache.lookup q₀ <;> simp only [hlook, PMF.mem_support_pure_iff,
          PMF.mem_support_map_iff] at hv
        · obtain ⟨_, -, h⟩ := hv
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          simp
        · cases hv; omega
      dsimp only [size, c0Forbidden]
      cases s.recState <;> cases s.extracted <;> simp <;> omega
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le size (((2 : ℝ≥0∞) ^ outBits κ)⁻¹)
    hstep_bad hgrow ((hZ κ z).of_le fun | .inl _ => Nat.zero_le 1 | .inr _ => le_rfl)
    (s := s₀)
    (by simp [OracleComp.FlagBad, s₀])
  have hsz0 : size s₀ = 0 := rfl
  rw [hsz0, mul_zero, zero_add] at hbad
  have hclose' := hclose.mono hbad
  have hadv := advantage_le_of_closeTo_div_two_pow hclose'
  rw [c0_real_proj, c0_ideal_proj] at hadv
  exact hadv

end Cslib.Crypto.Protocols.UC

end
