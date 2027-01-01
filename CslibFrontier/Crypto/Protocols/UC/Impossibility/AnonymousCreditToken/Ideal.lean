/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Isolation
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Unlinkability
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousCreditToken.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Probability.PMF.Bind

/-!
# Ideal-World Spend Unlinkability of `spendProbeEnv` Against `fact`

Against the ideal anonymous credit token functionality `fact` at `C = empty`, the two spend-linking
environments `spendProbeEnv pre c1 c2 ctx d false` (client `c1` spends) and
`spendProbeEnv pre c1 c2 ctx d true` (client `c2` spends) have *identical* output distributions for
every simulator `S`, as long as the issuance prefix `pre` never submits a `spendReq` and only
submits `issueReq ctx a` with `d <= a` (`IssueOnlyQuery ctx dmax` for some `d <= dmax`).

The proof tracks a prefix invariant (no spend entries, all live notes are delivered, carry context
`ctx`, refund `0`, and credit at least `d`, and every successful finalized issuance has a live note
owned by its client), so whenever both `pollIssue` replies report successful issuances, both
candidate spends are admissible with matched `(ctx, d)`. The remaining run is then an instance of
the `0`-error single-spend unlinkability theorem `fact_spendLR_indistinguishableWithin`.

## Main results

* `Cslib.Crypto.Protocols.UC.ACT.eval_exec_fact_spendProbeEnv_swap`: exact ideal-world equality of
  the two spend-linking environments against every simulator.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.ACT.factRun_issueOnly_spendAdmissible`: trace invariant preserving
  `ACTState.Inv`, `corrupt = empty`, `spendReqs = []`, and finalized `pollIssue` admissibility.
-/

namespace Cslib.Crypto.Protocols.UC.ACT

open Cslib.Crypto Cslib.Probability

variable {n : ℕ} {mc cb : ℕ → ℕ}

/-! ### Issuance-prefix invariant -/

/-- Admissible issuance entry for the prefix invariant. -/
private def EntryOk (cb : ℕ → ℕ) (ctx : List Bool) (dmax : ℕ) (s : ACTState n)
    (e : ACTIssueEntry n) : Prop :=
  match e.phase with
  | .pending c a => c = ctx ∧ ctx.length ≤ cb s.secParam ∧ dmax ≤ a
  | .decided _ c a => c = ctx ∧ ctx.length ≤ cb s.secParam ∧ dmax ≤ a
  | .finalized (some u) => ∃ nt ∈ s.notes, nt.id = u ∧ nt.owner = actOwnerOf s.corrupt e.client
  | .finalized none => True

/-- Admissible live note for the prefix invariant. -/
private def NoteOk (cb : ℕ → ℕ) (ctx : List Bool) (dmax : ℕ) (s : ACTState n) (nt : ACTNote n) :
    Prop :=
  nt.ctx = ctx ∧ ctx.length ≤ cb s.secParam ∧ nt.refund = 0 ∧ dmax ≤ nt.credit ∧
    nt.delivered = true

/-- Prefix invariant: no spend entries, admissible notes, and admissible issuance entries. -/
private structure IssueOnly (cb : ℕ → ℕ) (ctx : List Bool) (dmax : ℕ) (s : ACTState n) :
    Prop where
  noSpends : s.spendReqs = []
  notes : ∀ nt ∈ s.notes, NoteOk cb ctx dmax s nt
  entries : ∀ e ∈ s.issueReqs, EntryOk cb ctx dmax s e

private theorem entryOk_mono {ctx : List Bool} {dmax : ℕ} {s s' : ACTState n}
    (hn : ∀ nt ∈ s.notes, nt ∈ s'.notes) (hp : s'.secParam = s.secParam)
    (hc : s'.corrupt = s.corrupt) {e : ACTIssueEntry n} (he : EntryOk cb ctx dmax s e) :
    EntryOk cb ctx dmax s' e := by
  rcases e with ⟨⟨c, a⟩ | ⟨b, c, a⟩ | ⟨_ | u⟩, cl⟩ <;>
    simp only [EntryOk, hp, hc] at he ⊢
  · exact he
  · exact he
  · obtain ⟨nt, hm, hid, ho⟩ := he
    exact ⟨nt, hn nt hm, hid, ho⟩

private theorem issueOnly_set {ctx : List Bool} {dmax : ℕ} {s : ACTState n}
    (h : IssueOnly cb ctx dmax s) {r : ℕ} {e : ACTIssueEntry n}
    (he : EntryOk cb ctx dmax s e) :
    IssueOnly cb ctx dmax { s with issueReqs := s.issueReqs.set r e } :=
  ⟨h.noSpends, h.notes, fun e' hm => (List.mem_or_eq_of_mem_set hm).elim (h.entries e')
    fun hEq => hEq ▸ he⟩

private theorem issueOnly_onInput {ctx : List Bool} {dmax : ℕ} {s : ACTState n}
    (h : IssueOnly cb ctx dmax s) (i : Fin (n + 1)) (x : ACTInput)
    (hq : IssueOnlyQuery (AdvQ := Empty) ctx dmax (.inl (i, x))) :
    IssueOnly cb ctx dmax (factOnInput mc cb i x s).2 := by
  by_cases hi : i = 0
  · rcases x with _ | _ | _ | _ | _ | ⟨r, acc⟩ | _ | ⟨sid, r?⟩ <;>
      simp only [factOnInput, hi, ↓reduceIte]
    all_goals try exact h
    · split
      · rename_i c a cl hr
        exact issueOnly_set h (r := r) (e := ⟨.decided acc c a, cl⟩)
          (by simpa [EntryOk] using h.entries _ (List.mem_of_getElem? hr))
      · exact h
    · simp only [h.noSpends, List.getElem?_nil]
      split_ifs <;> exact h
  · rcases x with ⟨c, a⟩ | r | _ | sid | _ | _ | _ | _ <;>
      simp only [factOnInput, hi, ↓reduceIte]
    all_goals try exact h
    · obtain ⟨rfl, ha⟩ := hq
      split_ifs with hok
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        refine ⟨h.noSpends, h.notes, fun e hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact h.entries e hm
        · rw [List.mem_singleton.mp hm]
          exact ⟨rfl, hok.1, ha⟩
      · exact h
    · split
      · split_ifs <;> exact h
      · exact h
    · exact hq.elim
    · split
      · split_ifs <;> exact h
      · exact h

private theorem issueOnly_onBackdoor {ctx : List Bool} {dmax : ℕ} {s : ACTState n}
    (h : IssueOnly cb ctx dmax s) (q : ACTBackQ) :
    IssueOnly cb ctx dmax (factOnBackdoor mc q s).2 := by
  rcases factOnBackdoor_snd_cases mc q s with
    hs | ⟨r, c, a, cl, _, he, _, _, hs⟩ | ⟨r, acc, c, a, cl, _, he, hs⟩ |
    ⟨sid, _, _, _, _, _, _, _, he, _, _⟩ | ⟨sid, _, _, _, _, _, he, _⟩
  · rw [hs]
    exact h
  · obtain ⟨rfl, hlen, ha⟩ : c = ctx ∧ ctx.length ≤ cb s.secParam ∧ dmax ≤ a := by
      simpa [EntryOk] using h.entries _ (List.mem_of_getElem? he)
    rw [hs]
    refine ⟨h.noSpends, fun nt hm => ?_, fun e hm => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨rfl, hlen, rfl, ha, rfl⟩
      · exact h.notes nt hm
    · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact entryOk_mono (s := s) (by intro _ hm'; exact List.mem_cons_of_mem _ hm') (by rfl)
          (by rfl) (h.entries e hm)
      · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
  · rw [hs]
    exact issueOnly_set h (e := ⟨.finalized none, cl⟩) trivial
  · simp [h.noSpends] at he
  · simp [h.noSpends] at he

/-- Joint ideal-state invariant along guarded prefixes at `C = empty`. -/
private def PrefixInv (mc cb : ℕ → ℕ) (κ : ℕ) (ctx : List Bool) (dmax : ℕ) (s : ACTState n) :
    Prop :=
  s.Inv mc ∧ s.secParam = κ ∧ s.corrupt = ∅ ∧ IssueOnly cb ctx dmax s

private theorem prefixInv_of_mem_support {AdvQ AdvR α : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) {ctx : List Bool} {dmax : ℕ}
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    (hprog : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) prog)
    {st₀ st₁ : (execMachine (fact n mc cb).toProtocol S κ ∅).State} {a : α}
    (h₀ : PrefixInv mc cb κ ctx dmax st₀.2)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fact n mc cb).toProtocol S κ ∅).runFrom prog st₀)).support) :
    PrefixInv mc cb κ ctx dmax st₁.2 := by
  refine execMachine_ideal_invariant_of_mem_support_runFrom (fact n mc cb) S κ ∅
    (IssueOnlyQuery ctx dmax) (PrefixInv mc cb κ ctx dmax) (fun i x s hq _ hs r hr => ?_)
    (fun _ _ _ hi => absurd hi (Finset.notMem_empty _)) (fun q s hs r hr => ?_) prog hprog h₀ hx
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    obtain ⟨hI, hk, hc, hO⟩ := hs
    refine ⟨hI.onInput i x, ?_, ?_, issueOnly_onInput hO i x (by rcases x <;> exact hq)⟩ <;>
    rcases factOnInput_snd_cases mc cb i x s with
      h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> simp [h, hk, hc]
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    obtain ⟨hI, hk, hc, hO⟩ := hs
    refine ⟨hI.onBackdoor q, ?_, ?_, issueOnly_onBackdoor hO q⟩ <;>
    rcases factOnBackdoor_snd_cases mc q s with
      h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;> simp [h, hk, hc]

/-- A successful finalized issuance of client `c` yields an admissible matched spend. -/
private theorem spendAdmissible_of_finalized {κ : ℕ} {ctx : List Bool} {dmax d : ℕ}
    {s : ACTState n} (hs : PrefixInv mc cb κ ctx dmax s) (hd : d ≤ dmax) {c : Fin (n + 1)}
    (hc : c ≠ 0) {r u : ℕ} (hr : s.issueReqs[r]? = some ⟨.finalized (some u), c⟩) :
    ACTSpendAdmissible mc cb s c u ctx d := by
  obtain ⟨hI, -, -, hO⟩ := hs
  obtain ⟨nt, hm, hid, hown⟩ := hO.entries _ (List.mem_of_getElem? hr)
  obtain ⟨hctx, hlen, hrf, hcr, hdel⟩ := hO.notes nt hm
  obtain ⟨hb₁, hb₂⟩ := hI.bounded nt hm
  refine ⟨hc, hlen, nt, (s.noteOf_eq_some_iff hI.nodupIds).mpr ⟨hm, hdel, hid, hown, hctx⟩, ?_⟩
  simp only [ACTNote.canSpend, ACTNote.balance, hrf, Nat.add_zero, decide_eq_true_eq]
  omega

/-! ### Ideal one-step laws and the `pollIssue` reply -/

/-- Replace the `fact` component of an ideal execution state. -/
private def withFact {AdvQ AdvR : Type}
    {S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR} {κ : ℕ}
    (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State) (sF : ACTState n) :
    (execMachine (fact n mc cb).toProtocol S κ ∅).State :=
  (st.1, sF)

/-- The `fact` component of an ideal execution state. -/
private def factOf {AdvQ AdvR : Type}
    {S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR} {κ : ℕ}
    (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State) : ACTState n :=
  st.2

/-- The simulator component of an ideal execution state. -/
private def advOf {AdvQ AdvR : Type}
    {S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR} {κ : ℕ}
    (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State) : (S κ ∅).State :=
  st.1

private theorem withFact_self {AdvQ AdvR : Type}
    {S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR} {κ : ℕ}
    (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State) : withFact st (factOf st) = st :=
  rfl

private theorem closeEval_runFrom_fact_party {AdvQ AdvR α : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR) (κ : ℕ)
    (i : Fin (n + 1)) (x : ACTInput)
    (k : Option (ACTOutput n) →
      ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State) :
    Machine.closeEval ((execMachine (fact n mc cb).toProtocol S κ ∅).runFrom
        (queryParty i x >>= k) st) =
      Machine.closeEval ((execMachine (fact n mc cb).toProtocol S κ ∅).runFrom
        (k (factOnInput mc cb i x (factOf st)).1)
        (withFact st (factOnInput mc cb i x (factOf st)).2)) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    execMachine_ideal_handle_inl_of_pure (fact n mc cb) S κ ∅ (Finset.notMem_empty i) x st rfl]
  exact PMF.pure_bind _ _

/-- Polling an issuance request leaves `fact`'s state unchanged. -/
public theorem factOnInput_pollIssue_snd (i : Fin (n + 1)) (r : ℕ) (s : ACTState n) :
    (factOnInput mc cb i (.pollIssue r) s).2 = s := by
  by_cases hi : i = 0
  · simp [factOnInput, hi]
  · simp only [factOnInput, hi, ↓reduceIte]
    split
    · split_ifs <;> rfl
    · rfl

private theorem factOnInput_pollIssue_fst {i : Fin (n + 1)} {r u : ℕ} {s : ACTState n}
    (h : (factOnInput mc cb i (.pollIssue r) s).1 = some (.issueResult (some u))) :
    i ≠ 0 ∧ s.issueReqs[r]? = some ⟨.finalized (some u), i⟩ := by
  by_cases hi : i = 0
  · simp [factOnInput, hi] at h
  · refine ⟨hi, ?_⟩
    simp only [factOnInput, hi, ↓reduceIte] at h
    split at h
    · rename_i nid? cl hr
      split_ifs at h with hcl
      · simp only [Option.some.injEq, ACTOutput.issueResult.injEq] at h
        simp only [beq_iff_eq] at hcl
        rw [hr, h, hcl]
    · exact absurd h (by simp)

private theorem issuedPair_eq_some {o₁ o₂ : Option (ACTOutput n)} {u₁ u₂ : ℕ}
    (h : issuedPair o₁ o₂ = some (u₁, u₂)) :
    o₁ = some (.issueResult (some u₁)) ∧ o₂ = some (.issueResult (some u₂)) := by
  unfold issuedPair at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

/-! ### Re-initializing a simulator at a reached state -/

/-- `S` with its initial state at `(kappa0, empty)` replaced by `sA`. -/
private abbrev withInit {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR) (κ₀ : ℕ)
    (sA : (S κ₀ ∅).State) :
    ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR :=
  fun κ C =>
    { State := (S κ C).State
      init := if h : κ = κ₀ ∧ C = ∅ then cast (by rw [h.1, h.2]) (pure sA : ProbComp _)
        else (S κ C).init
      handle := (S κ C).handle }

private theorem runFrom_withInit {AdvQ AdvR α : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR) (κ : ℕ)
    (sA : (S κ ∅).State)
    (prog : ProbOracleComp (execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR) α)
    (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State) :
    (execMachine (fact n mc cb).toProtocol (withInit S κ sA) κ ∅).runFrom prog st =
      (execMachine (fact n mc cb).toProtocol S κ ∅).runFrom prog st := by
  have h := Machine.runFrom_map_state
    (execMachine (fact n mc cb).toProtocol (withInit S κ sA) κ ∅)
    (execMachine (fact n mc cb).toProtocol S κ ∅) (fun s => s)
    (fun q s => (id_map ((((execMachine (fact n mc cb).toProtocol S κ ∅).handle q).run s))).symm)
    prog st
  exact h.trans (id_map _)

/-- `factSpendLRGame` of the re-initialized simulator is the run from the reached state. -/
private theorem factSpendLRGame_withInit {AdvQ AdvR : Type}
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR) (κ : ℕ)
    (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State) (p : ACTUnlinkPair n)
    (right : Bool) (z : List Bool)
    (guess : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) :
    factSpendLRGame mc cb (withInit S κ (advOf st)) ∅ (factOf st) p right z guess κ =
      (Machine.closeEval ((execMachine (fact n mc cb).toProtocol S κ ∅).runFrom
        (guess κ z (factOf st).spendReqs.length)
        (withFact st (if right then
            (factOnInput mc cb p.client₂ (.spendReq p.noteId₂ p.ctx₂ p.debit₂) (factOf st)).2
          else (factOnInput mc cb p.client₁ (.spendReq p.noteId₁ p.ctx₁ p.debit₁)
            (factOf st)).2)))).map Prod.fst := by
  simp only [factSpendLRGame, withInit, and_self, ↓reduceDIte, cast_eq, ProbComp.eval_pure,
    PMF.pure_bind]
  exact congrArg (fun t => (Machine.closeEval t).map Prod.fst) (runFrom_withInit S κ _ _ _)

/-! ### Ideal-world spend unlinkability -/

/-- The post-poll stage of `spendProbeEnv` has the same law for both spenders. -/
private theorem stage_swap
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
    (κ : ℕ) {ctx : List Bool} {dmax d : ℕ} (hd : d ≤ dmax) (c₁ c₂ : Fin (n + 1))
    {r₁ r₂ u₁ u₂ : ℕ} (st : (execMachine (fact n mc cb).toProtocol S κ ∅).State)
    (hs : PrefixInv mc cb κ ctx dmax (factOf st)) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hr₁ : (factOf st).issueReqs[r₁]? = some ⟨.finalized (some u₁), c₁⟩)
    (hr₂ : (factOf st).issueReqs[r₂]? = some ⟨.finalized (some u₂), c₂⟩) :
    (Machine.closeEval ((execMachine (fact n mc cb).toProtocol S κ ∅).runFrom
        (spendProbeStage c₁ c₂ ctx d false u₁ u₂) st)).map Prod.fst =
      (Machine.closeEval ((execMachine (fact n mc cb).toProtocol S κ ∅).runFrom
        (spendProbeStage c₁ c₂ ctx d true u₁ u₂) st)).map Prod.fst := by
  dsimp only [spendProbeStage]
  rw [Machine.closeEval_runFrom_bind, Machine.closeEval_runFrom_bind, PMF.map_bind, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨h₀, st₂⟩ hx => ?_
  have hs₂ := prefixInv_of_mem_support S κ (queryAdv (.inr .headers))
    (ProbOracleComp.QueriesSatisfy.query trivial) hs hx
  obtain ⟨tr, htr, -⟩ := exists_factRun_of_mem_support_execMachine mc cb S κ ∅
    (fun _ => True) _ (ProbOracleComp.QueriesSatisfy.query trivial) hx
  have hr₁' := htr ▸ factRun_finalized_issue_eq mc cb tr hr₁
  have hr₂' := htr ▸ factRun_finalized_issue_eq mc cb tr hr₂
  simp only [closeEval_runFrom_fact_party, Bool.false_eq_true, ↓reduceIte]
  let guess : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n)))
      Bool := fun _ _ _ => do
    let h₁ ← queryAdv (.inr .headers)
    pure (decide (senderCount c₁ h₀ < senderCount c₁ h₁))
  have hLR := fact_spendLR_indistinguishableWithin mc cb (withInit S κ (advOf st₂)) ∅ (factOf st₂)
    ⟨c₁, u₁, ctx, d, c₂, u₂, ctx, d⟩ [] (fun _ (_ : Unit) g => g = guess) hs₂.1 hs₂.2.2.1
    (Finset.notMem_empty _) (Finset.notMem_empty _) rfl rfl
    (spendAdmissible_of_finalized hs₂ hd hc₁ hr₁') (spendAdmissible_of_finalized hs₂ hd hc₂ hr₂')
    (fun e he => by simp only [factOf, hs₂.2.2.2.noSpends, List.not_mem_nil] at he)
    (fun _ _ g hg => hg ▸ OracleComp.QueriesSatisfy.bind
      (ProbOracleComp.QueriesSatisfy.query trivial) fun _ => OracleComp.QueriesSatisfy.pure _)
  have h0 := le_antisymm (hLR κ () guess rfl) zero_le
  rw [Game.advantage_eq_zero_iff, factSpendLRGame_withInit, factSpendLRGame_withInit] at h0
  simpa only [Bool.false_eq_true, ↓reduceIte] using h0

/-- Any `factRun` trace whose party inputs satisfy `IssueOnlyQuery ctx dmax` followed by another
`IssueOnlyQuery ctx dmax`-admissible trace preserves `ACTState.Inv`, `corrupt = empty`, and
`spendReqs = []`, and turns successful `pollIssue` replies into admissible matched spends. -/
public theorem factRun_issueOnly_spendAdmissible {ctx : List Bool} {dmax d : ℕ} (hd : d ≤ dmax)
    (κ : ℕ) (tr₁ tr₂ : List (ACTActivation n))
    (htr₁ : ∀ i x, .inl (i, x) ∈ tr₁ → IssueOnlyQuery (AdvQ := Empty) ctx dmax (.inl (i, x)))
    (htr₂ : ∀ i x, .inl (i, x) ∈ tr₂ → IssueOnlyQuery (AdvQ := Empty) ctx dmax (.inl (i, x)))
    {c₁ c₂ : Fin (n + 1)} {r₁ r₂ u₁ u₂ : ℕ}
    (ho₁ : (factOnInput mc cb c₁ (.pollIssue r₁)
      (factRun mc cb tr₁ ({ secParam := κ, corrupt := ∅ } : ACTState n))).1 =
        some (.issueResult (some u₁)))
    (ho₂ : (factOnInput mc cb c₂ (.pollIssue r₂)
      (factRun mc cb tr₁ ({ secParam := κ, corrupt := ∅ } : ACTState n))).1 =
        some (.issueResult (some u₂))) :
    let s₂ := factRun mc cb tr₂
      (factRun mc cb tr₁ ({ secParam := κ, corrupt := ∅ } : ACTState n))
    s₂.Inv mc ∧ s₂.corrupt = ∅ ∧ s₂.spendReqs = [] ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      ACTSpendAdmissible mc cb s₂ c₁ u₁ ctx d ∧ ACTSpendAdmissible mc cb s₂ c₂ u₂ ctx d := by
  have hrun (tr : List (ACTActivation n))
      (htr : ∀ i x, .inl (i, x) ∈ tr → IssueOnlyQuery (AdvQ := Empty) ctx dmax (.inl (i, x)))
      {s : ACTState n} (hs : PrefixInv mc cb κ ctx dmax s) :
      PrefixInv mc cb κ ctx dmax (factRun mc cb tr s) := by
    induction tr generalizing s with
    | nil => exact hs
    | cons ev rest ih =>
      refine ih (fun i x hm => htr i x (.tail _ hm)) ?_
      rcases ev with ⟨i, x⟩ | q
      · exact ⟨hs.1.onInput i x,
          (factRun_params_and_mono mc cb [.inl (i, x)] s).1.trans hs.2.1,
          (factRun_params_and_mono mc cb [.inl (i, x)] s).2.1.trans hs.2.2.1,
          issueOnly_onInput hs.2.2.2 i x (htr i x (.head _))⟩
      · exact ⟨hs.1.onBackdoor q,
          (factRun_params_and_mono mc cb [.inr q] s).1.trans hs.2.1,
          (factRun_params_and_mono mc cb [.inr q] s).2.1.trans hs.2.2.1,
          issueOnly_onBackdoor hs.2.2.2 q⟩
  have hs₀ : PrefixInv mc cb κ ctx dmax ({ secParam := κ, corrupt := ∅ } : ACTState n) :=
    ⟨ACTState.inv_init mc κ ∅, rfl, rfl, ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
  have hs₁ := hrun tr₁ htr₁ hs₀
  have hs₂ := hrun tr₂ htr₂ hs₁
  obtain ⟨hc₁, hr₁⟩ := factOnInput_pollIssue_fst ho₁
  obtain ⟨hc₂, hr₂⟩ := factOnInput_pollIssue_fst ho₂
  exact ⟨hs₂.1, hs₂.2.2.1, hs₂.2.2.2.noSpends, hc₁, hc₂,
    spendAdmissible_of_finalized hs₂ hd hc₁ (factRun_finalized_issue_eq mc cb tr₂ hr₁),
    spendAdmissible_of_finalized hs₂ hd hc₂ (factRun_finalized_issue_eq mc cb tr₂ hr₂)⟩

/-- **Ideal-world spend unlinkability of `spendProbeEnv` (`fact`, `C = empty`):** for every
simulator `S`, every issuance prefix `pre` satisfying `IssueOnlyQuery ctx dmax`, and every debit
`d <= dmax`, the environments in which client `c1` resp. client `c2` spends have identical output
distributions. -/
public theorem eval_exec_fact_spendProbeEnv_swap
    (pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec n) (ℕ × ℕ)) {ctx : List Bool}
    {dmax d : ℕ} {κ : ℕ} {z : List Bool}
    (hpre : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery ctx dmax) (pre κ z))
    (hd : d ≤ dmax) (c₁ c₂ : Fin (n + 1))
    (S : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)
      (RoutedNetQ (n + 1) ACTInput (PlainACTNetQ n)) (RoutedNetR (ACTOutput n) (PlainACTNetR n))) :
    (exec (fact n mc cb).toProtocol S ∅ (spendProbeEnv pre c₁ c₂ ctx d false) κ z).eval =
      (exec (fact n mc cb).toProtocol S ∅ (spendProbeEnv pre c₁ c₂ ctx d true) κ z).eval := by
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => ?_
  have h₀ : PrefixInv mc cb κ ctx dmax (factOf st₀) := by
    have hmem := (mem_support_execMachine_init hst₀).2
    simp only [IdealFunctionality.toProtocol, fact, ProbComp.eval_pure, PMF.support_pure] at hmem
    unfold factOf
    rw [hmem]
    exact ⟨ACTState.inv_init mc κ ∅, rfl, rfl,
      ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
  dsimp only [spendProbeEnv]
  rw [Machine.closeEval_runFrom_bind, Machine.closeEval_runFrom_bind, PMF.map_bind, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨r₁, r₂⟩, st₁⟩ hx => ?_
  have hs₁ := prefixInv_of_mem_support S κ (pre κ z) hpre h₀ hx
  simp only [pollNotes, bind_assoc, pure_bind, closeEval_runFrom_fact_party,
    factOnInput_pollIssue_snd, withFact_self]
  rcases hp : issuedPair (factOnInput mc cb c₁ (.pollIssue r₁) (factOf st₁)).1
    (factOnInput mc cb c₂ (.pollIssue r₂) (factOf st₁)).1 with _ | ⟨u₁, u₂⟩
  · rfl
  · obtain ⟨ho₁, ho₂⟩ := issuedPair_eq_some hp
    obtain ⟨hc₁, hr₁⟩ := factOnInput_pollIssue_fst ho₁
    obtain ⟨hc₂, hr₂⟩ := factOnInput_pollIssue_fst ho₂
    exact stage_swap S κ hd c₁ c₂ st₁ hs₁ hc₁ hc₂ hr₁ hr₂

/-! ### Closed non-vacuous witness -/

-- Non-degenerate ideal-world witness: an `IssueOnlyQuery`-admissible two-client issuance prefix
-- mints notes for both clients, and a simulator that delivers both issuances and emits a
-- `c1`-header when `fact` has an open spend makes `spendProbeEnv` output `true` for both `b`.
private example :
    let pre : ℕ → List Bool → ProbOracleComp (PlainACTEnvSpec 2) (ℕ × ℕ) := fun _ _ => do
      let _ ← queryParty 1 (.issueReq [] 2)
      let _ ← queryParty 2 (.issueReq [] 2)
      let _ ← queryParty 0 (.issueDecide 0 true)
      let _ ← queryParty 0 (.issueDecide 1 true)
      let _ ← queryAdv (.inr .headers)
      pure (0, 1)
    let S : ExecAdversary 3 ACTInput (ACTOutput 2) ACTBackQ (ACTBackR 2)
        (RoutedNetQ 3 ACTInput (PlainACTNetQ 2)) (RoutedNetR (ACTOutput 2) (PlainACTNetR 2)) :=
      fun _ _ =>
        { State := Unit
          init := pure ()
          handle := fun q _ =>
            match q with
            | .inr .headers => do
              let _ ← queryNet (.inr (.deliverIssue 0))
              let _ ← queryNet (.inr (.deliverIssue 1))
              let snap ← queryNet (.inr .poll)
              let hs := match snap with
                | .inr (.snapshot _ spends) => if spends.isEmpty then [] else [(1, 0)]
                | _ => []
              pure (.inr (.headers hs), ())
            | _ => pure (.inl none, ()) }
    ∀ b : Bool,
      (exec (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S ∅
        (spendProbeEnv pre 1 2 [] 1 b) 0 []).eval = PMF.pure true := by
  intro pre S
  have hpre : ProbOracleComp.QueriesSatisfy (IssueOnlyQuery [] 1) (pre 0 []) :=
    OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query ⟨rfl, by decide⟩)
      fun _ => OracleComp.QueriesSatisfy.bind
        (ProbOracleComp.QueriesSatisfy.query ⟨rfl, by decide⟩) fun _ =>
          OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
            OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
              OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
                OracleComp.QueriesSatisfy.pure _
  let toR (s : ACTState 2) :
      (corruptRouter ∅ ((fact 2 (fun _ => 4) (fun _ => 2)).toProtocol 0 ∅)).State := s
  have hback (q : ACTBackQ)
      (k : RoutedNetR (ACTOutput 2) (ACTBackR 2) →
        ProbOracleComp (netSpec (RoutedNetQ 3 ACTInput ACTBackQ)
          (RoutedNetR (ACTOutput 2) (ACTBackR 2)))
          (RoutedNetR (ACTOutput 2) (PlainACTNetR 2) × Unit))
      (s : ACTState 2) :
      Machine.closeEval
          ((corruptRouter ∅ ((fact 2 (fun _ => 4) (fun _ => 2)).toProtocol 0 ∅)).runFrom
            (liftNet (queryNet (.inr q) >>= k)) (toR s)) =
        Machine.closeEval
          ((corruptRouter ∅ ((fact 2 (fun _ => 4) (fun _ => 2)).toProtocol 0 ∅)).runFrom
            (liftNet (k (.inr (factOnBackdoor (fun _ => 4) q s).1)))
            (toR (factOnBackdoor (fun _ => 4) q s).2)) := by
    have hbk : (((fact 2 (fun _ => 4) (fun _ => 2)).onBackdoor q).run s).eval.map
        (fun (r, s') => (.inr r, toR s')) =
        PMF.pure ((.inr (factOnBackdoor (fun _ => 4) q s).1 :
          RoutedNetR (ACTOutput 2) (ACTBackR 2)), toR (factOnBackdoor (fun _ => 4) q s).2) :=
      (congrArg (PMF.map _) (ProbComp.eval_pure _)).trans (PMF.pure_map _ _)
    rw [liftNet, Machine.closeEval_runFrom_liftRightProgram_bind,
      show Machine.closeEval ((corruptRouter ∅ ((fact 2 (fun _ => 4) (fun _ => 2)).toProtocol 0
          ∅)).runFrom (Machine.liftRightProgram _ (queryNet (.inr q))) (toR s)) =
        PMF.pure ((.inr (factOnBackdoor (fun _ => 4) q s).1 :
          RoutedNetR (ACTOutput 2) (ACTBackR 2)), toR (factOnBackdoor (fun _ => 4) q s).2) from
        (closeEval_ideal_queryNet_inr (fact 2 (fun _ => 4) (fun _ => 2)) 0 ∅ q s).trans hbk,
      PMF.pure_bind]
  have hcor (sA : (S 0 ∅).State) (s : ACTState 2) :
      let s₁ := (factOnBackdoor (fun _ => 4) (.deliverIssue 0) s).2
      let s₂ := (factOnBackdoor (fun _ => 4) (.deliverIssue 1) s₁).2
      let hs := match (factOnBackdoor (fun _ => 4) .poll s₂).1 with
        | .snapshot _ spends => if spends.isEmpty then [] else [(1, 0)]
        | _ => []
      Machine.closeEval
          ((corruptRouter ∅ ((fact 2 (fun _ => 4) (fun _ => 2)).toProtocol 0 ∅)).runFrom
            (liftNet (((S 0 ∅).handle (.inr .headers)).run sA)) (toR s)) =
        PMF.pure ((.inr (.headers hs), ()), toR s₂) := by
    have hS : ((S 0 ∅).handle (.inr .headers)).run sA = (do
        let _ ← queryNet (NetQ := RoutedNetQ 3 ACTInput ACTBackQ)
          (NetR := RoutedNetR (ACTOutput 2) (ACTBackR 2)) (.inr (.deliverIssue 0))
        let _ ← queryNet (.inr (.deliverIssue 1))
        let snap ← queryNet (.inr .poll)
        let hs := match snap with
          | .inr (.snapshot _ spends) => if spends.isEmpty then [] else [(1, 0)]
          | _ => []
        pure (.inr (.headers hs), ())) := rfl
    rw [hS]
    rw [hback, hback, hback]
    simp only [liftNet, Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  let toExec (s : ACTState 2) :
      (execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).State :=
    ((), toR s)
  have hparty (i : Fin 3) (x : ACTInput) (s : ACTState 2)
      (k : Option (ACTOutput 2) → ProbOracleComp (PlainACTEnvSpec 2) Bool) :
      Machine.closeEval ((execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).runFrom
        (queryParty i x >>= k) (toExec s)) =
        Machine.closeEval ((execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).runFrom
          (k (factOnInput (fun _ => 4) (fun _ => 2) i x s).1)
          (toExec (factOnInput (fun _ => 4) (fun _ => 2) i x s).2)) :=
    closeEval_runFrom_fact_party S 0 i x k (toExec s)
  have hadv (s : ACTState 2)
      (k : RoutedNetR (ACTOutput 2) (PlainACTNetR 2) → ProbOracleComp (PlainACTEnvSpec 2) Bool) :
      Machine.closeEval ((execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).runFrom
        (queryAdv (.inr .headers) >>= k) (toExec s)) =
        let s₁ := (factOnBackdoor (fun _ => 4) (.deliverIssue 0) s).2
        let s₂ := (factOnBackdoor (fun _ => 4) (.deliverIssue 1) s₁).2
        let hs := match (factOnBackdoor (fun _ => 4) .poll s₂).1 with
          | .snapshot _ spends => if spends.isEmpty then [] else [(1, 0)]
          | _ => []
        Machine.closeEval ((execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).runFrom
          (k (.inr (.headers hs))) (toExec s₂)) := by
    have h1 := congrArg (fun p => PMF.bind (PMF.map (fun (((r, sA), sP) :
        (RoutedNetR (ACTOutput 2) (PlainACTNetR 2) × (S 0 ∅).State) ×
          (corruptRouter ∅ ((fact 2 (fun _ => 4) (fun _ => 2)).toProtocol 0 ∅)).State) =>
        (r, ((sA, sP) :
          (execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).State))) p)
      fun x => Machine.closeEval
        ((execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).runFrom
          (k x.1) x.2)) (hcor (toExec s).1 s)
    rw [queryAdv, Machine.closeEval_runFrom_query_bind, execMachine_handle_inr,
      Machine.closeEval_map]
    refine h1.trans ?_
    simp only [PMF.pure_map, PMF.pure_bind]
    rfl
  have hfalse :
      (exec (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S ∅
        (spendProbeEnv pre 1 2 [] 1 false) 0 []).eval = PMF.pure true := by
    have hinit :
        (execMachine (fact 2 (fun _ => 4) (fun _ => 2)).toProtocol S 0 ∅).init.eval =
          PMF.pure (toExec { secParam := 0, corrupt := ∅ }) := by
      have h := execMachine_ideal_init_of_pure_pair (fact 2 (fun _ => 4) (fun _ => 2)) S 0 ∅
        rfl rfl
      exact (congrArg ProbComp.eval h).trans (ProbComp.eval_pure _)
    rw [exec, Machine.eval_run_of_init_pure _ _ hinit]
    dsimp only [spendProbeEnv, pre, pollNotes]
    simp only [bind_assoc, pure_bind]
    rw [hparty, hparty, hparty, hparty, hadv]
    dsimp only
    rw [hparty, hparty]
    rw [show issuedPair _ _ = some (0, 2) from rfl]
    dsimp only [onIssued, spendProbeStage]
    rw [hadv]
    dsimp only
    rw [hparty, hadv]
    dsimp only
    rw [show decide (senderCount 1 _ < senderCount 1 _) = true from rfl]
    rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  intro b
  cases b
  · exact hfalse
  · exact (eval_exec_fact_spendProbeEnv_swap (mc := fun _ => 4) (cb := fun _ => 2)
      pre hpre le_rfl 1 2 S).symm.trans hfalse

end Cslib.Crypto.Protocols.UC.ACT
