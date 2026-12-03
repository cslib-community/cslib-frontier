/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveStorage
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.PMF.Bind

/-!
# Pre-corruption coupling for write-once `fsmtGroupAdaptive` and write-once `bhOTPChannel` stepping

Internal helper module for `UCAdaptiveOTPChannel.Separation`. It provides two components:

1. **Pre-corruption relational coupling for `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`:**
   before any party is corrupted (`corrupted = ∅`), neither write-once tapes nor snapshot traces are
   exposed, so runs under any adaptive simulator `S` on two valid submitted messages `w₁, w₂` have
   identical observable distributions (collapsing all post-corruption branches to a fixed `bot`),
   provided party queries satisfy `SafeSepPartyQ noLive`.
2. **Write-once router stepping lemmas for `(bhOTPChannel F d).withWriteOnce .nonErasing`:**
   single-step evaluation equations for honest party activations, network queries, corruption-status
   queries, and receiver-`1` corruption under `adaptiveRouter`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.FsmtWOView`, `Cslib.Crypto.Protocols.UC.FsmtWOState`,
  `Cslib.Crypto.Protocols.UC.FsmtWORouterState`: view, state, and router state for
  `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.
* `Cslib.Crypto.Protocols.UC.fsmtWODead`, `Cslib.Crypto.Protocols.UC.FsmtWORel`,
  `Cslib.Crypto.Protocols.UC.SafeSepPartyQ`: post-corruption indicator, pre-corruption state
  relation, and safe party-query predicate.
* `Cslib.Crypto.Protocols.UC.BHWOView`, `Cslib.Crypto.Protocols.UC.BHWOState`,
  `Cslib.Crypto.Protocols.UC.BHWriteOnceSpec`: view, state, and execution port signature for
  `(bhOTPChannel F d).withWriteOnce .nonErasing`.

## Main results

* `Cslib.Crypto.Protocols.UC.fsmtWOExec_dead_keep`: corruption monotonicity for
  `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.
* `Cslib.Crypto.Protocols.UC.fsmtWOExec_couple`: pre-corruption relational coupling on
  `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`.
* `Cslib.Crypto.Protocols.UC.recordCoins_map_unifFinVal`,
  `Cslib.Crypto.Protocols.UC.bhWriteOnce_step_party`,
  `Cslib.Crypto.Protocols.UC.bhWriteOnce_step_net`,
  `Cslib.Crypto.Protocols.UC.bhWriteOnce_step_status`,
  `Cslib.Crypto.Protocols.UC.bhWriteOnce_step_corrupt1`: coin-recording and router stepping lemmas
  for `(bhOTPChannel F d).withWriteOnce .nonErasing`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map mem_support_closeEval_pure)

/-! ### Pre-corruption coupling for `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing` -/

/-- Write-once snapshot view type for `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`. -/
abbrev FsmtWOView : Type := WriteOnceView SmtInput (List Bool) (Option (List Bool))

/-- Write-once inner state type for `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`. -/
abbrev FsmtWOState : Type := WriteOnceState SmtState SmtInput (List Bool) (Option (List Bool)) 2

/-- Router state abbreviation for `(fsmtGroupAdaptive F d).withWriteOnce .nonErasing`. -/
abbrev FsmtWORouterState : Type := AdaptiveRouterState FsmtWOState FsmtWOView 2

/-- Boolean indicator that at least one party has been corrupted in a write-once `fsmt` router
state. -/
@[expose] def fsmtWODead (rs : FsmtWORouterState) : Bool := decide (rs.corrupted ≠ ∅)

/-- Pre-corruption relational invariant equating two write-once `fsmtGroupAdaptive` router states
that agree on all `SmtState` flags while holding valid messages `w₁` and `w₂`, optionally
forbidding `live`/`delivered` when `noLive = true`. Tapes and traces are unconstrained because
neither is observable while `corrupted = ∅`. -/
structure FsmtWORel (noLive : Bool) (w₁ w₂ : List Bool) (r₁ r₂ : FsmtWORouterState) : Prop where
  /-- No party is corrupted in the first state. -/
  cor1 : r₁.corrupted = ∅
  /-- No party is corrupted in the second state. -/
  cor2 : r₂.corrupted = ∅
  /-- First state holds message `w₁`. -/
  msg1 : r₁.inner.inner.msg = some w₁
  /-- Second state holds message `w₂`. -/
  msg2 : r₂.inner.inner.msg = some w₂
  /-- All `SmtState` fields other than `msg` coincide. -/
  fieldsEq : { r₁.inner.inner with msg := none } = { r₂.inner.inner with msg := none }
  /-- When `noLive = true`, the message is neither live nor delivered. -/
  noLiveSpec : noLive = true → r₁.inner.inner.live = false ∧ r₁.inner.inner.delivered = false

/-- Party-query restriction used while coupling pre-corruption write-once `fsmtGroupAdaptive`
executions. -/
@[expose] def SafeSepPartyQ (noLive : Bool) : AdaptivePartyQ 2 SmtInput → Prop
  | .party 0 .recv => noLive = false
  | .party 0 (.send _) => False
  | .party 1 _ => noLive = true
  | .status => True

private theorem pure_bind_couple {α β δ : Type} {p₁ : PMF α} {p₂ : PMF β}
    {a : α} {b : β} {k₁ : α → PMF δ} {k₂ : β → PMF δ}
    (hp₁ : p₁ = PMF.pure a) (hp₂ : p₂ = PMF.pure b) (h : k₁ a = k₂ b) :
    p₁.bind k₁ = p₂.bind k₂ := by
  rw [hp₁, hp₂, PMF.pure_bind, PMF.pure_bind, h]

private theorem fsmtWORouter_dead_keep (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2))
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput SmtBackdoor) (rs : FsmtWORouterState)
    (hd : fsmtWODead rs = true)
    (x : adaptiveProtocolSpec 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView q ×
      FsmtWORouterState)
    (hx : x ∈ (closeEval (((adaptiveRouter .adaptive
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) κ C₀).handle q).run rs)).support) :
    fsmtWODead x.2 = true := by
  have hsub : rs.corrupted ⊆ x.2.corrupted := by
    let R := adaptiveRouter .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) κ C₀
    have hrun := mem_support_closeEval_adaptiveRouter_withWriteOnce_tapePrefix .adaptive
      (fsmtGroupAdaptive F d) .nonErasing κ C₀ (ProbOracleComp.query q) rs (x := x)
    exact (hrun (congrArg (fun p => (closeEval p).support)
      (Machine.runFrom_query R q rs).symm ▸ hx)).2
  exact decide_eq_true fun he =>
    of_decide_eq_true hd (Finset.subset_empty.mp (hsub.trans (he ▸ Finset.Subset.rfl)))

/-- Corruption monotonicity for
`adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ`. -/
theorem fsmtWOExec_dead_keep {NetQ NetR : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView NetQ NetR)
    (κ : ℕ) (q : AdaptivePartyQ 2 SmtInput ⊕ NetQ)
    (sS : (S.machine κ).State) (rs : FsmtWORouterState) (hd : fsmtWODead rs = true)
    {out : adaptiveExecSpec 2 SmtInput (List Bool) NetQ NetR q}
    {sS' : (S.machine κ).State} {rs' : FsmtWORouterState}
    (hx : (out, sS', rs') ∈ (closeEval (((adaptiveExecMachine .adaptive
      ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ).handle q).run (sS, rs))).support) :
    fsmtWODead rs' = true := by
  let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
  rcases q with (⟨i, u⟩ | _) | nq
  · have h := adaptiveExecMachine_handle_inl_party .adaptive Fwo S κ i u sS rs
    have hx' := congrArg (fun p => (closeEval p).support) h ▸ hx
    by_cases hi : i ∈ rs.corrupted <;>
      simp only [hi, ↓reduceIte, Fwo, AdaptiveProtocol.withWriteOnce, fsmtGroupAdaptive,
        IdealFunctionality.toAdaptive, fsmt, StateT.run, ProbOracleComp.sample_pure,
        recordCoins, recordCoinsFrom] at hx' <;>
      exact congrArg (fun x => fsmtWODead x.2.2) (mem_support_closeEval_pure.mp hx') ▸ hd
  · have h := adaptiveExecMachine_handle_inl_status .adaptive Fwo S κ sS rs
    have heq := mem_support_closeEval_pure.mp (congrArg (fun p => (closeEval p).support) h ▸ hx)
    exact congrArg (fun x => fsmtWODead x.2.2) heq ▸ hd
  · have hm : closeEval (((adaptiveExecMachine .adaptive Fwo S κ).handle (.inr nq)).run (sS, rs)) =
        (closeEval ((adaptiveRouter .adaptive Fwo κ (S.initial κ)).runFrom
          (liftAdaptiveNet (((S.machine κ).handle nq).run sS)) rs)).map
          (Equiv.prodAssoc _ _ _) := closeEval_map _ _
    obtain ⟨p, hp, hpeq⟩ := (PMF.mem_support_map_iff _ _ _).mp (congrArg PMF.support hm ▸ hx)
    have hdeq : rs' = p.2 := (Prod.mk.inj (Prod.mk.inj hpeq).2).2.symm
    exact hdeq ▸ Machine.mem_support_closeEval_runFrom_absorbing
      (adaptiveRouter .adaptive Fwo κ (S.initial κ)) (fun r => fsmtWODead r = true)
      (fsmtWORouter_dead_keep F d κ (S.initial κ)) _ rs hd (x := p) hp

private theorem fsmtWORel_inner_eq {noLive : Bool} {w₁ w₂ : List Bool} {s₁ s₂ : FsmtWORouterState}
    (hs : FsmtWORel noLive w₁ w₂ s₁ s₂) :
    ∃ sp arm live ra del,
      s₁.inner.inner = SmtState.mk sp (some w₁) arm live ra del ∧
      s₂.inner.inner = SmtState.mk sp (some w₂) arm live ra del ∧
      (noLive = true → live = false ∧ del = false) := by
  have hm1 := hs.msg1; have hm2 := hs.msg2; have hfl := hs.fieldsEq; have hnl := hs.noLiveSpec
  cases hi1 : s₁.inner.inner; cases hi2 : s₂.inner.inner
  simp only [hi1, hi2] at hm1 hm2 hfl hnl
  subst hm1 hm2
  have hf := congrArg (fun s : SmtState => (s.secParam, s.armed, s.live, s.receiverActive,
    s.delivered)) hfl
  simp only [Prod.mk.injEq] at hf
  rcases hf with ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨_, _, _, _, _, rfl, rfl, hnl⟩

private theorem fsmtWORel_backdoor (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (noLive : Bool) (w₁ w₂ : List Bool) (bq : SmtBackdoor) (s₁ s₂ : FsmtWORouterState)
    (hs : FsmtWORel noLive w₁ w₂ s₁ s₂) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    (SmtState.backdoor bq s₁.inner.inner).1 = (SmtState.backdoor bq s₂.inner.inner).1 ∧
    FsmtWORel noLive w₁ w₂
      (Fwo.recordSnapshot κ { s₁.inner with inner := (SmtState.backdoor bq s₁.inner.inner).2 }
        ∅ s₁.trace)
      (Fwo.recordSnapshot κ { s₂.inner with inner := (SmtState.backdoor bq s₂.inner.inner).2 }
        ∅ s₂.trace) := by
  intro Fwo
  obtain ⟨sp, arm, live, ra, del, hi1, hi2, hnl⟩ := fsmtWORel_inner_eq hs
  rw [hi1, hi2]
  cases bq
  · exact ⟨by simp [SmtState.backdoor], ⟨rfl, rfl, rfl, rfl, rfl, hnl⟩⟩
  · exact ⟨by simp [SmtState.backdoor], ⟨rfl, rfl, rfl, rfl, rfl, hnl⟩⟩
  · refine ⟨by simp only [SmtState.backdoor]; split_ifs <;> simp,
      ⟨rfl, rfl, ?_, ?_, ?_, fun h => ?_⟩⟩
    · simp only [AdaptiveProtocol.recordSnapshot, SmtState.backdoor]; split_ifs <;> rfl
    · simp only [AdaptiveProtocol.recordSnapshot, SmtState.backdoor]; split_ifs <;> rfl
    · simp only [AdaptiveProtocol.recordSnapshot, SmtState.backdoor]; split_ifs <;> rfl
    · simp only [AdaptiveProtocol.recordSnapshot, SmtState.backdoor, (hnl h).1, Bool.false_eq_true,
        ↓reduceIte]
      exact ⟨trivial, (hnl h).2⟩

private theorem fsmtWORouter_couple {α δ : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) (noLive : Bool) (w₁ w₂ : List Bool)
    (netProg : ProbOracleComp
      (netSpec (AdaptiveNetQ 2 SmtInput SmtBackdoor)
        (AdaptiveNetR (List Bool) SmtStatus FsmtWOView)) α)
    (r₁ r₂ : FsmtWORouterState) (hR : FsmtWORel noLive w₁ w₂ r₁ r₂)
    (bot : PMF δ) (f₁ f₂ : α × FsmtWORouterState → PMF δ)
    (hf₁ : ∀ x, fsmtWODead x.2 = true → f₁ x = bot)
    (hf₂ : ∀ x, fsmtWODead x.2 = true → f₂ x = bot)
    (heq : ∀ a s₁ s₂, FsmtWORel noLive w₁ w₂ s₁ s₂ → f₁ (a, s₁) = f₂ (a, s₂)) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let R := adaptiveRouter .adaptive Fwo κ C₀
    (closeEval (R.runFrom (liftAdaptiveNet netProg) r₁)).bind f₁ =
      (closeEval (R.runFrom (liftAdaptiveNet netProg) r₂)).bind f₂ := by
  intro Fwo R
  have hq : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (liftAdaptiveNet (n := 2) (In := SmtInput) (Out := List Bool) netProg) := by
    induction netProg using OracleComp.induction with
    | pure a => exact .pure a
    | query_bind q _ ih =>
      dsimp only [liftAdaptiveNet, Machine.liftRightProgram]
      rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
      rcases q with k | q <;> exact .bind (.query trivial) ih
  refine Machine.closeEval_runFrom_dead_eq R R (Sum.elim (fun _ => False) (fun _ => True))
    (FsmtWORel noLive w₁ w₂) fsmtWODead fsmtWODead bot _ hq r₁ r₂ hR
    (by simp [fsmtWODead, hR.cor1]) (by simp [fsmtWODead, hR.cor2]) f₁ f₂ hf₁ hf₂
    (fun a s₁ s₂ _ _ hs => heq a s₁ s₂ hs)
    (fsmtWORouter_dead_keep F d κ C₀) (fsmtWORouter_dead_keep F d κ C₀) ?_
  intro q s₁ s₂ hqp hs _ _ k₁ k₂ hk₁ hk₂ hkeq
  rcases q with _ | (⟨i, u⟩ | i | bq)
  · exact hqp.elim
  · have hp (s : FsmtWORouterState) (hc : s.corrupted = ∅) :
        closeEval ((R.handle (.inr (.party i u))).run s) = PMF.pure (.party none, s) := by
      dsimp only [R, adaptiveRouter, StateT.run]; simp only [hc, Finset.notMem_empty, ↓reduceIte]
      exact closeEval_pure _
    exact pure_bind_couple (hp s₁ hs.cor1) (hp s₂ hs.cor2)
      (hkeq (.party none) s₁ s₂ (by simp [fsmtWODead, hs.cor1]) (by simp [fsmtWODead, hs.cor2]) hs)
  · have hp (s : FsmtWORouterState) (hc : s.corrupted = ∅) :
        closeEval ((R.handle (.inr (.corrupt i))).run s) =
          PMF.pure (.corrupt (some (Fwo.corruptionReport κ i { s with corrupted := {i} })),
            { s with corrupted := {i} }) := by
      dsimp only [R, adaptiveRouter, StateT.run]
      simp only [hc, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty]
      exact closeEval_pure _
    have hd (s : FsmtWORouterState) : fsmtWODead { s with corrupted := {i} } = true :=
      decide_eq_true fun he => Finset.notMem_empty i (he ▸ Finset.mem_singleton_self i)
    exact pure_bind_couple (hp s₁ hs.cor1) (hp s₂ hs.cor2)
      ((hk₁ _ (hd s₁)).trans (hk₂ _ (hd s₂)).symm)
  · have hp (s : FsmtWORouterState) (hc : s.corrupted = ∅) :
        closeEval ((R.handle (.inr (.net bq))).run s) =
          PMF.pure (.net (SmtState.backdoor bq s.inner.inner).1,
            Fwo.recordSnapshot κ
              { s.inner with inner := (SmtState.backdoor bq s.inner.inner).2 } ∅ s.trace) := by
      dsimp only [R, Fwo, adaptiveRouter, AdaptiveProtocol.withWriteOnce, fsmtGroupAdaptive,
        IdealFunctionality.toAdaptive, fsmt, StateT.run]
      simp only [hc, ProbOracleComp.sample_pure, pure_bind]; exact closeEval_pure _
    obtain ⟨hrep, hrel⟩ := fsmtWORel_backdoor F d κ noLive w₁ w₂ bq s₁ s₂ hs
    exact pure_bind_couple (hp s₁ hs.cor1) (hp s₂ hs.cor2)
      ((congrArg (fun r => k₁ (.net r, _)) hrep).trans
        (hkeq _ _ _ (by simp [fsmtWODead, AdaptiveProtocol.recordSnapshot])
          (by simp [fsmtWODead, AdaptiveProtocol.recordSnapshot]) hrel))

private theorem fsmtWORel_input (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (noLive : Bool) (w₁ w₂ : List Bool) (i : Fin 2) (u : SmtInput)
    (hqp : SafeSepPartyQ noLive (.party i u)) (t₁ t₂ : FsmtWORouterState)
    (ht : FsmtWORel noLive w₁ w₂ t₁ t₂) (tp₁ tp₂ : Fin 2 →
      List (PartyActivationRecord SmtInput (List Bool) (Option (List Bool)))) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let valid := fun k w => F.isElem (d k, w)
    (SmtState.input valid i u t₁.inner.inner).1 = (SmtState.input valid i u t₂.inner.inner).1 ∧
    FsmtWORel noLive w₁ w₂
      (Fwo.recordSnapshot κ
        { inner := (SmtState.input valid i u t₁.inner.inner).2, tapes := tp₁ } ∅ t₁.trace)
      (Fwo.recordSnapshot κ
        { inner := (SmtState.input valid i u t₂.inner.inner).2, tapes := tp₂ } ∅ t₂.trace) := by
  intro Fwo valid
  obtain ⟨sp, arm, live, ra, del, hi1, hi2, hnl⟩ := fsmtWORel_inner_eq ht
  rw [hi1, hi2]
  fin_cases i
  · cases u with
    | send _ => exact hqp.elim
    | recv =>
      cases arm <;>
        exact ⟨rfl, ⟨rfl, rfl, by simp [AdaptiveProtocol.recordSnapshot, SmtState.input],
          by simp [AdaptiveProtocol.recordSnapshot, SmtState.input],
          by simp [AdaptiveProtocol.recordSnapshot, SmtState.input],
          fun h => by simp [show noLive = false from hqp] at h⟩⟩
  · obtain ⟨hl, hd⟩ := hnl hqp
    subst hl hd
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- Pre-corruption relational coupling for
`adaptiveExecMachine .adaptive ((fsmtGroupAdaptive F d).withWriteOnce .nonErasing) S κ`: runs on
two valid messages `w₁, w₂` produce identical post-bind distributions whenever all post-corruption
continuations collapse to `bot`. -/
theorem fsmtWOExec_couple {NetQ NetR α δ : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc)
    (S : AdaptiveAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus FsmtWOView NetQ NetR)
    (κ : ℕ) (noLive : Bool) (w₁ w₂ : List Bool)
    (prog : ProbOracleComp (adaptiveExecSpec 2 SmtInput (List Bool) NetQ NetR) α)
    (hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (SafeSepPartyQ noLive) (fun _ => True))) prog)
    (sS : (S.machine κ).State) (r₁ r₂ : FsmtWORouterState) (hR : FsmtWORel noLive w₁ w₂ r₁ r₂)
    (bot : PMF δ) (f₁ f₂ : α × ((S.machine κ).State × FsmtWORouterState) → PMF δ)
    (hf₁ : ∀ a sA r, fsmtWODead r = true → f₁ (a, sA, r) = bot)
    (hf₂ : ∀ a sA r, fsmtWODead r = true → f₂ (a, sA, r) = bot)
    (heq : ∀ a sA t₁ t₂, FsmtWORel noLive w₁ w₂ t₁ t₂ → f₁ (a, sA, t₁) = f₂ (a, sA, t₂)) :
    let Fwo := (fsmtGroupAdaptive F d).withWriteOnce .nonErasing
    let M := adaptiveExecMachine .adaptive Fwo S κ
    (closeEval (M.runFrom prog (sS, r₁))).bind f₁ =
      (closeEval (M.runFrom prog (sS, r₂))).bind f₂ := by
  intro Fwo M
  refine Machine.closeEval_runFrom_dead_eq M M (Sum.elim (SafeSepPartyQ noLive) (fun _ => True))
    (fun a b => a.1 = b.1 ∧ FsmtWORel noLive w₁ w₂ a.2 b.2) (fun x => fsmtWODead x.2)
    (fun x => fsmtWODead x.2) bot prog hprog (sS, r₁) (sS, r₂) ⟨rfl, hR⟩
    (by simp [fsmtWODead, hR.cor1]) (by simp [fsmtWODead, hR.cor2]) f₁ f₂
    (fun ⟨a, sA, r⟩ hr => hf₁ a sA r hr) (fun ⟨a, sA, r⟩ hr => hf₂ a sA r hr)
    (fun a ⟨sA, t₁⟩ ⟨sB, t₂⟩ _ _ ⟨hs, ht⟩ => by subst hs; exact heq a sA t₁ t₂ ht)
    (fun q ⟨sA, r⟩ hd ⟨_, _, _⟩ hx => fsmtWOExec_dead_keep F d S κ q sA r hd hx)
    (fun q ⟨sA, r⟩ hd ⟨_, _, _⟩ hx => fsmtWOExec_dead_keep F d S κ q sA r hd hx) ?_
  intro q ⟨sA, t₁⟩ ⟨sB, t₂⟩ hqp ⟨hs, ht⟩ _ _ k₁ k₂ hk₁ hk₂ hkeq
  subst hs
  rcases q with (⟨i, u⟩ | _) | nq
  · let upd (t : FsmtWORouterState) : FsmtWOState :=
      let res := SmtState.input (fun k w => F.isElem (d k, w)) i u t.inner.inner
      let r_ : PartyActivationRecord SmtInput (List Bool) (Option (List Bool)) :=
        { input := u, output := res.1, coins := [], postView := fsmtGroupReveal κ res.2 i }
      { inner := res.2
        tapes := fun j => if j = i then t.inner.tapes i ++ [r_] else t.inner.tapes j }
    have hp (t : FsmtWORouterState) (hc : t.corrupted = ∅) :
        closeEval ((M.handle (.inl (.party i u))).run (sA, t)) =
          PMF.pure ((SmtState.input (fun k w => F.isElem (d k, w)) i u t.inner.inner).1,
            (sA, Fwo.recordSnapshot κ (upd t) ∅ t.trace)) := by
      refine (congrArg closeEval (adaptiveExecMachine_handle_inl_party .adaptive
        Fwo S κ i u sA t)).trans ?_
      simp only [hc, Finset.notMem_empty, ↓reduceIte, Fwo, AdaptiveProtocol.withWriteOnce,
        fsmtGroupAdaptive, IdealFunctionality.toAdaptive, fsmt, StateT.run,
        ProbOracleComp.sample_pure, recordCoins, recordCoinsFrom]
      exact closeEval_pure _
    obtain ⟨hrep, hrel⟩ := fsmtWORel_input F d κ noLive w₁ w₂ i u hqp t₁ t₂ ht
      (upd t₁).tapes (upd t₂).tapes
    exact pure_bind_couple (hp t₁ ht.cor1) (hp t₂ ht.cor2)
      ((congrArg (fun r => k₁ (r, _)) hrep).trans
        (hkeq _ _ _ (by simp [fsmtWODead, AdaptiveProtocol.recordSnapshot])
          (by simp [fsmtWODead, AdaptiveProtocol.recordSnapshot]) ⟨rfl, hrel⟩))
  · have hp (t : FsmtWORouterState) (hc : t.corrupted = ∅) :
        closeEval ((M.handle (.inl .status)).run (sA, t)) =
          PMF.pure ((∅ : Finset (Fin 2)), (sA, t)) := by
      refine (congrArg closeEval (adaptiveExecMachine_handle_inl_status .adaptive
        Fwo S κ sA t)).trans ?_
      rw [hc]; exact closeEval_pure _
    exact pure_bind_couple (hp t₁ ht.cor1) (hp t₂ ht.cor2)
      (hkeq (∅ : Finset (Fin 2)) (sA, t₁) (sA, t₂)
        (decide_eq_false (not_not.mpr ht.cor1)) (decide_eq_false (not_not.mpr ht.cor2)) ⟨rfl, ht⟩)
  · have hm (t : FsmtWORouterState) : closeEval ((M.handle (.inr nq)).run (sA, t)) =
        (closeEval ((adaptiveRouter .adaptive Fwo κ (S.initial κ)).runFrom
          (liftAdaptiveNet (((S.machine κ).handle nq).run sA)) t)).bind fun p =>
          PMF.pure (p.1.1, (p.1.2, p.2)) := closeEval_map _ _
    refine (congrArg (·.bind k₁) (hm t₁)).trans ((PMF.bind_bind _ _ _).trans ?_)
    refine Eq.trans ?_ ((PMF.bind_bind _ _ _).symm.trans (congrArg (·.bind k₂) (hm t₂)).symm)
    exact fsmtWORouter_couple F d κ (S.initial κ) noLive w₁ w₂ _ t₁ t₂ ht bot _ _
      (fun x hx => (PMF.pure_bind _ _).trans (hk₁ _ hx))
      (fun x hx => (PMF.pure_bind _ _).trans (hk₂ _ hx))
      fun a s₁ s₂ hs => (PMF.pure_bind _ _).trans ((hkeq a.1 (a.2, s₁) (a.2, s₂)
        (by simp [fsmtWODead, hs.cor1]) (by simp [fsmtWODead, hs.cor2]) ⟨rfl, hs⟩).trans
        (PMF.pure_bind _ _).symm)

/-! ### Write-once router stepping lemmas for `(bhOTPChannel F d).withWriteOnce .nonErasing` -/

/-- Write-once snapshot view type for `(bhOTPChannel F d).withWriteOnce .nonErasing`. -/
abbrev BHWOView : Type := WriteOnceView SmtInput (List Bool) BHView

/-- Write-once protocol state type for `(bhOTPChannel F d).withWriteOnce .nonErasing`. -/
abbrev BHWOState : Type := WriteOnceState BHState SmtInput (List Bool) BHView 2

/-- Execution port signature for `(bhOTPChannel F d).withWriteOnce` with the dummy adversary. -/
abbrev BHWriteOnceSpec :=
  adaptiveProtocolSpec 2 SmtInput (List Bool) BHNetQ BHNetR BHWOView

/-- `recordCoins` on `Fin.val <$> ProbComp.unifFin (q - 1) >>= k` records the single
`ProbComp.unifFin (q - 1)` draw. -/
theorem recordCoins_map_unifFinVal {α : Type} (q : ℕ)
    (k : ℕ → ProbOracleComp OracleSpec.empty α) :
    recordCoins (ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (q - 1)) >>= k) =
      ProbOracleComp.sample (ProbComp.unifFin (q - 1)) >>= fun r =>
        recordCoinsFrom [⟨q - 1, r⟩] (k r.val) := by
  dsimp only [recordCoins]
  rw [ProbOracleComp.sample_map, bind_map_left, recordCoinsFrom_bind,
    recordCoinsFrom_sample_unifFin, bind_map_left]; rfl

/-- One honest party-input step of `(bhOTPChannel F d).withWriteOnce .nonErasing`. -/
theorem bhWriteOnce_step_party (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (i : Fin 2) (x : SmtInput)
    (k : BHWriteOnceSpec (.inl (.party i x)) → ProbOracleComp BHWriteOnceSpec Bool)
    (ws : BHWOState) (tr : Fin 2 → List BHWOView) :
    let P := (bhOTPChannel F d).withWriteOnce .nonErasing
    let R := adaptiveRouter .adaptive P κ ∅
    (closeEval (R.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl (.party i x)) >>= k)
      (AdaptiveRouterState.mk ws ∅ tr))).map Prod.fst =
      (closeEval (recordCoins
        (if i = 0 then bhSenderStep F (d κ) x ws.inner else bhRecvStep F (d κ) ws.inner))).bind
        fun ((out, s'), coins) =>
          let r_ : PartyActivationRecord SmtInput (List Bool) BHView :=
            { input := x, output := out, coins := coins, postView := bhViewOf i s' }
          let ws' : BHWOState :=
            { inner := s',
              tapes := fun j => if j = i then ws.tapes i ++ [r_] else ws.tapes j }
          (closeEval (R.runFrom (k out)
            (AdaptiveRouterState.mk ws' ∅ (fun j => tr j ++ [P.view κ j ws'])))).map Prod.fst := by
  intro P R
  let prog := if i = 0 then bhSenderStep F (d κ) x ws.inner else bhRecvStep F (d κ) ws.inner
  let mk (rc : (Option (List Bool) × BHState) × OracleComp.Transcript unifSpec) :
      Option (List Bool) × BHWOState :=
    let r_ : PartyActivationRecord SmtInput (List Bool) BHView :=
      { input := x, output := rc.1.1, coins := rc.2, postView := bhViewOf i rc.1.2 }
    (rc.1.1, { inner := rc.1.2,
               tapes := fun j => if j = i then ws.tapes i ++ [r_] else ws.tapes j })
  exact adaptiveRouter_empty_step_map P κ (.inl (.party i x)) k ws tr (recordCoins prog) mk
    (by
      dsimp only [P, adaptiveRouter, AdaptiveProtocol.withWriteOnce, bhOTPChannel, StateT.run]
      simp only [Finset.notMem_empty, ↓reduceIte]
      change ((recordCoins prog >>= fun rc => pure (mk rc)) >>= fun p =>
        pure (p.1, AdaptiveRouterState.mk p.2 ∅ (fun j => tr j ++ [P.view κ j p.2]))) = _
      rw [bind_assoc]; congr 1)

/-- One network-query step of `(bhOTPChannel F d).withWriteOnce .nonErasing`. -/
theorem bhWriteOnce_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (q : BHNetQ)
    (k : BHWriteOnceSpec (.inr (.net q)) → ProbOracleComp BHWriteOnceSpec Bool)
    (ws : BHWOState) (tr : Fin 2 → List BHWOView) :
    let P := (bhOTPChannel F d).withWriteOnce .nonErasing
    let R := adaptiveRouter .adaptive P κ ∅
    (closeEval (R.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.net q)) >>= k)
      (AdaptiveRouterState.mk ws ∅ tr))).map Prod.fst =
      (closeEval (bhNetStep F (d κ) q ws.inner)).bind fun (res, s') =>
        let ws' : BHWOState := { inner := s', tapes := ws.tapes }
        (closeEval (R.runFrom (k (.net res))
          (AdaptiveRouterState.mk ws' ∅ (fun j => tr j ++ [P.view κ j ws'])))).map Prod.fst := by
  intro P R
  exact adaptiveRouter_empty_step_map P κ (.inr (.net q)) k ws tr (bhNetStep F (d κ) q ws.inner)
    (fun p => (AdaptiveNetR.net p.1, { inner := p.2, tapes := ws.tapes }))
    (by
      change ((bhNetStep F (d κ) q ws.inner >>= fun p =>
        pure (p.1, ({ inner := p.2, tapes := ws.tapes } : BHWOState))) >>= fun p =>
        pure (AdaptiveNetR.net p.1,
          AdaptiveRouterState.mk p.2 ∅ (fun j => tr j ++ [P.view κ j p.2]))) = _
      rw [bind_assoc]; congr 1)

/-- One corruption-status query step of `(bhOTPChannel F d).withWriteOnce .nonErasing`. -/
theorem bhWriteOnce_step_status (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (k : BHWriteOnceSpec (.inl .status) → ProbOracleComp BHWriteOnceSpec Bool)
    (ws : BHWOState) (tr : Fin 2 → List BHWOView) :
    let R := adaptiveRouter .adaptive ((bhOTPChannel F d).withWriteOnce .nonErasing) κ ∅
    let e : BHWriteOnceSpec (.inl .status) := (∅ : Finset (Fin 2))
    (closeEval (R.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec) (.inl .status) >>= k)
      (AdaptiveRouterState.mk ws ∅ tr))).map Prod.fst =
      (closeEval (R.runFrom (k e) (AdaptiveRouterState.mk ws ∅ tr))).map Prod.fst := by
  intro R e
  refine (congrArg (PMF.map Prod.fst)
    (Machine.closeEval_runFrom_query_bind R (.inl .status) k _)).trans ?_
  have h : closeEval ((R.handle (.inl .status)).run (AdaptiveRouterState.mk ws ∅ tr)) =
      PMF.pure (e, AdaptiveRouterState.mk ws ∅ tr) := closeEval_pure _
  exact (PMF.map_bind _ _ _).trans ((congrArg (fun μ => PMF.bind μ _) h).trans (PMF.pure_bind _ _))

/-- Receiver-`1` adaptive corruption step of `(bhOTPChannel F d).withWriteOnce .nonErasing`. -/
theorem bhWriteOnce_step_corrupt1 (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    (k : BHWriteOnceSpec (.inr (.corrupt 1)) → ProbOracleComp BHWriteOnceSpec Bool)
    (ws : BHWOState) (tr : Fin 2 → List BHWOView) :
    let P := (bhOTPChannel F d).withWriteOnce .nonErasing
    let R := adaptiveRouter .adaptive P κ ∅
    let inn' : BHState := { ws.inner with corrupted := insert 1 ws.inner.corrupted }
    let rep : CorruptionReport BHWOView :=
      { current := { current := bhViewOf 1 inn', tape := some (ws.tapes 1) },
        history := some (tr 1) }
    (closeEval (R.runFrom (ProbOracleComp.query (spec := BHWriteOnceSpec) (.inr (.corrupt 1)) >>= k)
      (AdaptiveRouterState.mk ws ∅ tr))).map Prod.fst =
      (closeEval (R.runFrom (k (.corrupt (some rep)))
        (AdaptiveRouterState.mk { ws with inner := inn' } {1} tr))).map Prod.fst := by
  intro P R inn' rep
  refine (congrArg (PMF.map Prod.fst)
    (Machine.closeEval_runFrom_query_bind R (.inr (.corrupt 1)) k _)).trans ?_
  have h : closeEval ((R.handle (.inr (.corrupt 1))).run (AdaptiveRouterState.mk ws ∅ tr)) =
      PMF.pure (.corrupt (some rep), AdaptiveRouterState.mk { ws with inner := inn' } {1} tr) := by
    dsimp only [R, P, adaptiveRouter, AdaptiveProtocol.corruptionReport,
      AdaptiveProtocol.withWriteOnce, bhOTPChannel, StateT.run, rep, inn']
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.insert_empty]
    exact closeEval_pure _
  exact (PMF.map_bind _ _ _).trans ((congrArg (fun μ => PMF.bind μ _) h).trans (PMF.pure_bind _ _))

end Cslib.Crypto.Protocols.UC
