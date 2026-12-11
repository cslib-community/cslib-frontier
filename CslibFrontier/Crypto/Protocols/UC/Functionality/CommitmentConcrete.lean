/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Pre-Open Hiding and Post-Commit Binding for `fcomVal`

This module provides **original library infrastructure** (no cited theorem) establishing
resource-indexed concrete security characterizations (`Game.IndistinguishableWithin`,
`Game.SuccWithin`) for the ideal two-party commitment functionality `fcomVal`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment`), specialized in `Commitment.lean`
to bit commitment `fcom := fcomVal 0 Bool`:

* **Unconditional `0`-error pre-open hiding (`exec_fcomVal_comHidingEnv_eq`,
  `fcomVal_hiding_indistinguishableWithin`):** For every static corruption set `C` (covering
  `C = ∅`, `{1 - sender}`, `{sender}`, and `Finset.univ`) when inputs are restricted to
  `ComHidingInput` (commit without `openCom`), executing `fcomVal sender E` on challenge value
  `v₀` vs `v₁` via `comHidingEnv` yields identical execution distributions for every adversary `A`
  and environment `Z`, giving error `0` over arbitrary `{Resource : Type*}` and `Within`. Note that
  when `sender ∈ C`, `corruptRouter` discards party-port `.commit v` inputs to `sender`, so
  neither challenge value enters `fcomVal`; when `sender ∉ C`, pre-open `.commit` and `.query`
  queries keep committer and receiver views independent of `v`.
* **Unconditional `0`-error post-commit binding (`execMachine_fcomVal_mem_support_active`,
  `comBindGame_fcomVal_eq_pure_false`, `fcomVal_binding_succWithin`):** Once `v` is recorded in an
  active state `.active v phase` of `fcomVal sender E`, every reachable state preserves
  `.active v _` even against a corrupted committer (`sender ∈ C`), so receiver `1 - sender` never
  observes `.opened v'` with `v' ≠ v` (`Game.SuccWithin` error `0` over arbitrary `{Resource}`
  and `Within`). Note that when `(1 - sender) ∈ C`, `corruptRouter` blocks
  `queryParty (1 - sender) .query` with `none`, so `comBindGame π C s₀ sender v cfg κ = PMF.pure
  false` holds trivially for every protocol `π`; non-trivial honest-receiver binding applies when
  `(1 - sender) ∉ C`.

## Scope and model conventions

All statements live in the static-corruption, pull-port UC execution model of
`CslibFrontier.Crypto.Protocols.UC.Execution`. Both `0`-error guarantees quantify over arbitrary
adversaries and environments without call-budget preconditions or running-time claims (#6043,
#11047).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComHidingInput`, `Cslib.Crypto.Protocols.UC.comHidingEnv`:
  no-`openCom` party-input interface and challenge-value environment compiler for `fcomVal`.
* `Cslib.Crypto.Protocols.UC.ComBindInstance`, `Cslib.Crypto.Protocols.UC.comBindGame`:
  post-commit UC binding experiment against receiver `1 - sender` for an arbitrary commitment
  protocol `π` over `{NetQ NetR : Type}` (vacuous when `(1 - sender) ∈ C`).

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fcomVal_comHidingEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fcomVal_hiding_indistinguishableWithin`: exact equality and
  unconditional `0`-error pre-open hiding of `fcomVal`.
* `Cslib.Crypto.Protocols.UC.execMachine_fcomVal_mem_support_active`,
  `Cslib.Crypto.Protocols.UC.comBindGame_fcomVal_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fcomVal_binding_succWithin`: active-value state invariant and
  unconditional `0`-error post-commit binding of `fcomVal`.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001],
  Figure 2 ($\mathcal{F}_{\mathrm{com}}$) background; the concrete UC bounds here are original
  library characterizations.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Unconditional pre-open hiding of `fcomVal` -/

/-- Party inputs restricted to pre-open interaction (no `openCom`), allowing committing to the
challenge value and receiver `query` polling. -/
inductive ComHidingInput : Type
  /-- Commit on party port `sender` to the experiment's challenge value. -/
  | commit
  /-- Poll receiver output (or trigger a committer no-op). -/
  | query
  deriving DecidableEq, Repr

/-- Compile an environment over `ComHidingInput` into an environment over `ValComInput E`
substituting `.commit v` for every `.commit` query. -/
@[expose] def comHidingEnv {E AdvQ AdvR : Type} (v : E)
    (Z : Environment 2 ComHidingInput (ValComOutput E) AdvQ AdvR) :
    Environment 2 (ValComInput E) (ValComOutput E) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec
          (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR)) (.inl k))
        (fun q => Sum.casesOn q
          (fun p => ProbOracleComp.query
            (spec := execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR)
            (.inl (p.1, p.2.casesOn (.commit v) .query)))
          (fun a => ProbOracleComp.query
            (spec := execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR) (.inr a))))
      (Z κ z)

/-- Pre-open hiding relation between executions of `fcomVal sender E` on challenge values `v₀`
and `v₁`: when `sender ∈ C` the party port for `sender` is refused so both states stay identical,
and when `sender ∉ C` either both are `.idle` or both are `.committed` to their respective values
with the same receipt-delivery flag `recDel`. -/
private def ComHidingRel {E : Type} (C : Finset (Fin 2)) (sender : Fin 2) (v₀ v₁ : E)
    (s₀ s₁ : ValComState E) : Prop :=
  if sender ∈ C then s₀ = s₁ else
    (s₀ = .idle ∧ s₁ = .idle) ∨
      ∃ recDel : Bool, s₀ = .committed v₀ recDel ∧ s₁ = .committed v₁ recDel

private theorem ComHidingRel.stepInput_of_ne_or_mem {E : Type} {C : Finset (Fin 2)}
    {sender i : Fin 2} (hnom : i ≠ sender ∨ i ∈ C) {v₀ v₁ : E} {s₀ s₁ : ValComState E}
    (h : ComHidingRel C sender v₀ v₁ s₀ s₁) (x : ValComInput E) :
    (s₀.stepInput sender i x).1 = (s₁.stepInput sender i x).1 ∧
      ComHidingRel C sender v₀ v₁ (s₀.stepInput sender i x).2 (s₁.stepInput sender i x).2 := by
  by_cases hc : sender ∈ C
  · simp only [ComHidingRel, hc, ↓reduceIte] at h ⊢
    rw [h]
    exact ⟨rfl, rfl⟩
  · have hne : i ≠ sender := hnom.elim id fun hi heq => hc (heq ▸ hi)
    simp only [ComHidingRel, hc, ↓reduceIte] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨recDel, rfl, rfl⟩
    · cases x <;>
        simp [ValComState.stepInput, hne, ValComState.receiverView]
    · cases x <;> cases recDel <;>
        simp [ValComState.stepInput, hne, ValComState.receiverView, ValComState.committed]

private theorem ComHidingRel.stepBackdoor {E : Type} {C : Finset (Fin 2)} {sender : Fin 2}
    {v₀ v₁ : E} {s₀ s₁ : ValComState E} (h : ComHidingRel C sender v₀ v₁ s₀ s₁)
    (q : CommitmentBackdoor) :
    (s₀.stepBackdoor q).1 = (s₁.stepBackdoor q).1 ∧
      ComHidingRel C sender v₀ v₁ (s₀.stepBackdoor q).2 (s₁.stepBackdoor q).2 := by
  by_cases hc : sender ∈ C
  · simp only [ComHidingRel, hc, ↓reduceIte] at h ⊢
    rw [h]
    exact ⟨rfl, rfl⟩
  · simp only [ComHidingRel, hc, ↓reduceIte] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | ⟨recDel, rfl, rfl⟩
    · cases q <;>
        simp [ValComState.stepBackdoor, ValComState.backdoorView, ValComState.applyDeliverCommit,
          ValComState.applyDeliverOpen]
    · cases q <;> cases recDel <;>
        simp [ValComState.stepBackdoor, ValComState.backdoorView, ValComState.applyDeliverCommit,
          ValComState.applyDeliverOpen, ValComState.committed]

private theorem corruptRouter_fcomVal_comHiding_net {E : Type} (sender : Fin 2)
    (v₀ v₁ : E) (κ : ℕ) (C : Finset (Fin 2)) {α β : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E)))) α)
    (s₀ s₁ : ValComState E) (hs : ComHidingRel C sender v₀ v₁ s₀ s₁)
    (f g : α × ValComState E → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a s₀' s₁', ComHidingRel C sender v₀ v₁ s₀' s₁' → f (a, s₀') = g (a, s₁')) :
    ((corruptRouter C ((fcomVal sender E).toProtocol κ C)).runFrom (liftNet prog) s₀ >>= f) =
      ((corruptRouter C ((fcomVal sender E).toProtocol κ C)).runFrom (liftNet prog) s₁ >>= g) := by
  let Rnet := corruptRouter C ((fcomVal sender E).toProtocol κ C)
  refine Machine.runFrom_interpret_intertwine Rnet Rnet
    (fun q => ProbOracleComp.query (Sum.inr q)) (fun q => ProbOracleComp.query (Sum.inr q))
    (fun _ => True) (ComHidingRel C sender v₀ v₁) prog (OracleComp.QueriesSatisfy.of_forall
      (fun q => by cases q <;> trivial) _) s₀ s₁ hs f g hfg fun q s₀' s₁' _ _ _ hrel hk => ?_
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hres := hrel.stepInput_of_ne_or_mem (Or.inr hi) x
      uc_norm [Rnet, corruptRouter_handle_inr_inl_of_mem C _ hi, IdealFunctionality.toProtocol,
        fcomVal, Functor.map, StateT.map, StateT.run, hres.1]
      exact hk (.inl (s₁'.stepInput sender i x).1) _ _ hres.2
    · uc_norm [Rnet, corruptRouter_handle_inr_inl_of_notMem C _ hi]
      exact hk (.inl none) s₀' s₁' hrel
  · have hres := hrel.stepBackdoor bq
    uc_norm [Rnet, corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fcomVal,
      Functor.map, StateT.map, StateT.run, hres.1]
    exact hk (.inr (s₁'.stepBackdoor bq).1) _ _ hres.2

/-- Exact distribution- and program-level hiding of `fcomVal sender E`: for every static
corruption set `C`, any pre-open environment `comHidingEnv v₀ Z` and `comHidingEnv v₁ Z` produce
identical executions against any adversary `A`. When `sender ∈ C`, `corruptRouter` discards
party-port `.commit v` inputs to `sender`, so neither challenge value enters `fcomVal`; when
`sender ∉ C`, pre-open views remain independent of `v`. -/
theorem exec_fcomVal_comHidingEnv_eq {E : Type} (sender : Fin 2) (v₀ v₁ : E) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 ComHidingInput (ValComOutput E) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fcomVal sender E).toProtocol A C (comHidingEnv v₀ Z) κ z =
      exec (fcomVal sender E).toProtocol A C (comHidingEnv v₁ Z) κ z := by
  let EM := execMachine (fcomVal sender E).toProtocol A κ C
  let qMap (v : E) : (q : (Fin 2 × ComHidingInput) ⊕ AdvQ) → ProbOracleComp
      (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR)
      (execSpec 2 ComHidingInput (ValComOutput E) AdvQ AdvR q) := fun q => Sum.casesOn q
    (fun p => ProbOracleComp.query (Sum.inl (p.1, p.2.casesOn (.commit v) .query)))
    fun a => ProbOracleComp.query (Sum.inr a)
  have hinit : (execMachine (fcomVal sender E).toProtocol A κ C).init =
      (fun sA => ((sA, .idle) : EM.State)) <$> (A κ C).init := by
    uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fcomVal, bind_pure_comp]
  uc_norm [exec, Machine.run, Machine.link, comHidingEnv, hinit]
  refine bind_congr fun (sA : (A κ C).State) => ?_
  rw [← Machine.closeProgram_map, ← Machine.closeProgram_map]
  refine congrArg Machine.closeProgram ?_
  simpa only [map_eq_pure_bind, qMap] using Machine.runFrom_interpret_intertwine EM EM (qMap v₀)
      (qMap v₁) (fun _ => True) (fun st₀ st₁ => st₀.1 = st₁.1 ∧ ComHidingRel C sender v₀ v₁
        st₀.2 st₁.2) (Z κ z) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial)
      _) ((sA, .idle) : EM.State) (sA, .idle) ⟨rfl, by simp [ComHidingRel]⟩ (fun p => pure p.1)
      (fun p => pure p.1) (fun _ _ _ _ => rfl) fun q st₀ st₁ k₀ k₁ _ ⟨hA, hrel⟩ hk => by
        rcases q with ⟨i, inp⟩ | a <;> dsimp only [qMap]
        · by_cases hi : i ∈ C
          · uc_norm [EM, execMachine_handle_inl_of_mem _ A κ C hi]
            exact hk none _ _ ⟨hA, hrel⟩
          · uc_norm [EM, execMachine_handle_inl_of_notMem _ A κ C hi]
            uc_norm [IdealFunctionality.toProtocol, fcomVal, StateT.run, hA]
            by_cases his : i = sender
            · subst his
              simp only [ComHidingRel, hi, ↓reduceIte] at hrel
              rcases hrel with ⟨h0, h1⟩ | ⟨recDel, h0, h1⟩ <;> rw [h0, h1] <;> cases inp <;>
                simp only [ValComState.stepInput, ValComState.committed, ↓reduceIte,
                  ProbOracleComp.sample_pure] <;>
                exact hk none _ _ ⟨rfl, by simp [ComHidingRel, hi, ValComState.committed]⟩
            · cases inp
              · simp only [ValComState.stepInput, his, ↓reduceIte, ProbOracleComp.sample_pure]
                exact hk none _ _ ⟨rfl, hrel⟩
              · have hr := hrel.stepInput_of_ne_or_mem (Or.inl his) .query
                exact hr.1 ▸ hk _ _ _ ⟨rfl, hr.2⟩
        · uc_norm [EM]
          rw [execMachine_handle_inr, execMachine_handle_inr]
          uc_norm [hA, map_eq_pure_bind]
          exact corruptRouter_fcomVal_comHiding_net sender v₀ v₁ κ C (((A κ C).handle a).run st₁.1)
            st₀.2 st₁.2 hrel (fun ⟨⟨r, sA'⟩, sF'⟩ => k₀ (r, (sA', sF')))
            (fun ⟨⟨r, sA'⟩, sF'⟩ => k₁ (r, (sA', sF')))
            fun ⟨r, sA'⟩ s₀' s₁' hr => hk r _ _ ⟨rfl, hr⟩

/-- **Unconditional `0`-error pre-open hiding of `fcomVal`:** for every static corruption set `C`
(discarding party-port `.commit v` inputs to `sender` when `sender ∈ C`), adversary `A`, and
resource predicate `Within`, `comHidingEnv v₀` and `comHidingEnv v₁` are
`Game.IndistinguishableWithin` with error `0`. -/
theorem fcomVal_hiding_indistinguishableWithin {E : Type} {Resource : Type*} (sender : Fin 2)
    (v₀ v₁ : E) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource →
      Environment 2 ComHidingInput (ValComOutput E) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fcomVal sender E).toProtocol A C (comHidingEnv v₀ Z) κ z).eval)
      (fun Z κ => (exec (fcomVal sender E).toProtocol A C (comHidingEnv v₁ Z) κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fcomVal_comHidingEnv_eq sender v₀ v₁ A C Z κ z, Game.advantage_self]

/-! ### Unconditional post-commit binding of `fcomVal` -/

/-- An adversary and interactive environment body for the post-commit UC binding game over network
oracle interface `(NetQ, NetR)`. -/
structure ComBindInstance (E NetQ NetR AdvQ AdvR : Type) : Type 1 where
  /-- Interactive UC adversary talking to the commitment protocol's routed network port. -/
  adv : ExecAdversary 2 (ValComInput E) (ValComOutput E) NetQ NetR AdvQ AdvR
  /-- Environment body interacting after commitment before receiver `1 - sender` polls `.query`. -/
  body : ℕ → List Bool →
    ProbOracleComp (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR) Unit
  /-- Auxiliary input string supplied to `body`. -/
  aux : List Bool

/-- Post-commit UC binding game starting with commitment protocol `π` in state `s₀ κ`: runs
`cfg.body κ cfg.aux` against `cfg.adv`, then instructs receiver `1 - sender` to poll `.query`,
succeeding iff the receiver observes `some (.opened v')` for some `v' ≠ v`. Note that when
`(1 - sender) ∈ C`, `corruptRouter` returns `none` on `queryParty (1 - sender) .query`, so
`comBindGame π C s₀ sender v cfg κ = PMF.pure false` trivially for every protocol `π`;
honest-receiver binding applies when `(1 - sender) ∉ C`. -/
@[expose] noncomputable def comBindGame {E NetQ NetR AdvQ AdvR : Type} [DecidableEq E]
    (π : Protocol 2 (ValComInput E) (ValComOutput E) NetQ NetR)
    (C : Finset (Fin 2)) (s₀ : ∀ κ, (π κ C).State)
    (sender : Fin 2) (v : E) (cfg : ComBindInstance E NetQ NetR AdvQ AdvR) (κ : ℕ) : Game :=
  Machine.closeEval
    (ProbOracleComp.sample (cfg.adv κ C).init >>= fun sA =>
      Prod.fst <$> (execMachine π cfg.adv κ C).runFrom
        (do
          cfg.body κ cfg.aux
          let out ← queryParty (1 - sender) .query
          return match out with
            | some (.opened v') => decide (v' ≠ v)
            | _ => false)
        (sA, s₀ κ))

/-- Active-state preservation for `fcomVal sender E`: starting from any `.active v phase`, every
state reachable by running any program `prog` against `execMachine (fcomVal sender E).toProtocol`
remains `.active v phase'` for the exact same committed value `v`, even under corrupt committer
`sender ∈ C`. -/
theorem execMachine_fcomVal_mem_support_active {E AdvQ AdvR α : Type}
    (sender : Fin 2) (v : E) (phase : CommitmentPhase)
    (A : ExecAdversary 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR) α)
    (sA : (A κ C).State) {a : α}
    {st₁ : (execMachine (fcomVal sender E).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fcomVal sender E).toProtocol A κ C).runFrom prog
        (sA, .active v phase))).support) :
    ∃ phase', st₁.2 = .active v phase' := by
  refine execMachine_invariant_of_mem_support_runFrom (fcomVal sender E).toProtocol A κ C
    (fun s₀ s₁ => ∀ ph, s₀ = .active v ph → ∃ ph', s₁ = .active v ph')
    (fun _ ph h => ⟨ph, h⟩)
    (fun h12 h23 ph h => let ⟨ph', h'⟩ := h12 ph h; h23 ph' h')
    (fun q₀ s r hr ph hs => ?_) prog (sA, .active v phase) hx phase rfl
  subst hs
  rcases q₀ with ⟨i, x⟩ | bq
  · dsimp only [IdealFunctionality.toProtocol, fcomVal, StateT.run] at hr
    rw [Machine.closeEval_sample, ProbComp.eval_pure] at hr
    have hrSnd : r.2 = (ValComState.stepInput sender i x (.active v ph)).2 :=
      congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp (by exact hr))
    rw [hrSnd]
    by_cases hi : i = sender <;> cases x <;>
      simp only [ValComState.stepInput, hi, ↓reduceIte] <;> exact ⟨_, rfl⟩
  · dsimp only [IdealFunctionality.toProtocol, fcomVal, StateT.run] at hr
    rw [Machine.closeEval_sample, ProbComp.eval_pure] at hr
    have hrSnd : r.2 = (ValComState.stepBackdoor bq (.active v ph)).2 :=
      congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp (by exact hr))
    rw [hrSnd]
    cases bq with
    | query => exact ⟨ph, rfl⟩
    | deliverCommit => exact ⟨{ ph with recDelivered := true }, rfl⟩
    | deliverOpen =>
      dsimp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen]
      split_ifs <;> exact ⟨_, rfl⟩

/-- Once value `v` is committed in `fcomVal sender E`, `comBindGame` evaluates to `PMF.pure false`
for every adversary, environment body, and corruption set `C` (honest-receiver binding when
`(1 - sender) ∉ C`, including `C = {sender}`; vacuous when `(1 - sender) ∈ C` because
`corruptRouter` blocks `queryParty (1 - sender) .query` with `none`). -/
theorem comBindGame_fcomVal_eq_pure_false {E AdvQ AdvR : Type} [DecidableEq E]
    (sender : Fin 2) (v : E) (phase : CommitmentPhase) (C : Finset (Fin 2))
    (cfg : ComBindInstance E CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR) (κ : ℕ) :
    comBindGame (fcomVal sender E).toProtocol C (fun _ => .active v phase) sender v cfg κ =
      PMF.pure false := by
  uc_norm [comBindGame]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sA _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨_, st₁⟩ hbody => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, st₂⟩ hpoll => ?_
  have ⟨ph₁, hact₁⟩ := execMachine_fcomVal_mem_support_active sender v phase cfg.adv κ C
    (cfg.body κ cfg.aux) sA hbody
  by_cases hrec : (1 - sender) ∈ C
  · uc_norm [execMachine_handle_inl_of_mem _ _ κ C hrec] at hpoll
    rw [PMF.mem_support_pure_iff] at hpoll
    rcases Prod.mk.inj hpoll with ⟨hout, _⟩
    rw [hout]
  · have hne : (1 - sender : Fin 2) ≠ sender := by fin_cases sender <;> decide
    dsimp only at hpoll
    rw [execMachine_handle_inl_of_notMem _ _ κ C hrec] at hpoll
    dsimp only [IdealFunctionality.toProtocol, fcomVal, StateT.run] at hpoll
    uc_norm at hpoll
    have hpollFst : out = (ValComState.stepInput sender (1 - sender) .query (.active v ph₁)).1 := by
      rw [← hact₁]
      exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp (by exact hpoll))
    rw [hpollFst]
    simp only [ValComState.stepInput, hne, ↓reduceIte, ValComState.receiverView]
    split_ifs <;> simp

/-- **Unconditional `0`-error post-commit binding of `fcomVal`:** over arbitrary
`{Resource : Type*}` and `Within`, no interaction starting from `.active v phase` causes
receiver `1 - sender` to observe an opening `v' ≠ v` (vacuous when `(1 - sender) ∈ C`, where
`corruptRouter` returns `none` on `queryParty (1 - sender) .query`). -/
theorem fcomVal_binding_succWithin {E AdvQ AdvR : Type} {Resource : Type*} [DecidableEq E]
    (sender : Fin 2) (v : E) (phase : CommitmentPhase) (C : Finset (Fin 2))
    (Within : ℕ → Resource →
      ComBindInstance E CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (comBindGame (fcomVal sender E).toProtocol C (fun _ => .active v phase) sender v)
      Within (fun _ _ => 0) :=
  fun κ _ cfg _ => by
    simp [comBindGame_fcomVal_eq_pure_false, Game.succProbability]

end Cslib.Crypto.Protocols.UC
