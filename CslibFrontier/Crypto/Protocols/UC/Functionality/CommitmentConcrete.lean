/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Pre-Open Hiding, Binding, and Sharpness Breaks for `fcomVal`

This module provides **original library infrastructure** (no cited theorem) establishing
resource-indexed concrete security characterizations (`Game.IndistinguishableWithin`,
`Game.SuccWithin`) and explicit query-bounded attack separations for the ideal two-party
commitment functionality `fcomVal`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment`), specialized in `Commitment.lean`
to bit commitment `fcom := fcomVal 0 Bool`:

* **Unconditional `0`-error pre-open hiding (`exec_fcomVal_comHidingEnv_eq`,
  `fcomVal_hiding_indistinguishableWithin`):** When committer `sender` is honest (`sender ∉ C`,
  covering both `C = ∅` and corrupted receiver `C = {1 - sender}`) and inputs are restricted to
  `ComHidingInput` (commit without `openCom`), executing `fcomVal sender E` on challenge value
  `v₀` vs `v₁` via `comHidingEnv` yields identical execution distributions for every adversary `A`
  and environment `Z`, giving error `0` over arbitrary `{Resource : Type*}` and `Within`.
* **Unconditional `0`-error post-commit binding (`execMachine_fcomVal_mem_support_active`,
  `comBindGame_fcomVal_eq_pure_false`, `fcomVal_binding_succWithin`):** Once `v` is recorded in an
  active state `.active v phase` of `fcomVal sender E`, every reachable state preserves
  `.active v _` even against a corrupted committer (`sender ∈ C`), so honest receiver
  `1 - sender` never observes `.opened v'` with `v' ≠ v` (`Game.SuccWithin` error `0` over
  arbitrary `{Resource}` and `Within`).
* **Sharpness separations (`leakyFcomVal`, `equivocalFcomVal`):** Revealing the committed value in
  the commitment receipt (`leakyFcomVal` on `CommitmentBackdoor.query`) yields a `2`-query
  environment `leakyComDistinguishEnv` achieving distinguishing advantage `1`
  (`advantage_leakyFcomVal_comHidingEnv_eq_one`), and permitting `.commit v'` to overwrite the
  committed value before opening (`equivocalFcomVal`) yields a `(1, 4)`-query witness
  `equivocalBindWitness` winning `comBindGame` with probability `1`
  (`succProbability_comBindGame_equivocalFcomVal_eq_one`); both compose directly with
  `Game.IndistinguishableWithin.not_of_lt` and `Game.SuccWithin.not_of_lt`.

## Scope and model conventions

All statements live in the static-corruption, pull-port UC execution model of
`CslibFrontier.Crypto.Protocols.UC.Execution`. The positive `0`-error bounds quantify over
arbitrary adversaries and environments without call-budget preconditions or running-time claims. The
query bounds `leakyComDistinguishEnv_isQueryBounded` and `equivocalBindWitness_isQueryBounded` are
statistical `OracleComp.IsQueryBounded` / `Machine.IsBounded` budgets charging `1` per oracle query
and private coin draw while leaving local computation unbounded (#6043, #11047).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComHidingInput`, `Cslib.Crypto.Protocols.UC.comHidingEnv`:
  no-`openCom` party-input interface and challenge-value environment compiler for `fcomVal`.
* `Cslib.Crypto.Protocols.UC.leakyFcomVal`, `Cslib.Crypto.Protocols.UC.leakyComDistinguishEnv`:
  value-leaking commitment variant and explicit `2`-query distinguisher.
* `Cslib.Crypto.Protocols.UC.ComBindInstance`, `Cslib.Crypto.Protocols.UC.comBindGame`:
  post-commit UC binding experiment against honest receiver `1 - sender`.
* `Cslib.Crypto.Protocols.UC.equivocalFcomVal`,
  `Cslib.Crypto.Protocols.UC.equivocalBindWitness`: pre-open value-overwriting commitment variant
  and explicit `(1, 4)`-query corrupted-committer attack witness.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fcomVal_comHidingEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fcomVal_hiding_indistinguishableWithin`: exact equality and
  unconditional `0`-error pre-open hiding of `fcomVal`.
* `Cslib.Crypto.Protocols.UC.execMachine_fcomVal_mem_support_active`,
  `Cslib.Crypto.Protocols.UC.comBindGame_fcomVal_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fcomVal_binding_succWithin`: active-value state invariant and
  unconditional `0`-error post-commit binding of `fcomVal`.
* `Cslib.Crypto.Protocols.UC.leakyComDistinguishEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_leakyFcomVal_comHidingEnv_eq_one`:
  `2`-query hiding separation against `leakyFcomVal`.
* `Cslib.Crypto.Protocols.UC.equivocalBindWitness_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_comBindGame_equivocalFcomVal_eq_one`:
  `(1, 4)`-query binding separation against `equivocalFcomVal`.

## References

* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001],
  Figure 2 ($\mathcal{F}_{\mathrm{com}}$) background; the concrete UC bounds and separations here
  are original library characterizations.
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
and `v₁`: either both are `.idle`, or both are `.committed` to their respective values with the
same receipt-delivery flag `recDel`. -/
private def ComHidingRel {E : Type} (v₀ v₁ : E) (s₀ s₁ : ValComState E) : Prop :=
  (s₀ = .idle ∧ s₁ = .idle) ∨
    ∃ recDel : Bool, s₀ = .committed v₀ recDel ∧ s₁ = .committed v₁ recDel

private theorem ComHidingRel.stepInput_of_ne {E : Type} {sender i : Fin 2} (hne : i ≠ sender)
    {v₀ v₁ : E} {s₀ s₁ : ValComState E} (h : ComHidingRel v₀ v₁ s₀ s₁) (x : ValComInput E) :
    (s₀.stepInput sender i x).1 = (s₁.stepInput sender i x).1 ∧
      ComHidingRel v₀ v₁ (s₀.stepInput sender i x).2 (s₁.stepInput sender i x).2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨recDel, rfl, rfl⟩
  · cases x <;>
      simp [ValComState.stepInput, hne, ValComState.receiverView, ComHidingRel]
  · cases x <;> cases recDel <;>
      simp [ValComState.stepInput, hne, ValComState.receiverView, ValComState.committed,
        ComHidingRel]

private theorem ComHidingRel.stepBackdoor {E : Type} {v₀ v₁ : E} {s₀ s₁ : ValComState E}
    (h : ComHidingRel v₀ v₁ s₀ s₁) (q : CommitmentBackdoor) :
    (s₀.stepBackdoor q).1 = (s₁.stepBackdoor q).1 ∧
      ComHidingRel v₀ v₁ (s₀.stepBackdoor q).2 (s₁.stepBackdoor q).2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨recDel, rfl, rfl⟩
  · cases q <;>
      simp [ValComState.stepBackdoor, ValComState.backdoorView, ValComState.applyDeliverCommit,
        ValComState.applyDeliverOpen, ComHidingRel]
  · cases q <;> cases recDel <;>
      simp [ValComState.stepBackdoor, ValComState.backdoorView, ValComState.applyDeliverCommit,
        ValComState.applyDeliverOpen, ValComState.committed, ComHidingRel]

private theorem corruptRouter_fcomVal_comHiding_net {E : Type} (sender : Fin 2)
    (v₀ v₁ : E) (κ : ℕ) (C : Finset (Fin 2)) (hsender : sender ∉ C) {α β : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E)))) α)
    (s₀ s₁ : ValComState E) (hs : ComHidingRel v₀ v₁ s₀ s₁)
    (f g : α × ValComState E → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a s₀' s₁', ComHidingRel v₀ v₁ s₀' s₁' → f (a, s₀') = g (a, s₁')) :
    ((corruptRouter C ((fcomVal sender E).toProtocol κ C)).runFrom (liftNet prog) s₀ >>= f) =
      ((corruptRouter C ((fcomVal sender E).toProtocol κ C)).runFrom (liftNet prog) s₁ >>= g) := by
  let Rnet := corruptRouter C ((fcomVal sender E).toProtocol κ C)
  have hsat : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
      (Sum.elim (fun (_ : Fin 2 × ValComInput E) => False) (fun _ => True)))
      (liftNet (Out := ValComOutput E) prog) := by
    induction prog using OracleComp.induction with
    | pure _ => exact .pure _
    | query_bind q _ ih =>
      simp only [PFunctor.FreeM.bind_eq_bind, liftNet, Machine.liftRightProgram,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
      rcases q with _ | _ <;> exact (OracleComp.QueriesSatisfy.query trivial).bind ih
  have hstepInl (i : Fin 2) (x : ValComInput E) (s : Rnet.State) :
      (Rnet.handle (.inr (.inl (i, x)))).run s = pure (if i ∈ C then
        (.inl (ValComState.stepInput sender i x s).1, (ValComState.stepInput sender i x s).2)
        else (.inl none, s)) :=
    ((fcomVal sender E).corruptRouter_handle_inr_run_pure κ C
      (onIn := fun i x s => s.stepInput sender i x) (onBack := ValComState.stepBackdoor)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (.inl (i, x)) s).trans
      (congrArg pure (routedPure_inl C (ValComState.stepInput sender) _ i x s))
  have hstepInr (bq : CommitmentBackdoor) (s : Rnet.State) :
      (Rnet.handle (.inr (.inr bq))).run s =
        pure (.inr (ValComState.stepBackdoor bq s).1, (ValComState.stepBackdoor bq s).2) :=
    (fcomVal sender E).corruptRouter_handle_inr_run_pure κ C
      (onIn := fun i x s => s.stepInput sender i x) (onBack := ValComState.stepBackdoor)
      (fun _ _ _ => rfl) (fun _ _ => rfl) (.inr bq) s
  refine Machine.runFrom_intertwine Rnet Rnet _ (ComHidingRel v₀ v₁) (liftNet prog) hsat
    s₀ s₁ hs f g hfg fun q s₀' s₁' _ _ hq hrel hk => ?_
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · exact absurd hq id
  · rw [hstepInl i x s₀', hstepInl i x s₁']
    uc_norm
    by_cases hi : i ∈ C
    · have hres := hrel.stepInput_of_ne (fun h : i = sender => hsender (h ▸ hi)) x
      simp only [hi, ↓reduceIte, hres.1]
      exact hk (.inl (s₁'.stepInput sender i x).1) _ _ hres.2
    · simp only [hi, ↓reduceIte]
      exact hk (.inl none) s₀' s₁' hrel
  · rw [hstepInr bq s₀', hstepInr bq s₁']
    uc_norm
    have hres := hrel.stepBackdoor bq
    simp only [hres.1]
    exact hk (.inr (s₁'.stepBackdoor bq).1) _ _ hres.2

/-- Exact distribution- and program-level hiding of `fcomVal sender E`: when `sender ∉ C` (allowing
`C = ∅` or corrupted receiver `C = {1 - sender}`), any pre-open environment `comHidingEnv v₀ Z` and
`comHidingEnv v₁ Z` produce identical executions against any adversary `A`. -/
theorem exec_fcomVal_comHidingEnv_eq {E : Type} (sender : Fin 2) (v₀ v₁ : E) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR)
    (C : Finset (Fin 2)) (hsender : sender ∉ C)
    (Z : Environment 2 ComHidingInput (ValComOutput E) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fcomVal sender E).toProtocol A C (comHidingEnv v₀ Z) κ z =
      exec (fcomVal sender E).toProtocol A C (comHidingEnv v₁ Z) κ z := by
  let qMap (v : E) : (q : (Fin 2 × ComHidingInput) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR)
        (execSpec 2 ComHidingInput (ValComOutput E) AdvQ AdvR q) := fun q =>
    Sum.casesOn q (fun p => ProbOracleComp.query (Sum.inl (p.1, p.2.casesOn (.commit v) .query)))
      fun a => ProbOracleComp.query (Sum.inr a)
  have hinit : (execMachine (fcomVal sender E).toProtocol A κ C).init =
      (fun sA => ((sA, .idle) : (execMachine (fcomVal sender E).toProtocol A κ C).State)) <$>
        (A κ C).init := by
    uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fcomVal, bind_pure_comp]
  uc_norm [exec, Machine.run, Machine.link, comHidingEnv, hinit]
  refine bind_congr fun (sA : (A κ C).State) => ?_
  rw [← Machine.closeProgram_map, ← Machine.closeProgram_map]
  refine congrArg Machine.closeProgram ?_
  simpa only [map_eq_pure_bind, qMap] using Machine.runFrom_interpret_intertwine
      (execMachine (fcomVal sender E).toProtocol A κ C)
      (execMachine (fcomVal sender E).toProtocol A κ C) (qMap v₀) (qMap v₁) (fun _ => True)
      (fun st₀ st₁ => st₀.1 = st₁.1 ∧ ComHidingRel v₀ v₁ st₀.2 st₁.2) (Z κ z)
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      ((sA, .idle) : (execMachine (fcomVal sender E).toProtocol A κ C).State)
      ((sA, .idle) : (execMachine (fcomVal sender E).toProtocol A κ C).State)
      ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
      fun q st₀ st₁ k₀ k₁ _ ⟨hA, hrel⟩ hk => by
        rcases q with ⟨i, inp⟩ | a <;> dsimp only [qMap]
        · by_cases hi : i ∈ C
          · uc_norm [execMachine_handle_inl_of_mem _ A κ C hi]; exact hk none _ _ ⟨hA, hrel⟩
          · uc_norm
            rw [execMachine_handle_inl_of_notMem _ A κ C hi,
              execMachine_handle_inl_of_notMem _ A κ C hi]
            dsimp only [IdealFunctionality.toProtocol, fcomVal, StateT.run]
            uc_norm; rw [hA]
            by_cases his : i = sender
            · subst his
              rcases hrel with ⟨h0, h1⟩ | ⟨recDel, h0, h1⟩ <;> rw [h0, h1]
              · cases inp <;> simp only [ValComState.stepInput, ↓reduceIte] <;>
                  exact hk none _ _ ⟨rfl, by simp [ComHidingRel]⟩
              · cases inp <;> cases recDel <;> simp only [ValComState.stepInput,
                    ValComState.committed, ↓reduceIte] <;>
                  exact hk none _ _ ⟨rfl, Or.inr ⟨_, rfl, rfl⟩⟩
            · cases inp <;> dsimp only
              · have hr := hrel.stepInput_of_ne his (.commit v₀)
                rw [show st₁.2.stepInput sender i (.commit v₁) =
                    st₁.2.stepInput sender i (.commit v₀) by simp [ValComState.stepInput, his],
                  hr.1]
                exact hk _ _ _ ⟨rfl, hr.2⟩
              · have hr := hrel.stepInput_of_ne his .query
                rw [show (st₀.2.stepInput sender i .query).1 = _ from hr.1]
                exact hk _ _ _ ⟨rfl, hr.2⟩
        · uc_norm
          rw [execMachine_handle_inr, execMachine_handle_inr]
          uc_norm; rw [hA]
          exact corruptRouter_fcomVal_comHiding_net sender v₀ v₁ κ C hsender
            (((A κ C).handle a).run st₁.1) st₀.2 st₁.2 hrel
            (fun p => k₀ (p.1.1, (p.1.2, p.2))) (fun p => k₁ (p.1.1, (p.1.2, p.2)))
            fun ⟨r, sA'⟩ s₀' s₁' hr => hk r (sA', s₀') (sA', s₁') ⟨rfl, hr⟩

/-- **Unconditional `0`-error pre-open hiding of `fcomVal`:** for any `sender ∉ C`, any
adversary `A`, and any resource predicate `Within`, `comHidingEnv v₀` and `comHidingEnv v₁` are
`Game.IndistinguishableWithin` with error `0`. -/
theorem fcomVal_hiding_indistinguishableWithin {E : Type} {Resource : Type*} (sender : Fin 2)
    (v₀ v₁ : E) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR)
    (C : Finset (Fin 2)) (hsender : sender ∉ C) (z : List Bool)
    (Within : ℕ → Resource →
      Environment 2 ComHidingInput (ValComOutput E) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fcomVal sender E).toProtocol A C (comHidingEnv v₀ Z) κ z).eval)
      (fun Z κ => (exec (fcomVal sender E).toProtocol A C (comHidingEnv v₁ Z) κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ _ Z _ => by
    dsimp only
    rw [exec_fcomVal_comHidingEnv_eq sender v₀ v₁ A C hsender Z κ z, Game.advantage_self]

/-! ### Unconditional post-commit binding of `fcomVal` -/

/-- An adversary and interactive environment body for the post-commit UC binding game. -/
structure ComBindInstance (E AdvQ AdvR : Type) : Type 1 where
  /-- Interactive UC adversary talking to the commitment functionality's routed network port. -/
  adv : ExecAdversary 2 (ValComInput E) (ValComOutput E)
    CommitmentBackdoor (Option (ValComOutput E)) AdvQ AdvR
  /-- Environment body interacting after commitment before receiver `1 - sender` polls `.query`. -/
  body : ℕ → List Bool →
    ProbOracleComp (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR) Unit
  /-- Auxiliary input string supplied to `body`. -/
  aux : List Bool

private def comBindProgram {E AdvQ AdvR : Type} [DecidableEq E] (sender : Fin 2)
    (κ : ℕ) (z : List Bool)
    (body : ℕ → List Bool →
      ProbOracleComp (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR) Unit)
    (v : E) :
    ProbOracleComp (execSpec 2 (ValComInput E) (ValComOutput E) AdvQ AdvR) Bool := do
  body κ z
  let out ← queryParty (1 - sender) .query
  return match out with
    | some (.opened v') => decide (v' ≠ v)
    | _ => false

/-- Post-commit UC binding game starting with commitment protocol `π` in state `s₀ κ`: runs
`cfg.body κ cfg.aux` against `cfg.adv`, then instructs receiver `1 - sender` to poll `.query`,
succeeding iff the receiver observes `some (.opened v')` for some `v' ≠ v`. -/
noncomputable def comBindGame {E AdvQ AdvR : Type} [DecidableEq E]
    (π : Protocol 2 (ValComInput E) (ValComOutput E) CommitmentBackdoor (Option (ValComOutput E)))
    (C : Finset (Fin 2)) (s₀ : ∀ κ, (π κ C).State)
    (sender : Fin 2) (v : E) (cfg : ComBindInstance E AdvQ AdvR) (κ : ℕ) : Game :=
  Machine.closeEval
    (ProbOracleComp.sample (cfg.adv κ C).init >>= fun sA =>
      Prod.fst <$> (execMachine π cfg.adv κ C).runFrom
        (comBindProgram sender κ cfg.aux cfg.body v) (sA, s₀ κ))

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
    by_cases hi : i = sender
    · cases x <;> simp only [ValComState.stepInput, hi, ↓reduceIte] <;> exact ⟨_, rfl⟩
    · cases x <;> simp only [ValComState.stepInput, hi, ↓reduceIte] <;> exact ⟨_, rfl⟩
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
for every adversary, environment body, and corruption set `C` (including `C = {sender}`). -/
theorem comBindGame_fcomVal_eq_pure_false {E AdvQ AdvR : Type} [DecidableEq E]
    (sender : Fin 2) (v : E) (phase : CommitmentPhase) (C : Finset (Fin 2))
    (cfg : ComBindInstance E AdvQ AdvR) (κ : ℕ) :
    comBindGame (fcomVal sender E).toProtocol C (fun _ => .active v phase) sender v cfg κ =
      PMF.pure false := by
  uc_norm [comBindGame]
  refine PMF.bind_eq_pure_of_forall_mem_support fun sA _ => ?_
  refine PMF.map_eq_pure_iff.mpr ?_
  rintro ⟨b', stFin⟩ hb
  uc_norm [comBindProgram] at hb
  rw [PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨⟨_, st₁⟩, hbody, htail⟩
  rw [PMF.mem_support_bind_iff] at htail
  rcases htail with ⟨⟨out, st₂⟩, hpoll, hret⟩
  have ⟨ph₁, hact₁⟩ := execMachine_fcomVal_mem_support_active sender v phase cfg.adv κ C
    (cfg.body κ cfg.aux) sA hbody
  rw [PMF.mem_support_pure_iff] at hret
  cases hret
  dsimp only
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
`{Resource : Type*}` and `Within`, no interaction starting from `.active v phase` causes honest
receiver `1 - sender` to observe an opening `v' ≠ v`. -/
theorem fcomVal_binding_succWithin {E AdvQ AdvR : Type} {Resource : Type*} [DecidableEq E]
    (sender : Fin 2) (v : E) (phase : CommitmentPhase) (C : Finset (Fin 2))
    (Within : ℕ → Resource → ComBindInstance E AdvQ AdvR → Prop) :
    Game.SuccWithin
      (comBindGame (fcomVal sender E).toProtocol C (fun _ => .active v phase) sender v)
      Within (fun _ _ => 0) :=
  fun κ _ cfg _ => by
    simp [comBindGame_fcomVal_eq_pure_false, Game.succProbability]

/-! ### Sharpness separations: `leakyFcomVal` and `equivocalFcomVal` -/

/-- Leaky commitment variant of `fcomVal sender E`: `CommitmentBackdoor.query` returns
`some (.opened v)` instead of `some .receipt` as soon as a commitment is recorded, breaking pre-open
hiding while preserving `deliverCommit`, `deliverOpen`, and party ports. -/
@[expose] def leakyFcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure (s.stepInput sender i x)
  onBackdoor q s := pure <| match q with
    | .query =>
      (match s with
        | .idle => none
        | .active v _ => some (.opened v), s)
    | _ => s.stepBackdoor q

/-- Explicit `2`-query distinguishing environment against `leakyFcomVal`: instructs `sender` to
commit, reads `CommitmentBackdoor.query` via `dummyAdversary`, and checks whether the leaked
opening matches `v₀`. -/
@[expose] def leakyComDistinguishEnv {E : Type} [DecidableEq E] (sender : Fin 2) (v₀ : E) :
    Environment 2 ComHidingInput (ValComOutput E)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  fun _ _ => do
    let _ ← queryParty sender .commit
    let r ← queryAdv (.inr .query)
    return match r with
      | .inr (some (.opened v)) => decide (v = v₀)
      | _ => false

/-- `leakyComDistinguishEnv` makes at most `2` oracle calls per execution. -/
theorem leakyComDistinguishEnv_isQueryBounded {E : Type} [DecidableEq E]
    (sender : Fin 2) (v₀ : E) (κ : ℕ) (z : List Bool) :
    (leakyComDistinguishEnv sender v₀ κ z).IsQueryBounded 2 := by
  have h1 : (queryParty (In := ComHidingInput) (Out := ValComOutput E)
      (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) sender .commit).IsQueryBounded
      1 :=
    OracleComp.IsCostBounded.query _
  have h2 : (queryAdv (n := 2) (In := ComHidingInput) (Out := ValComOutput E)
      (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) (.inr .query)).IsQueryBounded
      1 :=
    OracleComp.IsCostBounded.query _
  have htot : (leakyComDistinguishEnv sender v₀ κ z).IsQueryBounded (1 + (1 + 0)) :=
    h1.bind fun _ => h2.bind fun r =>
      match r with
      | .inr (some (.opened _)) => OracleComp.IsCostBounded.pure _ 0
      | _ => OracleComp.IsCostBounded.pure _ 0
  exact htot.mono (by decide)

private theorem eval_exec_leakyFcomVal_distinguish {E : Type} [DecidableEq E]
    (sender : Fin 2) (v₀ v : E) (C : Finset (Fin 2)) (hsender : sender ∉ C)
    (κ : ℕ) (z : List Bool) :
    (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
      (comHidingEnv v (leakyComDistinguishEnv sender v₀)) κ z).eval =
      PMF.pure (decide (v = v₀)) := by
  let s₁ : ValComState E := .committed v false
  have hstep1 :
      ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).handle
        (.inl (sender, .commit v))).run .idle = pure (none, s₁) := by
    rw [corruptRouter_handle_inl_of_notMem C _ hsender]
    uc_norm [IdealFunctionality.toProtocol, leakyFcomVal, StateT.run, ValComState.stepInput, s₁,
      ValComState.committed]
  have hstep2 :
      ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).handle (.inr (.inr .query))).run
        s₁ = pure (.inr (some (.opened v)), s₁) := by
    rw [corruptRouter_handle_inr_inr]
    uc_norm [IdealFunctionality.toProtocol, leakyFcomVal, StateT.run, s₁, ValComState.committed]
  have hinit : ((corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).init).eval =
      PMF.pure (.idle : (corruptRouter C ((leakyFcomVal sender E).toProtocol κ C)).State) := rfl
  have hprog : comHidingEnv v (leakyComDistinguishEnv sender v₀) κ z =
      (do let _ ← queryParty sender (ValComInput.commit v)
          let r ← queryAdv (.inr .query)
          pure (match r with | .inr (some (.opened v')) => decide (v' = v₀) | _ => false)) := by
    simp only [comHidingEnv, leakyComDistinguishEnv, queryParty, queryAdv,
      OracleComp.interpret_bind, OracleComp.interpret_pure]
    rfl
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval, hinit, hprog]
  uc_norm [hstep1, hstep2]

/-- **Sharp hiding separation against `leakyFcomVal`:** for any `v₀ ≠ v₁` and `sender ∉ C`, the
`2`-query distinguisher `leakyComDistinguishEnv sender v₀` achieves advantage `1` against
`leakyFcomVal sender E`, composing directly with `Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_leakyFcomVal_comHidingEnv_eq_one {E : Type} [DecidableEq E]
    (sender : Fin 2) {v₀ v₁ : E} (hv : v₀ ≠ v₁) (C : Finset (Fin 2)) (hsender : sender ∉ C)
    (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
        (comHidingEnv v₀ (leakyComDistinguishEnv sender v₀)) κ z).eval
      (exec (leakyFcomVal sender E).toProtocol (dummyAdversary 2 _ _) C
        (comHidingEnv v₁ (leakyComDistinguishEnv sender v₀)) κ z).eval = 1 := by
  rw [eval_exec_leakyFcomVal_distinguish sender v₀ v₀ C hsender κ z,
    eval_exec_leakyFcomVal_distinguish sender v₀ v₁ C hsender κ z]
  simp [Game.advantage, Game.succProbability, hv.symm]

/-- Equivocal commitment variant of `fcomVal sender E`: allows committer `sender` to overwrite the
recorded value `v` before `.openCom` is submitted (even after `deliverCommit`), breaking
post-commit binding while keeping opening, delivery, and receiver ports identical to `fcomVal`. -/
@[expose] def equivocalFcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure <|
    if i = sender then
      match x, s with
      | .commit v, .idle => (none, .committed v false)
      | .commit v, .active _ phase =>
        if !phase.opened then (none, .active v phase) else (none, s)
      | .openCom, s => (none, s.applyOpen)
      | _, _ => (none, s)
    else
      s.stepInput sender i x
  onBackdoor q s := pure (s.stepBackdoor q)

/-- Explicit `(1, 4)`-query corrupted-committer attack witness against `equivocalFcomVal`:
uses `dummyAdversary` (`1` call per activation) and overwrites the pre-open value to `v₁`, opens,
and delivers receipt and opening (`4` body calls). -/
@[expose] def equivocalBindWitness {E : Type} (sender : Fin 2) (v₁ : E) (aux : List Bool) :
    ComBindInstance E (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) where
  adv := dummyAdversary 2 _ _
  body := fun _ _ => do
    let _ ← queryAdv (.inl (sender, .commit v₁))
    let _ ← queryAdv (.inl (sender, .openCom))
    let _ ← queryAdv (.inr .deliverCommit)
    let _ ← queryAdv (.inr .deliverOpen)
    pure ()
  aux := aux

/-- `equivocalBindWitness` makes at most `1` call per adversary activation and `4` calls in its
environment body. -/
theorem equivocalBindWitness_isQueryBounded {E : Type} (sender : Fin 2) (v₁ : E)
    (aux : List Bool) (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    ((equivocalBindWitness sender v₁ aux).adv κ C).IsBounded 1 ∧
      ((equivocalBindWitness sender v₁ aux).body κ z).IsQueryBounded 4 := by
  refine ⟨Machine.isBounded_id _, ?_⟩
  have hq : ∀ q : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor,
      (queryAdv (n := 2) (In := ValComInput E) (Out := ValComOutput E)
        (AdvQ := RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
        (AdvR := RoutedNetR (ValComOutput E) (Option (ValComOutput E))) q).IsQueryBounded 1 :=
    fun q => OracleComp.IsCostBounded.query _
  refine ((hq _).bind fun _ => (hq _).bind fun _ => (hq _).bind fun _ =>
    (hq _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- **Sharp binding separation against `equivocalFcomVal`:** for any `v₀ ≠ v₁`, `recDel : Bool`,
and corrupted committer `sender ∈ C` with honest receiver `(1 - sender) ∉ C`, the `(1, 4)`-query
witness `equivocalBindWitness sender v₁ aux` succeeds in `comBindGame` with probability `1`,
composing directly with `Game.SuccWithin.not_of_lt`. -/
theorem succProbability_comBindGame_equivocalFcomVal_eq_one {E : Type} [DecidableEq E]
    (sender : Fin 2) {v₀ v₁ : E} (hv : v₀ ≠ v₁) (recDel : Bool)
    (C : Finset (Fin 2)) (hsender : sender ∈ C) (hrec : (1 - sender) ∉ C)
    (aux : List Bool) (κ : ℕ) :
    Game.succProbability
      (comBindGame (equivocalFcomVal sender E).toProtocol C (fun _ => .committed v₀ recDel)
        sender v₀ (equivocalBindWitness sender v₁ aux) κ) = 1 := by
  let F := equivocalFcomVal sender E
  let st (s : ValComState E) :
      (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).State := ((), s)
  let s₁ : ValComState E := .active v₁ { opened := false, recDelivered := recDel }
  let s₂ : ValComState E := .active v₁ { opened := true, recDelivered := recDel }
  let s₃ : ValComState E := .active v₁ { opened := true, recDelivered := true }
  let s₄ := ValComState.active v₁ { opened := true, recDelivered := true, openDelivered := true }
  have hnetInl (x : ValComInput E) {s s' : ValComState E}
      (hx : F.onInput sender x s = pure (none, s')) :
      Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).handle
          (.inr (.inl (sender, x)))).run (st s)) = PMF.pure (.inl none, st s') := by
    rw [execMachine_handle_inr]
    uc_norm [st, liftNet, queryNet, dummyAdversary, Machine.id, StateT.lift,
      corruptRouter_handle_inr_inl_of_mem C _ hsender, IdealFunctionality.toProtocol]
    dsimp only [StateT.run]
    rw [show F.onInput sender x s = pure (none, s') from hx]
    uc_norm
  have hnetInr (bq : CommitmentBackdoor) {s s' : ValComState E}
      (hq : F.onBackdoor bq s = pure (none, s')) :
      Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).handle
          (.inr (.inr bq))).run (st s)) = PMF.pure (.inr none, st s') := by
    rw [execMachine_handle_inr]
    uc_norm [st, liftNet, queryNet, dummyAdversary, Machine.id, StateT.lift,
      corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol]
    dsimp only [StateT.run]
    rw [show F.onBackdoor bq s = pure (none, s') from hq]
    uc_norm
  have hpoll : Machine.closeEval (((execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).handle
        (.inl (1 - sender, .query))).run (st s₄)) = PMF.pure (some (.opened v₁), st s₄) := by
    have hns : (1 - sender : Fin 2) ≠ sender := by fin_cases sender <;> decide
    rw [execMachine_handle_inl_of_notMem _ _ κ C hrec]
    dsimp only [st, IdealFunctionality.toProtocol, F, equivocalFcomVal, StateT.run]
    simp only [hns, s₄, ValComState.stepInput, ValComState.receiverView, ↓reduceIte]
    uc_norm
  have heval : comBindGame (equivocalFcomVal sender E).toProtocol C (fun _ => .committed v₀ recDel)
      sender v₀ (equivocalBindWitness sender v₁ aux) κ = PMF.pure true := by
    have h1 : F.onInput sender (.commit v₁) (.committed v₀ recDel) = pure (none, s₁) := by
      simp [F, equivocalFcomVal, s₁, ValComState.committed]
    have h2 : F.onInput sender .openCom s₁ = pure (none, s₂) := by
      simp [F, equivocalFcomVal, s₁, s₂, ValComState.applyOpen]
    have h3 : F.onBackdoor .deliverCommit s₂ = pure (none, s₃) := by cases recDel <;> rfl
    have h4 : F.onBackdoor .deliverOpen s₃ = pure (none, s₄) := by
      simp [F, equivocalFcomVal, s₃, s₄, ValComState.stepBackdoor, ValComState.applyDeliverOpen]
    dsimp only [F] at hnetInl hnetInr hpoll
    have hinitA : ((dummyAdversary 2 (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
        (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) κ C).init).eval =
        PMF.pure () := rfl
    uc_norm [comBindGame, comBindProgram, equivocalBindWitness, hinitA]
    change (Machine.closeEval (((execMachine (equivocalFcomVal sender E).toProtocol
        (dummyAdversary 2 _ _) κ C).handle (.inr (.inl (sender, .commit v₁)))).run
        (st (.committed v₀ recDel)))).bind _ = _
    uc_norm [st, hnetInl (.commit v₁) h1, hnetInl .openCom h2, hnetInr .deliverCommit h3,
      hnetInr .deliverOpen h4, hpoll]
    simp [hv.symm]
  simp [heval, Game.succProbability]

end Cslib.Crypto.Protocols.UC
