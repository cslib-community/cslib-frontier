/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Zero-Error Security and Minimal-Query Breaks for `fauth` and `fsmt`

This module is **original library infrastructure (no cited theorem)** giving concrete-security
characterizations (`Game.IndistinguishableWithin` and `Game.SuccWithin`) and minimal `q = 1` vs.
`q = 2` sharpness witnesses for the ideal authenticated channel `fauth` and secure message
transmission functionality `fsmt` of `CslibFrontier.Crypto.Protocols.UC.Functionality.Channel`, in
the static-corruption, call-bounded pull-port model of
`CslibFrontier.Crypto.Protocols.UC.Execution`.

* **Unconditional `0`-error confidentiality of `fsmt` (`exec_fsmt_mapSmtEnv_eq`,
  `fsmt_confidentiality_indistinguishableWithin`):** When both sender `0` and receiver `1` are
  honest (`0 ∉ C ∧ 1 ∉ C`), any domain-preserving sender message map `f` paired with a
  domain-valid left-inverse `g` on receiver `1` outputs (`mapSmtEnv f g Z`) leaves the execution
  distribution of `fsmt dom` identical for every adversary `A`, environment `Z`, security parameter
  `κ`, and auxiliary input `z`, yielding `0`-error `Game.IndistinguishableWithin` over arbitrary
  `{Resource : Type*}` and `Within`. Both `0 ∉ C` and `1 ∉ C` are tight: `0 ∈ C` corrupts sender
  inputs under `g`, while `1 ∈ C` lets `A` poll `f w` directly.
* **Shared-slot `0`-error authenticity / sender integrity (`fauth_authenticity_succWithin`,
  `fsmt_authenticity_succWithin`):** Wrapping any single-slot channel with `channelForgeMonitor`
  tracks words submitted on honest sender `0` and raises `forged` if receiver `1` ever outputs an
  unsubmitted word. Via one shared slot-preservation invariant (`channelForgeGame_eq_pure_false`),
  both `fauth dom` and `fsmt dom` achieve `0`-error `Game.SuccWithin` for every adversary `A` and
  environment predicate `Within` whenever both sender `0` and receiver `1` are honest
  (`0 ∉ C ∧ 1 ∉ C`).
* **Sharp `q = 1` vs. `q = 2` separations:**
  * *Confidentiality (`fauth` leak):* Any `1`-query environment against `fauth dom` at `C = ∅`
    cannot distinguish `mapAuthEnv f g Z` from `Z` (`advantage = 0`), whereas `2`-query
    `authLeakAttack` reads `AuthBackdoor.leak` and achieves advantage `1` whenever `dom κ w₀ = true`
    and `f w₀ ≠ w₀` (composing directly with `Game.IndistinguishableWithin.not_of_lt`).
  * *Authenticity (`spoofableAuth` injection):* Any `1`-query environment against `spoofableAuth`
    forges with probability `0`, whereas `2`-query `authSpoofAttack` injects `[true]` via
    `SpoofBackdoor.inject` and polls receiver `1` to win with probability `1` (composing directly
    with `Game.SuccWithin.not_of_lt`).

## Model and scope

The zero-error theorems quantify over arbitrary adversaries `A`, environments `Z`, `{Resource}`, and
`Within` with no call-budget or asymptotic `IsPPT` / `IsOraclePPT` assumptions. Query bounds on the
`1`- vs. `2`-query separations use `OracleComp.IsQueryBounded` (counting oracle queries while
leaving local computation unbounded, #6043).

## Main definitions

* `Cslib.Crypto.Protocols.UC.mapChannelQuery`, `Cslib.Crypto.Protocols.UC.mapChannelEnv`,
  `Cslib.Crypto.Protocols.UC.mapSmtEnv`, `Cslib.Crypto.Protocols.UC.mapAuthEnv`: shared query/env
  transforms and sender/receiver message transforms for `fsmt` and `fauth` environments.
* `Cslib.Crypto.Protocols.UC.ChannelForgeState`, `Cslib.Crypto.Protocols.UC.channelForgeMonitor`,
  `Cslib.Crypto.Protocols.UC.channelForgeGame`: instrumented authenticity/forgery monitor for
  `2`-party channel functionalities.
* `Cslib.Crypto.Protocols.UC.authLeakAttack`, `Cslib.Crypto.Protocols.UC.SpoofBackdoor`,
  `Cslib.Crypto.Protocols.UC.spoofableAuth`, `Cslib.Crypto.Protocols.UC.authSpoofAttack`:
  minimal `2`-query confidentiality and authenticity attack witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fsmt_mapSmtEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fsmt_confidentiality_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fauth_authenticity_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsmt_authenticity_succWithin`
* `Cslib.Crypto.Protocols.UC.exec_fauth_mapAuthEnv_within_one_eq`,
  `Cslib.Crypto.Protocols.UC.authLeakAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_authLeakAttack_eq_one`
* `Cslib.Crypto.Protocols.UC.succProbability_spoofableAuth_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.authSpoofAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_authSpoofAttack_eq_one`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background UC channel context
  ("Authenticated Communication" and "Secure Communication").
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

/-! ### Shared environment message transforms and `0`-error confidentiality of `fsmt` -/

/-- Rewrite queries issued to an ideal channel execution oracle by mapping honest sender `0` inputs
with `onSend0` and mapping honest receiver `1` outputs with `onRecv1`. -/
@[expose] def mapChannelQuery {In Out AdvQ AdvR : Type} (onSend0 : In → In)
    (onRecv1 : Option Out → Option Out) :
    (q : (Fin 2 × In) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 In Out AdvQ AdvR) (execSpec 2 In Out AdvQ AdvR q)
  | .inl (i, x) =>
    if i = 0 then ProbOracleComp.query (spec := execSpec 2 In Out AdvQ AdvR) (.inl (0, onSend0 x))
    else onRecv1 <$> ProbOracleComp.query (spec := execSpec 2 In Out AdvQ AdvR) (.inl (i, x))
  | .inr a => ProbOracleComp.query (spec := execSpec 2 In Out AdvQ AdvR) (.inr a)

/-- Lift `mapChannelQuery` over an entire UC channel environment `Z`. -/
@[expose] def mapChannelEnv {In Out AdvQ AdvR : Type} (onSend0 : In → In)
    (onRecv1 : Option Out → Option Out) (Z : Environment 2 In Out AdvQ AdvR) :
    Environment 2 In Out AdvQ AdvR :=
  fun κ z => OracleComp.interpret
    (OracleComp.sumHandler
      (fun q => OracleComp.query (spec := probOracleSpec (execSpec 2 _ _ _ _)) (.inl q))
      (mapChannelQuery onSend0 onRecv1))
    (Z κ z)

private theorem exec_mapChannelEnv_of_pure_init {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (onSend0 : In → In) (onRecv1 : Option (List Bool) → Option (List Bool))
    (A : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 In (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (sF₀ : F.State) (hFinit : F.init κ C = pure sF₀)
    (hstep : ∀ sA₀ : (A κ C).State,
      Prod.fst <$> (execMachine F.toProtocol A κ C).runFrom
        (mapChannelEnv onSend0 onRecv1 Z κ z) (sA₀, sF₀) =
      Prod.fst <$> (execMachine F.toProtocol A κ C).runFrom (Z κ z) (sA₀, sF₀)) :
    exec F.toProtocol A C (mapChannelEnv onSend0 onRecv1 Z) κ z =
      exec F.toProtocol A C Z κ z := by
  let M := execMachine F.toProtocol A κ C
  let gInit : (A κ C).State → M.State := fun sA => (sA, sF₀)
  have hinit : M.init = gInit <$> (A κ C).init := by
    dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, gInit]
    rw [hFinit, pure_bind, ← bind_pure_comp]
  dsimp only [exec, Machine.run, Machine.link]
  congr 1
  change (ProbOracleComp.sample M.init >>= fun s => Prod.fst <$> M.runFrom _ s) =
    (ProbOracleComp.sample M.init >>= fun s => Prod.fst <$> M.runFrom (Z κ z) s)
  rw [hinit, ProbOracleComp.sample_map]
  simp only [bind_map_left]
  exact bind_congr hstep

/-- Transform an `fsmt` environment by mapping sender `0`'s `.send w` inputs through `f` and
mapping receiver `1`'s `Option (List Bool)` outputs through `g`. -/
@[expose] def mapSmtEnv {AdvQ AdvR : Type} (f g : List Bool → List Bool)
    (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR) :
    Environment 2 SmtInput (List Bool) AdvQ AdvR :=
  mapChannelEnv (fun | .send w => .send (f w) | .recv => .recv) (Option.map g) Z

/-- Transform an `fauth` environment by mapping sender `0`'s `.send w` inputs through `f` and
mapping receiver `1`'s `Option (List Bool)` outputs through `g`. -/
@[expose] def mapAuthEnv {AdvQ AdvR : Type} (f g : List Bool → List Bool)
    (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  mapChannelEnv (fun | .send w => .send (f w) | .recv => .recv) (Option.map g) Z

private def mapSmtState (f : List Bool → List Bool) (s : SmtState) : SmtState :=
  { s with msg := s.msg.map f }

private def SmtInv (dom : ℕ → List Bool → Bool) (κ : ℕ) (s : SmtState) : Prop :=
  s.secParam = κ ∧ ∀ w, s.msg = some w → dom κ w = true

private theorem smt_onInput_0 (dom : ℕ → List Bool → Bool) (f : List Bool → List Bool)
    (κ : ℕ) (hdom : ∀ w, dom κ (f w) = dom κ w) (x : SmtInput) (s : SmtState)
    (hs : SmtInv dom κ s) :
    (SmtState.input dom 0 x s).1 = none ∧
      SmtState.input dom 0 (match x with | .send w => .send (f w) | .recv => .recv)
        (mapSmtState f s) = (none, mapSmtState f (SmtState.input dom 0 x s).2) ∧
      SmtInv dom κ (SmtState.input dom 0 x s).2 := by
  rcases hs with ⟨rfl, hmsg⟩
  cases x with
  | recv => exact ⟨rfl, by cases ha : s.armed && s.msg.isSome <;>
      simp [SmtState.input, mapSmtState, Option.isSome_map, ha],
    by cases ha : s.armed && s.msg.isSome <;> simpa [SmtState.input, SmtInv, ha] using hmsg⟩
  | send w =>
    refine ⟨rfl, ?_, ?_⟩
    · dsimp [SmtState.input, mapSmtState]
      by_cases h1 : (s.msg.isNone && dom s.secParam w) = true
      · by_cases ha : s.armed <;> simp [h1, hdom, Option.isNone_map, ha]
      · by_cases ha : s.armed && s.msg.isSome <;>
          simp [h1, hdom, Option.isNone_map, Option.isSome_map, ha]
    · simp only [SmtState.input, ↓reduceIte]
      by_cases hv : (s.msg.isNone && dom s.secParam w) = true
      · refine ⟨by by_cases ha : s.armed <;> simp [hv, ha], fun u hu => ?_⟩
        simp only [hv, ↓reduceIte] at hu
        split_ifs at hu <;> cases hu <;> exact (Bool.and_eq_true_iff.mp hv).2
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> exact ⟨rfl, hmsg⟩

private theorem smt_onInput_1 (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (κ : ℕ) (hinv : ∀ w, dom κ w = true → g (f w) = w) (x : SmtInput) (s : SmtState)
    (hs : SmtInv dom κ s) :
    SmtState.input dom 1 x (mapSmtState f s) =
        ((SmtState.input dom 1 x (mapSmtState f s)).1, mapSmtState f (SmtState.input dom 1 x s).2) ∧
      (SmtState.input dom 1 x s).1 = Option.map g (SmtState.input dom 1 x (mapSmtState f s)).1 ∧
      SmtInv dom κ (SmtState.input dom 1 x s).2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [SmtState.input, mapSmtState, h10]
  · simp only [SmtState.input, mapSmtState, h10, ↓reduceIte]
    by_cases hdel : s.delivered
    · cases hm : s.msg with
      | none => simp [hdel]
      | some w => simp [hdel, hinv w (hs.2 w hm)]
    · simp [hdel]
  · simp only [SmtState.input, h10, ↓reduceIte]; exact hs

private theorem smt_corruptRouter_liftNet {α β : Type} (dom : ℕ → List Bool → Bool)
    (f : List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 SmtInput SmtBackdoor)
      (RoutedNetR (List Bool) SmtStatus)) α)
    (s : SmtState) (hs : SmtInv dom κ s)
    (k₁ k₂ : α × SmtState → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ a s', SmtInv dom κ s' → k₁ (a, mapSmtState f s') = k₂ (a, s')) :
    ((corruptRouter C ((fsmt dom).toProtocol κ C)).runFrom (liftNet p) (mapSmtState f s) >>=
        k₁) =
      ((corruptRouter C ((fsmt dom).toProtocol κ C)).runFrom (liftNet p) s >>= k₂) := by
  let Rnet := corruptRouter C ((fsmt dom).toProtocol κ C)
  let Sub := { t : SmtState // SmtInv dom κ t }
  have hback (bq : SmtBackdoor) (t : SmtState) :
      SmtState.backdoor bq (mapSmtState f t) =
        ((SmtState.backdoor bq t).1, mapSmtState f (SmtState.backdoor bq t).2) ∧
      (SmtInv dom κ t → SmtInv dom κ (SmtState.backdoor bq t).2) := by
    cases bq <;> simp only [SmtState.backdoor, mapSmtState, Option.isSome_map, SmtInv]
    · exact ⟨trivial, id⟩
    · exact ⟨trivial, id⟩
    · by_cases hl : t.live <;> simp [hl]
  let Mnet : Machine OracleSpec.empty
      (netSpec (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus)) :=
    { State := Sub, init := pure ⟨s, hs⟩, handle := fun q => match q with
      | .inl _ => pure (.inl none)
      | .inr bq => fun t => pure (.inr (SmtState.backdoor bq t.val).1,
        ⟨(SmtState.backdoor bq t.val).2, (hback bq t.val).2 t.property⟩) }
  have hstep (fn : Sub → SmtState)
      (hfn : ∀ bq (t : Sub), SmtState.backdoor bq (fn t) = ((SmtState.backdoor bq t.val).1,
        fn ⟨(SmtState.backdoor bq t.val).2, (hback bq t.val).2 t.property⟩)) :
      Rnet.runFrom (liftNet p) (fn ⟨s, hs⟩) =
        Prod.map _root_.id fn <$> Mnet.runFrom p ⟨s, hs⟩ := by
    refine runFrom_liftNet_map_state Rnet Mnet fn (fun q t => ?_) p ⟨s, hs⟩
    rcases q with ⟨i, x⟩ | bq
    · have hi : i ∉ C := by fin_cases i <;> assumption
      uc_norm [Rnet, corruptRouter_handle_inr_inl_of_notMem _ _ hi, Mnet]
    · erw [corruptRouter_handle_inr_inr, StateT.run_map]
      dsimp only [Rnet, corruptRouter, IdealFunctionality.toProtocol, fsmt, Mnet, StateT.run]
      simp only [ProbOracleComp.sample_pure, map_pure, Prod.map_apply, id_eq, hfn bq t]
  rw [hstep (fun t => mapSmtState f t.val) (fun bq t => (hback bq t.val).1),
    hstep Subtype.val (fun _ _ => rfl)]
  uc_norm
  exact bind_congr fun ⟨a, t⟩ => hk a t.val t.property

private theorem exec_fsmt_runFrom_step {AdvQ AdvR : Type} (dom : ℕ → List Bool → Bool)
    (f g : List Bool → List Bool)
    (A : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C) (κ : ℕ)
    (hdom : ∀ w, dom κ (f w) = dom κ w) (hinv : ∀ w, dom κ w = true → g (f w) = w)
    (q : (Fin 2 × SmtInput) ⊕ AdvQ)
    (st₁ st₂ : (execMachine (fsmt dom).toProtocol A κ C).State)
    (k₁ k₂ : execSpec 2 SmtInput (List Bool) AdvQ AdvR q ×
      (execMachine (fsmt dom).toProtocol A κ C).State → ProbOracleComp OracleSpec.empty (Bool ×
      (execMachine (fsmt dom).toProtocol A κ C).State))
    (hrel : st₁.1 = st₂.1 ∧ st₁.2 = mapSmtState f st₂.2 ∧ SmtInv dom κ st₂.2)
    (hcont : ∀ r (s₁'' s₂'' : (execMachine (fsmt dom).toProtocol A κ C).State),
      (s₁''.1 = s₂''.1 ∧ s₁''.2 = mapSmtState f s₂''.2 ∧ SmtInv dom κ s₂''.2) →
      k₁ (r, s₁'') = k₂ (r, s₂'')) :
    (Machine.runFrom (execMachine (fsmt dom).toProtocol A κ C)
      (mapChannelQuery (fun | .send w => .send (f w) | .recv => .recv) (Option.map g) q) st₁ >>=
        k₁) =
      ((execMachine (fsmt dom).toProtocol A κ C).runFrom (ProbOracleComp.query q) st₂ >>= k₂) := by
  rcases st₂ with ⟨sA₂, sF₂⟩
  rcases hrel with ⟨hA, hF, hs⟩
  rw [show st₁ = (sA₂, mapSmtState f sF₂) from Prod.ext hA hF]
  have hIn (i : Fin 2) (hi : i ∉ C) (x : SmtInput) (sF : SmtState) :
      ((execMachine (fsmt dom).toProtocol A κ C).handle (.inl (i, x))).run (sA₂, sF) =
        pure ((SmtState.input dom i x sF).1, (sA₂, (SmtState.input dom i x sF).2)) := by
    rw [execMachine_handle_inl_of_notMem (fsmt dom).toProtocol A κ C hi x (sA₂, sF)]
    uc_norm [IdealFunctionality.toProtocol, fsmt, StateT.run]
  rcases q with ⟨i, x⟩ | a
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · obtain ⟨h0out, h0eq, hs'⟩ := smt_onInput_0 dom f κ hdom x sF₂ hs
      simp only [mapChannelQuery, ↓reduceIte]
      erw [Machine.runFrom_query, Machine.runFrom_query,
        hIn 0 h0 _ (mapSmtState f sF₂), hIn 0 h0 x sF₂, h0eq, h0out]
      uc_norm
      exact hcont _ _ _ ⟨rfl, rfl, hs'⟩
    · obtain ⟨h1eq, h1out, hs'⟩ := smt_onInput_1 dom f g κ hinv x sF₂ hs
      simp only [mapChannelQuery, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      erw [Machine.runFrom_map, Machine.runFrom_query, Machine.runFrom_query,
        hIn 1 h1 x (mapSmtState f sF₂), hIn 1 h1 x sF₂, h1eq, h1out]
      uc_norm
      exact hcont _ _ _ ⟨rfl, rfl, hs'⟩
  · dsimp only [mapChannelQuery]
    erw [Machine.runFrom_query, Machine.runFrom_query, execMachine_handle_inr,
      execMachine_handle_inr, bind_map_left, bind_map_left]
    exact smt_corruptRouter_liftNet dom f κ C h0 h1 (((A κ C).handle a).run sA₂) sF₂ hs _ _
      fun ⟨r, sA'⟩ sF' hs' => hcont _ _ _ ⟨rfl, rfl, hs'⟩

/-- When both sender `0` and receiver `1` are honest (`0 ∉ C ∧ 1 ∉ C`), any domain-preserving
sender map `f` paired with a domain-valid left-inverse `g` on receiver `1` leaves `fsmt`'s UC
execution distribution unchanged for every adversary `A`, environment `Z`, security parameter `κ`,
and auxiliary input `z`. -/
theorem exec_fsmt_mapSmtEnv_eq {AdvQ AdvR : Type} (dom : ℕ → List Bool → Bool)
    (f g : List Bool → List Bool)
    (A : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hdom : ∀ w, dom κ (f w) = dom κ w)
    (hinv : ∀ w, dom κ w = true → g (f w) = w) :
    exec (fsmt dom).toProtocol A C (mapSmtEnv f g Z) κ z =
      exec (fsmt dom).toProtocol A C Z κ z := by
  refine exec_mapChannelEnv_of_pure_init (fsmt dom)
    (fun | .send w => .send (f w) | .recv => .recv) (Option.map g) A C Z κ z
    { secParam := κ } rfl fun sA₀ => ?_
  let M := execMachine (fsmt dom).toProtocol A κ C
  have hinter := Machine.runFrom_interpret_intertwine M M
    (mapChannelQuery (fun | .send w => .send (f w) | .recv => .recv) (Option.map g))
    ProbOracleComp.query (fun _ => True)
    (fun st₁ st₂ => st₁.1 = st₂.1 ∧ st₁.2 = mapSmtState f st₂.2 ∧ SmtInv dom κ st₂.2)
    (Z κ z) (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (sA₀, { secParam := κ }) (sA₀, { secParam := κ }) ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
    pure (fun p => pure (p.1, (p.2.1, mapSmtState f p.2.2)))
    (fun _ _ _ ⟨hA, hF, _⟩ => congrArg pure (Prod.ext rfl (Prod.ext hA hF)))
    fun q st₁ st₂ k₁ k₂ _ => exec_fsmt_runFrom_step dom f g A C h0 h1 κ hdom hinv q st₁ st₂ k₁ k₂
  rw [show OracleComp.sumHandler (fun k => OracleComp.query
      (spec := probOracleSpec (execSpec 2 SmtInput (List Bool) AdvQ AdvR)) (.inl k))
      ProbOracleComp.query = OracleComp.query from funext fun q => by cases q <;> rfl,
    OracleComp.interpret_query_eq_self] at hinter
  simp only [bind_pure, bind_pure_comp] at hinter
  erw [hinter]
  uc_norm

/-- Unconditional `0`-error confidentiality of `fsmt` against arbitrary environments, adversaries,
and `{Resource}` predicates when both `0 ∉ C` and `1 ∉ C`. -/
theorem fsmt_confidentiality_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (A : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Within : ℕ → Resource → Environment 2 SmtInput (List Bool) AdvQ AdvR → Prop)
    (z : List Bool)
    (hdom : ∀ κ w, dom κ (f w) = dom κ w)
    (hinv : ∀ κ w, dom κ w = true → g (f w) = w) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fsmt dom).toProtocol A C (mapSmtEnv f g Z) κ z).eval)
      (fun Z κ => (exec (fsmt dom).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only
  rw [exec_fsmt_mapSmtEnv_eq dom f g A C h0 h1 Z κ z (hdom κ) (hinv κ)]
  exact (Game.advantage_self _).le

/-! ### Shared single-slot forge monitor and `0`-error authenticity for `fauth` and `fsmt` -/

/-- State of `channelForgeMonitor`: wraps the underlying execution machine's state together with the
list of words submitted by honest sender `0` and a latched forgery flag. -/
structure ChannelForgeState (S : Type) : Type where
  /-- Wrapped machine state. -/
  mach : S
  /-- Over-approximated list of `isSend` words submitted on party `0` so far (recorded regardless of
  `dom κ`, `0 ∈ C`, or whether a word is already in the slot). -/
  sent : List (List Bool) := []
  /-- Whether receiver `1` ever output a word not in `sent`. -/
  forged : Bool := false

/-- Instrument an execution machine `M` on `execSpec 2 In (List Bool) AdvQ AdvR` to record sender
`0` submissions (`isSend`) and latch `forged := true` whenever receiver `1` outputs an unsubmitted
word. Here `sent` over-approximates by recording every `isSend` word submitted to party `0` (even
when `dom κ w = false`, `0 ∈ C`, or the slot is already populated). -/
@[expose] def channelForgeMonitor {In AdvQ AdvR : Type}
    (M : Machine OracleSpec.empty (execSpec 2 In (List Bool) AdvQ AdvR))
    (isSend : In → Option (List Bool)) :
    Machine OracleSpec.empty (execSpec 2 In (List Bool) AdvQ AdvR) where
  State := ChannelForgeState M.State
  init := do
    let s ← M.init
    return { mach := s }
  handle
    | .inl (i, x) => StateT.mk fun st => do
      let sent' :=
        if i = 0 then match isSend x with | some w => w :: st.sent | none => st.sent
        else st.sent
      let (out, mach') ← (M.handle (.inl (i, x))).run st.mach
      let forged' := st.forged ||
        (i == 1 && match out with | some w => !(w ∈ sent') | none => false)
      return (out, { mach := mach', sent := sent', forged := forged' })
    | .inr a => StateT.mk fun st => do
      let (r, mach') ← (M.handle (.inr a)).run st.mach
      return (r, { st with mach := mach' })

/-- Authenticity / forgery game for `channelForgeMonitor` around `F.toProtocol` against adversary
`A`, corruption set `C`, and environment `Z`. -/
@[expose] noncomputable def channelForgeGame {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (isSend : In → Option (List Bool))
    (A : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 In (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) : Game :=
  let M := channelForgeMonitor (execMachine F.toProtocol A κ C) isSend
  (M.init.eval.bind fun st₀ =>
    closeEval (M.runFrom (Z κ z) st₀)).map fun (_, st) => st.forged

private theorem corruptRouter_slot_invariant {In BackQ BackR α : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (slotMsg : F.State → Option (List Bool)) (κ : ℕ) (C : Finset (Fin 2)) (h0 : 0 ∉ C)
    (hIn1 : ∀ x s r, r ∈ ((F.onInput 1 x).run s).eval.support →
      (∀ w, r.1 = some w → slotMsg s = some w) ∧ (∀ w, slotMsg r.2 = some w → slotMsg s = some w))
    (hBack : ∀ bq s r, r ∈ ((F.onBackdoor bq).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → slotMsg s = some w)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In BackQ) (RoutedNetR (List Bool) BackR)) α)
    (s : F.State) {x : α × F.State}
    (hx : x ∈ (closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (liftNet prog) s)).support) :
    ∀ w, slotMsg x.2 = some w → slotMsg s = some w := by
  erw [closeEval_runFrom_liftNet] at hx
  refine ProbOracleComp.runWith_invariant
    (fun q t => closeEval (((corruptRouter C (F.toProtocol κ C)).handle (.inr q)).run t))
    (fun t => ∀ w, slotMsg t = some w → slotMsg s = some w) (fun q t ht a s' hy => ?_)
    prog s (fun _ hw => hw) x.1 x.2 hx
  rcases q with ⟨i, inp⟩ | bq
  · by_cases hi : i ∈ C
    · erw [corruptRouter_handle_inr_inl_of_mem _ _ hi, StateT.run_map, closeEval_map] at hy
      supp_cases hy with ⟨r, hr, -, rfl⟩
      obtain rfl : i = 1 := by fin_cases i <;> [exact False.elim (h0 hi); rfl]
      erw [closeEval_sample] at hr
      exact fun w hw => ht w ((hIn1 inp t r hr).2 w hw)
    · supp_cases hy [corruptRouter_handle_inr_inl_of_notMem _ _ hi, StateT.run_pure, closeEval_pure]
      exact ht
  · erw [corruptRouter_handle_inr_inr, StateT.run_map, closeEval_map] at hy
    supp_cases hy with ⟨r, hr, -, rfl⟩
    erw [closeEval_sample] at hr
    exact fun w hw => ht w (hBack bq t r hr w hw)

private theorem channelForgeMonitor_step_inv {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (isSend : In → Option (List Bool)) (slotMsg : F.State → Option (List Bool))
    (A : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (hIn0 : ∀ x s r, r ∈ ((F.onInput 0 x).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → isSend x = some w ∨ slotMsg s = some w)
    (hIn1 : ∀ x s r, r ∈ ((F.onInput 1 x).run s).eval.support →
      (∀ w, r.1 = some w → slotMsg s = some w) ∧ (∀ w, slotMsg r.2 = some w → slotMsg s = some w))
    (hBack : ∀ bq s r, r ∈ ((F.onBackdoor bq).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → slotMsg s = some w)
    (q : (Fin 2 × In) ⊕ AdvQ)
    (st : ChannelForgeState (execMachine F.toProtocol A κ C).State)
    (y : execSpec 2 In (List Bool) AdvQ AdvR q ×
      ChannelForgeState (execMachine F.toProtocol A κ C).State)
    (hy : y ∈ (closeEval
      (((channelForgeMonitor (execMachine F.toProtocol A κ C) isSend).handle q).run st)).support)
    (hforged : st.forged = false) (hsent : ∀ w, slotMsg st.mach.2 = some w → w ∈ st.sent) :
    y.2.forged = false ∧ ∀ w, slotMsg y.2.mach.2 = some w → w ∈ y.2.sent := by
  rcases q with ⟨i, x⟩ | a <;>
    (supp_cases hy [channelForgeMonitor, StateT.run_mk, closeEval_bind, closeEval_pure] with
      ⟨⟨r, mach'⟩, hmach', hpair⟩
     cases hpair)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · erw [execMachine_handle_inl_of_notMem F.toProtocol A κ C h0, closeEval_map] at hmach'
      supp_cases hmach' with ⟨res, hr, hmk⟩
      cases hmk
      erw [closeEval_sample] at hr
      refine ⟨by cases isSend x <;> simp [hforged], fun w hw => ?_⟩
      rcases hIn0 x st.mach.2 res hr w hw with hsend | hold
      · simp [hsend]
      · cases isSend x <;> [exact hsent w hold; exact List.mem_cons_of_mem _ (hsent w hold)]
    · erw [execMachine_handle_inl_of_notMem F.toProtocol A κ C h1, closeEval_map] at hmach'
      supp_cases hmach' with ⟨res, hr, hmk⟩
      cases hmk
      erw [closeEval_sample] at hr
      obtain ⟨h1a, h1b⟩ := hIn1 x st.mach.2 res hr
      exact ⟨by cases hout : res.1 <;> [simp [hforged]; simp [hforged, hsent _ (h1a _ hout)]],
        fun w hw => hsent w (h1b w hw)⟩
  · erw [execMachine_handle_inr, closeEval_map] at hmach'
    supp_cases hmach' with ⟨⟨⟨_, _⟩, sF'⟩, hz, hmk⟩
    cases hmk
    exact ⟨hforged, fun w hw => hsent w (corruptRouter_slot_invariant F slotMsg κ C h0 hIn1 hBack _
      st.mach.2 hz w hw)⟩

/-- Shared single-slot invariant theorem: any `2`-party functionality whose initial slot is empty
and whose honest sender `0` input, honest receiver `1` output/state, and backdoor steps respect
`slotMsg` achieves `channelForgeGame = PMF.pure false` whenever `0 ∉ C ∧ 1 ∉ C`. -/
theorem channelForgeGame_eq_pure_false {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (isSend : In → Option (List Bool)) (slotMsg : F.State → Option (List Bool))
    (A : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Z : Environment 2 In (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hinit : ∀ s, s ∈ (F.init κ C).eval.support → slotMsg s = none)
    (hIn0 : ∀ x s r, r ∈ ((F.onInput 0 x).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → isSend x = some w ∨ slotMsg s = some w)
    (hIn1 : ∀ x s r, r ∈ ((F.onInput 1 x).run s).eval.support →
      (∀ w, r.1 = some w → slotMsg s = some w) ∧ (∀ w, slotMsg r.2 = some w → slotMsg s = some w))
    (hBack : ∀ bq s r, r ∈ ((F.onBackdoor bq).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → slotMsg s = some w) :
    channelForgeGame F isSend A C Z κ z = PMF.pure false := by
  let M := channelForgeMonitor (execMachine F.toProtocol A κ C) isSend
  let Inv : M.State → Prop := fun st =>
    st.forged = false ∧ ∀ w, slotMsg st.mach.2 = some w → w ∈ st.sent
  refine PMF.map_eq_pure_iff.mpr fun ⟨res, st₁⟩ hx => ?_
  supp_cases hx [channelForgeGame] with ⟨st₀, hst₀, hrun⟩
  supp_cases hst₀ [M, channelForgeMonitor, ProbComp.eval_bind, ProbComp.eval_pure] with
    ⟨mach₀, hmach₀, rfl⟩
  refine (Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True)
    (fun st₁ st₂ => Inv st₁ → Inv st₂) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    { mach := mach₀ } hrun (fun q st y _ hy hst => channelForgeMonitor_step_inv F isSend slotMsg A
      κ C h0 h1 hIn0 hIn1 hBack q st y hy hst.1 hst.2)
    ⟨rfl, fun w hw => absurd hw (by simp [hinit _ (mem_support_execMachine_init hmach₀).2])⟩).1

/-- Unconditional `0`-error authenticity / sender-integrity of `fauth` when sender `0 ∉ C` and
receiver `1 ∉ C`. -/
theorem fauth_authenticity_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (dom : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Within : ℕ → Resource → Environment 2 AuthInput (List Bool) AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin
      (fun Z κ =>
        channelForgeGame (fauth dom) (fun | .send w => some w | .recv => none) A C Z κ z)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  refine (Game.succProbability_eq_zero_iff.mpr ?_).le
  refine channelForgeGame_eq_pure_false (fauth dom) _ (fun s => s.slot.msg) A C h0 h1 Z κ z
    (fun s hs => by supp_cases hs [fauth]; rfl) ?_ ?_ ?_
  · intro x s r hr w hw
    supp_cases hr [fauth, StateT.run]
    rcases (AuthState.input_facts dom 0 x s).2.2.2 w hw with hold | ⟨_, hx, _⟩
    · exact Or.inr hold
    · exact Or.inl (by subst hx; rfl)
  · intro x s r hr
    supp_cases hr [fauth, StateT.run]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · cases x with
      | send _ => cases hw
      | recv =>
        exact congrArg AuthSlot.msg (AuthSlot.eq_of_read (by simpa [AuthState.input] using hw))
    · rwa [(AuthState.input_facts dom 1 x s).2.2.1 (by decide)] at hw
  · intro bq s r hr w hw
    supp_cases hr [fauth, StateT.run]
    cases bq with
    | leak => exact hw
    | release => simpa [AuthState.backdoor, AuthSlot.release_msg] using hw

private theorem fsmt_in0_inv (dom : ℕ → List Bool → Bool) (x : SmtInput) (s : SmtState)
    (r : Option (List Bool) × SmtState) (hr : r ∈ (((fsmt dom).onInput 0 x).run s).eval.support)
    (w : List Bool) (hw : r.2.msg = some w) :
    (fun | .send m => some m | .recv => none) x = some w ∨ s.msg = some w := by
  supp_cases hr [fsmt, SmtState.input, StateT.run]
  cases x with
  | recv => split_ifs at hw <;> exact Or.inr hw
  | send m =>
    by_cases hv : (s.msg.isNone && dom s.secParam m) = true
    · simp only [hv, ↓reduceIte] at hw
      split_ifs at hw <;> cases hw <;> exact Or.inl rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hw
      split_ifs at hw <;> exact Or.inr hw

/-- Unconditional `0`-error authenticity / sender-integrity of `fsmt` when sender `0 ∉ C` and
receiver `1 ∉ C`. -/
theorem fsmt_authenticity_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (dom : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Within : ℕ → Resource → Environment 2 SmtInput (List Bool) AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin
      (fun Z κ =>
        channelForgeGame (fsmt dom) (fun | .send m => some m | .recv => none) A C Z κ z)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  refine (Game.succProbability_eq_zero_iff.mpr ?_).le
  refine channelForgeGame_eq_pure_false (fsmt dom) _ (fun s => s.msg) A C h0 h1 Z κ z
    (fun s hs => by supp_cases hs [fsmt]; rfl) (fsmt_in0_inv dom) ?_ ?_
  · intro x s r hr
    supp_cases hr [fsmt, SmtState.input, StateT.run]
    refine ⟨fun w hw => ?_, fun _ hw => by simpa [show (1 : Fin 2) ≠ 0 by decide] using hw⟩
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hw
    by_cases hdel : s.delivered <;> simp_all
  · intro bq s r hr w hw
    supp_cases hr [fsmt, SmtState.backdoor, StateT.run]
    cases bq with
    | deliver =>
      dsimp only [SmtState.backdoor] at hw
      by_cases hl : s.live <;> simpa [hl] using hw
    | _ => exact hw

/-! ### Sharp `q = 1` vs. `q = 2` confidentiality and authenticity separations -/

private theorem fauth_mapChannelQuery_step {AdvQ AdvR : Type}
    (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (A : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) (sA₀ : (A κ C).State)
    (q : (Fin 2 × AuthInput) ⊕ AdvQ)
    (cont : execSpec 2 AuthInput (List Bool) AdvQ AdvR q →
      ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) Bool)
    (hrem : ∀ a, (cont a).IsQueryBounded 0) :
    let M := execMachine (fauth dom).toProtocol A κ C
    let s₀ : M.State := (sA₀, { secParam := κ })
    Prod.fst <$> M.runFrom
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => OracleComp.query (spec := probOracleSpec (execSpec 2 _ _ _ _)) (.inl k))
          (mapChannelQuery
            (fun x : AuthInput => match x with | .send w => .send (f w) | .recv => .recv)
            (Option.map g)))
        (ProbOracleComp.query q >>= cont)) s₀ =
      Prod.fst <$> M.runFrom (ProbOracleComp.query q >>= cont) s₀ := by
  intro M s₀
  have hzero {α : Type} (p : ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) α)
      (hp : p.IsQueryBounded 0) :
      OracleComp.interpret (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec (execSpec 2 _ _ _ _)) (.inl k))
        (mapChannelQuery (fun | .send w => .send (f w) | .recv => .recv) (Option.map g)))
        p = p :=
    (OracleComp.QueriesSatisfy.interpret_congr hp.queriesSatisfy_false fun q hq => by
      cases q <;> simp_all [OracleComp.sumHandler]).trans (OracleComp.interpret_query_eq_self p)
  have hfst {α : Type} (p : ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) α)
      (hp : p.IsQueryBounded 0) (s₁ s₂ : M.State) :
      Prod.fst <$> M.runFrom p s₁ = Prod.fst <$> M.runFrom p s₂ := by
    simpa only [bind_pure_comp] using Machine.runFrom_intertwine M M (fun _ => False)
      (fun _ _ => True) p hp.queriesSatisfy_false s₁ s₂ trivial (fun x => pure x.1)
      (fun x => pure x.1) (fun _ _ _ _ => rfl) fun _ _ _ _ _ hq => hq.elim
  erw [OracleComp.interpret_bind, OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  rcases q with ⟨i, x⟩ | a
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · simp only [mapChannelQuery, ↓reduceIte]
      uc_norm
      by_cases h0 : (0 : Fin 2) ∈ C
      · rw [execMachine_handle_inl_of_mem (fauth dom).toProtocol A κ C h0,
          execMachine_handle_inl_of_mem (fauth dom).toProtocol A κ C h0]
        uc_norm [StateT.run_pure, hzero _ (hrem none)]
      · erw [execMachine_handle_inl_of_notMem (fauth dom).toProtocol A κ C h0 _ s₀,
          execMachine_handle_inl_of_notMem (fauth dom).toProtocol A κ C h0 x s₀]
        cases x
        · uc_norm [IdealFunctionality.toProtocol, fauth, AuthState.input, StateT.run,
            show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hzero _ (hrem none)]
          exact hfst (cont none) (hrem none) _ _
        · uc_norm [IdealFunctionality.toProtocol, fauth, AuthState.input, StateT.run,
            show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, hzero _ (hrem none)]
    · simp only [mapChannelQuery, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      uc_norm
      by_cases h1 : (1 : Fin 2) ∈ C
      · rw [execMachine_handle_inl_of_mem (fauth dom).toProtocol A κ C h1]
        uc_norm [StateT.run_pure, Option.map_none, hzero _ (hrem none)]
      · erw [execMachine_handle_inl_of_notMem (fauth dom).toProtocol A κ C h1 x s₀]
        cases x <;>
          uc_norm [IdealFunctionality.toProtocol, fauth, AuthState.input, AuthSlot.read,
            StateT.run, s₀, Bool.false_eq_true, ↓reduceIte, Option.map_none, hzero _ (hrem none)]
  · dsimp only [mapChannelQuery]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, map_bind, map_bind]
    exact bind_congr fun ⟨r, st'⟩ => by rw [hzero (cont r) (hrem r)]

private theorem exec_fauth_mapAuthEnv_aux {AdvQ AdvR : Type}
    (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (A : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) (sA₀ : (A κ C).State)
    (prog : ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) Bool)
    {r : ℕ} (hr : r ≤ 1) (hq : prog.IsQueryBounded r) :
    let M := execMachine (fauth dom).toProtocol A κ C
    let s₀ : M.State := (sA₀, { secParam := κ })
    Prod.fst <$> M.runFrom (mapChannelEnv
      (fun x : AuthInput => match x with | .send w => .send (f w) | .recv => .recv)
      (Option.map g) (fun _ _ => prog) κ []) s₀ =
      Prod.fst <$> M.runFrom prog s₀ := by
  intro M s₀
  induction hq with
  | pure b _ => rfl
  | liftBind q cont rem hrem ih =>
    rcases q with k | q
    · dsimp only [mapChannelEnv]
      erw [OracleComp.interpret_bind, OracleComp.interpret_query,
        Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query_inl,
        bind_map_left, bind_map_left, map_bind, map_bind]
      exact bind_congr fun a => ih a (by simp only [Sum.elim_inl] at hr; exact hr)
    · have hrem0 : rem = 0 := by simp only [Sum.elim_inr] at hr; omega
      exact fauth_mapChannelQuery_step dom f g A C κ sA₀ q cont (hrem0 ▸ hrem)

/-- Any environment making at most `1` external query has identical `fauth` execution under
`mapAuthEnv f g Z` and `Z`, hence `0` advantage. -/
theorem exec_fauth_mapAuthEnv_within_one_eq {AdvQ AdvR : Type}
    (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (A : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hZ : (Z κ z).IsQueryBounded 1) :
    exec (fauth dom).toProtocol A C (mapAuthEnv f g Z) κ z =
      exec (fauth dom).toProtocol A C Z κ z := by
  dsimp only [mapAuthEnv]
  exact exec_mapChannelEnv_of_pure_init (fauth dom) _ (Option.map g) A C Z κ z
    { secParam := κ } rfl fun sA₀ => exec_fauth_mapAuthEnv_aux dom f g A C κ sA₀ (Z κ z) le_rfl hZ

/-- Minimal `2`-query attack breaking `fauth` confidentiality via `AuthBackdoor.leak`: submits `w₀`
on sender `0` and queries the backdoor leak. -/
def authLeakAttack (w₀ : List Bool) :
    Environment 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput AuthBackdoor) (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ _ => do
    let _ ← queryParty 0 (.send w₀)
    let leaked ← queryAdv (.inr AuthBackdoor.leak)
    return match leaked with
      | .inr (some w) => decide (w = w₀)
      | _ => false

/-- `authLeakAttack w₀` makes at most `2` external queries. -/
theorem authLeakAttack_isQueryBounded (w₀ : List Bool) (κ : ℕ) (z : List Bool) :
    (authLeakAttack w₀ κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- When `dom κ w₀ = true` and `f w₀ ≠ w₀`, the `2`-query `authLeakAttack w₀` distinguishes
`mapAuthEnv f g (authLeakAttack w₀)` from `authLeakAttack w₀` against `fauth dom` at `C = ∅` with
advantage `1`. -/
theorem advantage_authLeakAttack_eq_one (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (w₀ : List Bool) (κ : ℕ) (z : List Bool)
    (hdom : dom κ w₀ = true) (hf : f w₀ ≠ w₀) :
    Game.advantage
      (exec (fauth dom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapAuthEnv f g (authLeakAttack w₀)) κ z).eval
      (exec (fauth dom).toProtocol (dummyAdversary 2 _ _) ∅
        (authLeakAttack w₀) κ z).eval = 1 := by
  rw [exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_of_init_pure _ _ rfl, Machine.eval_run_of_init_pure _ _ rfl]
  have hL :
      (closeEval ((corruptRouter ∅ ((fauth dom).toProtocol κ ∅)).runFrom
        (mapAuthEnv f g (authLeakAttack w₀) κ z) { secParam := κ })).map Prod.fst =
        PMF.pure false := by
    have hinter : mapAuthEnv f g (authLeakAttack w₀) κ z = (do
        let _ ← queryParty 0 (.send (f w₀))
        let leaked ← queryAdv (.inr AuthBackdoor.leak)
        return match leaked with
          | .inr (some w) => decide (w = w₀)
          | _ => false) := by
      dsimp only [mapAuthEnv, mapChannelEnv, authLeakAttack, queryParty, queryAdv,
        ProbOracleComp.query]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query]
      dsimp only [OracleComp.sumHandler, mapChannelQuery]
      simp only [↓reduceIte]
      congr 1
    rw [hinter]
    uc_norm [queryParty, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol, fauth,
      AuthState.input, AuthState.backdoor, AuthSlot.submit, Finset.notMem_empty, ↓reduceIte,
      StateT.run]
    by_cases hdomf : dom κ (f w₀)
    · simp [hdomf, decide_eq_false hf]
    · simp [hdomf]
  have hR :
      (closeEval ((corruptRouter ∅ ((fauth dom).toProtocol κ ∅)).runFrom
        (authLeakAttack w₀ κ z) { secParam := κ })).map Prod.fst =
        PMF.pure true := by
    uc_norm [authLeakAttack, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fauth, AuthState.input, AuthState.backdoor, AuthSlot.submit,
      Finset.notMem_empty, ↓reduceIte, StateT.run]
    simp [hdom]
  rw [hL, hR]
  exact Game.advantage_pure_of_ne (by decide)

/-- Minimal insecure backdoor allowing the adversary to inject a released word directly into the
channel slot without sender `0`'s involvement. -/
inductive SpoofBackdoor : Type where
  | inject (w : List Bool)
  deriving DecidableEq

/-- Counterexample channel extending single-slot delivery with `SpoofBackdoor.inject w`, violating
authenticity at `2` queries while remaining unforgeable at `q = 1`. -/
@[expose] def spoofableAuth :
    IdealFunctionality 2 AuthInput (List Bool) SpoofBackdoor Unit where
  State := AuthSlot
  init _ _ := pure {}
  onInput i x := StateT.mk fun s =>
    match x with
    | .send w => pure (none, if i = 0 then s.submit (fun _ => true) w else s)
    | .recv => pure (if i = 1 then s.read else none, s)
  onBackdoor
    | .inject w => StateT.mk fun _ => pure ((), { msg := some w, released := true })

private theorem spoofableAuth_within_one_step {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) SpoofBackdoor Unit AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) (sA₀ : (A κ C).State)
    (q : (Fin 2 × AuthInput) ⊕ AdvQ)
    (reply : execSpec 2 AuthInput (List Bool) AdvQ AdvR q)
    (st₁ : ChannelForgeState (execMachine spoofableAuth.toProtocol A κ C).State)
    (hst₁ : (reply, st₁) ∈ (closeEval
      (((channelForgeMonitor (execMachine spoofableAuth.toProtocol A κ C)
        (fun | .send w => some w | .recv => none)).handle q).run
        { mach := (sA₀, ({} : AuthSlot)) })).support) :
    st₁.forged = false := by
  rcases q with ⟨i, x⟩ | a <;>
    (supp_cases hst₁ [channelForgeMonitor, StateT.run_mk, closeEval_bind, closeEval_pure] with
      ⟨⟨out, mach'⟩, hmach', hpair⟩
     cases hpair)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · simp
    · by_cases h1 : (1 : Fin 2) ∈ C
      · rw [execMachine_handle_inl_of_mem spoofableAuth.toProtocol A κ C h1] at hmach'
        change (out, mach') ∈ (closeEval (pure (none, (sA₀, ({} : AuthSlot))))).support at hmach'
        supp_cases hmach' [closeEval_pure]
        simp
      · erw [execMachine_handle_inl_of_notMem spoofableAuth.toProtocol A κ C h1 x
          (sA₀, ({} : AuthSlot)), closeEval_map] at hmach'
        supp_cases hmach' with ⟨⟨out', _⟩, hout', hmk⟩
        have hout0 : out = out' := (congrArg Prod.fst hmk).symm
        cases x
        · dsimp only [IdealFunctionality.toProtocol, spoofableAuth, StateT.run, StateT.mk] at hout'
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, ProbOracleComp.sample_pure,
            closeEval_pure] at hout'
          have h : (out', _) = (none, ({} : AuthSlot)) := (@PMF.mem_support_pure_iff _ _ _).mp hout'
          rcases h with ⟨rfl, _⟩
          simp [hout0]
        · dsimp only [IdealFunctionality.toProtocol, spoofableAuth, AuthSlot.read,
            StateT.run, StateT.mk] at hout'
          simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.sample_pure,
            closeEval_pure] at hout'
          have h : (out', _) = (none, ({} : AuthSlot)) := (@PMF.mem_support_pure_iff _ _ _).mp hout'
          rcases h with ⟨rfl, _⟩
          simp [hout0]
  · rfl

private theorem spoofableAuth_within_one_prog {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) SpoofBackdoor Unit AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) (sA₀ : (A κ C).State)
    (prog : ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) Bool)
    {r : ℕ} (hr : r ≤ 1) (hq : prog.IsQueryBounded r)
    {res : Bool}
    {st' : ChannelForgeState (execMachine spoofableAuth.toProtocol A κ C).State}
    (hx : (res, st') ∈ (closeEval
      ((channelForgeMonitor (execMachine spoofableAuth.toProtocol A κ C)
        (fun | .send w => some w | .recv => none)).runFrom prog
        { mach := (sA₀, ({} : AuthSlot)) })).support) :
    st'.forged = false := by
  let M := channelForgeMonitor (execMachine spoofableAuth.toProtocol A κ C)
    (fun | .send w => some w | .recv => none)
  induction hq with
  | pure a _ =>
    erw [Machine.runFrom_pure, closeEval_pure, PMF.mem_support_pure_iff] at hx
    rcases hx with ⟨rfl, rfl⟩
    rfl
  | liftBind q cont rem hrem ih =>
    rcases q with k | q
    · erw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left, closeEval_bind] at hx
      supp_cases hx with ⟨a, -, hx'⟩
      exact ih a (by simp only [Sum.elim_inl] at hr; exact hr) hx'
    · have hrem0 : rem = 0 := by simp only [Sum.elim_inr] at hr; omega
      erw [Machine.runFrom_bind, Machine.runFrom_query, closeEval_bind] at hx
      supp_cases hx with ⟨⟨reply, st₁⟩, hst₁, hcont⟩
      have hst : st₁ = st' :=
        Machine.mem_support_closeEval_runFrom_invariant M (fun _ => False) Eq
          (fun _ => rfl) (fun h1 h2 => h1.trans h2) (cont reply)
          (ProbOracleComp.IsQueryBounded.queriesSatisfy_false (hrem0 ▸ hrem reply))
          st₁ hcont fun _ _ _ h => h.elim
      exact hst ▸ spoofableAuth_within_one_step A C κ sA₀ q reply st₁ hst₁

/-- Every `1`-query environment against `spoofableAuth` achieves forgery probability `0` for every
adversary `A` and corruption set `C`. -/
theorem succProbability_spoofableAuth_within_one_eq_zero {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) SpoofBackdoor Unit AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hZ : (Z κ z).IsQueryBounded 1) :
    Game.succProbability
      (channelForgeGame spoofableAuth (fun | .send w => some w | .recv => none) A C Z κ z) = 0 := by
  refine Game.succProbability_eq_zero_iff.mpr ?_
  refine PMF.map_eq_pure_iff.mpr fun ⟨res, st'⟩ hx => ?_
  supp_cases hx [channelForgeGame] with ⟨st₀, hst₀, hx'⟩
  supp_cases hst₀ [channelForgeMonitor, ProbComp.eval_bind, ProbComp.eval_pure] with
    ⟨⟨sA₀, sF₀⟩, hmach₀, rfl⟩
  have hF₀ := (mem_support_execMachine_init hmach₀).2
  supp_cases hF₀ [IdealFunctionality.toProtocol, spoofableAuth]
  exact spoofableAuth_within_one_prog A C κ sA₀ (Z κ z) le_rfl hZ hx'

/-- Minimal `2`-query forgery attack against `spoofableAuth`: injects `[true]` via
`SpoofBackdoor.inject` and polls receiver `1` with `.recv`. -/
def authSpoofAttack :
    Environment 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput SpoofBackdoor) (RoutedNetR (List Bool) Unit) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (SpoofBackdoor.inject [true]))
    let _ ← queryParty 1 .recv
    return true

/-- `authSpoofAttack` makes at most `2` external queries. -/
theorem authSpoofAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (authSpoofAttack κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- `authSpoofAttack` wins the `channelForgeGame` against `spoofableAuth` at `C = ∅` with
probability `1`. -/
theorem succProbability_authSpoofAttack_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (channelForgeGame spoofableAuth (fun | .send w => some w | .recv => none)
        (dummyAdversary 2 _ _) ∅ authSpoofAttack κ z) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ?_
  let M := channelForgeMonitor (execMachine spoofableAuth.toProtocol (dummyAdversary 2 _ _) κ ∅)
    (fun | .send w => some w | .recv => none)
  let finalSlot : AuthSlot := { msg := some [true], released := true }
  have hinit : M.init = pure { mach := (PUnit.unit, ({} : AuthSlot)) } := by
    dsimp only [M, channelForgeMonitor, execMachine, liftAdversary, Machine.liftRight,
      corruptRouter, dummyAdversary, spoofableAuth, Machine.comp, Machine.id,
      IdealFunctionality.toProtocol]
    simp only [pure_bind]
  have h1 : (M.handle (.inr (.inr (SpoofBackdoor.inject [true])))).run
      { mach := (PUnit.unit, ({} : AuthSlot)) } =
      pure (.inr (), { mach := (PUnit.unit, finalSlot), sent := [], forged := false }) := by
    dsimp only [M, channelForgeMonitor, StateT.run_mk]
    erw [execMachine_handle_inr]
    uc_norm [dummyAdversary, Machine.id, StateT.run_lift, liftNet, Machine.liftRightProgram,
      OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.sumHandler,
      corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, spoofableAuth]
  have h2 : (M.handle (.inl (1, .recv))).run
      { mach := (PUnit.unit, finalSlot), sent := [], forged := false } =
      pure (some [true], { mach := (PUnit.unit, finalSlot), sent := [], forged := true }) := by
    dsimp only [M, channelForgeMonitor, StateT.run_mk]
    erw [execMachine_handle_inl_of_notMem spoofableAuth.toProtocol (dummyAdversary 2 _ _) κ ∅
      (Finset.notMem_empty 1) .recv (PUnit.unit, finalSlot)]
    uc_norm [IdealFunctionality.toProtocol, spoofableAuth, AuthSlot.read, finalSlot]
  dsimp only [channelForgeGame]
  change (M.init.eval.bind fun st₀ =>
    closeEval (M.runFrom (authSpoofAttack κ z) st₀)).map (fun (_, st) => st.forged) =
    PMF.pure true
  rw [hinit]
  uc_norm [authSpoofAttack, queryParty, queryAdv]
  erw [h1]
  uc_norm
  erw [h2]
  uc_norm

end Cslib.Crypto.Protocols.UC
