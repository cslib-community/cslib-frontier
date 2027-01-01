/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel.Defs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain
import CslibFrontier.Languages.Probabilistic.QueryCount.Support

/-!
# Plain-Model Unauthenticated UC Duplex Channel MITM Impossibility

Proves original, non-vacuous man-in-the-middle (MITM) impossibility theorems and concrete
quantitative trade-offs against `fauthDuplex dom`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`) for plain-model two-party
protocols over an unauthenticated network (`PlainDuplexProtocol`, defined in
`CslibFrontier/Crypto/Protocols/UC/Impossibility/DuplexChannel/Defs.lean`), built on the
polymorphic plain-model engine
(`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain.lean`).

Note: `fauthDuplex` provides authenticity and integrity (not confidentiality, as
`DuplexBackdoor.leak i` exposes the submitted word) in both directions `dir : Fin 2`.

## Attacks and quantitative trade-offs

1. **Single-session forgery (`forgeEnv`):** for any sender `sender != (sc k).target` and any
   predicate satisfying `(sc k).pred none = false`, `forgeEnv` keeps only `(sc k).target` active and
   simulates `sender` locally over unauthenticated `step`/`deliver` queries. Real probability equals
   `P.acceptProb` (matching `honestEnv`). Ideal probability against `fauthDuplex dom` at
   `C = empty` is `0` (`PMF.pure false`) for every unbounded simulator `Sim`, giving exact
   advantage `P.acceptProb`.
2. **Two-session MITM message substitution (`mitmEnv`):** for any `owner != target` (`Fin 2`),
   Session A commits `owner` at most to `w0 k` while Session B rejects both `none` and `some (w0 k)`
   at `target` (without requiring `dom k (w0 k) = true`). Real joint probability is
   `P.acceptProb (scA k) * P.acceptProb (scB k)`; ideal probability against `fauthDuplex dom` at
   `C = empty` is `0` (`PMF.pure false`) for every unbounded `Sim`, giving exact advantage
   `P.acceptProb (scA k) * P.acceptProb (scB k)`.

## Honest scope and model boundaries

* `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries (`isQueryBounded_forgeEnv`, `isQueryBounded_mitmEnv`), and `TypedPush` counts only
  external queries (`isExtQueryBounded_forgeEnv`, `isExtQueryBounded_mitmEnv`).
* Asymptotic impossibility theorems require only non-negligible completeness and eventual
  (`Filter.atTop`) call/scenario bounds, with no constant completeness floor and no bounds on
  unused parties or empty schedules.
* Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
* Original library formalization adapting the textbook unauthenticated-network MITM obstruction
  to `fauthDuplex` (no external source theorem is claimed).

## Main results

* `Cslib.Crypto.Protocols.UC.DuplexChannel.advantage_forgeEnv_eq_acceptProb`,
  `advantage_mitmEnv_eq_mul`: exact quantitative advantage identities.
* `Cslib.Crypto.Protocols.UC.DuplexChannel.not_emulatesDummyWithin_fauthDuplex_forge`,
  `not_realizesWithin_fauthDuplex_forge`, `not_realizes_fauthDuplex_forge`,
  `not_emulatesDummyWithin_fauthDuplex_tamper`, `not_realizesWithin_fauthDuplex_tamper`,
  `not_realizes_fauthDuplex_tamper`: concrete single-`k` and sharp asymptotic statistical UC
  impossibility theorems against `fauthDuplex dom`.
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Quantitative advantage identities -/

/-- Exact single-session forgery advantage at `C = empty` equals `P.acceptProb` for every simulator
`Sim` (even computationally unbounded). -/
public theorem advantage_forgeEnv_eq_acceptProb {S Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol S Msg) (sc : ℕ → DuplexScenario) (sender : Fin 2)
    (Sim : DuplexAdv Msg) (κ : ℕ) (z : List Bool) (hne : sender ≠ (sc κ).target)
    (hpred : (sc κ).pred none = false) :
    advantage P.toProtocol (fauthDuplex dom).toProtocol (dummyAdversary 2 _ _) Sim ∅
        (forgeEnv P sc) κ z = P.acceptProb κ (sc κ) :=
  advantage_forgeEnv_eq_acceptProb_of_ideal_false (fauthDuplex dom) P sc Sim κ z
    (eval_exec_fauthDuplex_forgeEnv_eq_pure_false dom P sc sender Sim κ z hne hpred)

/-- Exact two-session MITM message-substitution advantage at `C = empty` equals
`P.acceptProb (scA k) * P.acceptProb (scB k)` for every simulator `Sim` (even unbounded), without
requiring `dom k (w0 k) = true`. -/
public theorem advantage_mitmEnv_eq_mul {S Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol S Msg) (owner target : Fin 2)
    (scA scB : ℕ → DuplexScenario) (w₀ : ℕ → List Bool) (Sim : DuplexAdv Msg)
    (κ : ℕ) (z : List Bool) (hne : owner ≠ target) (htB : (scB κ).target = target)
    (hpredB0 : (scB κ).pred none = false) (hpredB1 : (scB κ).pred (some (w₀ κ)) = false)
    (hA : ∀ q ∈ (scA κ).inputs, q.1 = owner → DuplexCommittedTo (w₀ κ) q.2)
    (hPollA : (scA κ).target = owner → DuplexCommittedTo (w₀ κ) (scA κ).poll) :
    advantage P.toProtocol (fauthDuplex dom).toProtocol (dummyAdversary 2 _ _) Sim ∅
        (mitmEnv P owner target scA scB) κ z =
      P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ) :=
  advantage_mitmEnv_eq_mul_of_ideal_false (fauthDuplex dom) P hne scA scB Sim κ z
    (eval_exec_fauthDuplex_mitmEnv_eq_pure_false dom P owner target scA scB (w₀ κ) Sim κ z
      hne htB hpredB0 hpredB1 hA hPollA)

/-! ### Concrete single-`k` and sharp asymptotic UC impossibility -/

/-- Concrete single-`k` statistical impossibility against `dummyAdversary` via unauthenticated
forgery (`forgeEnv`). Requires pointwise call bounds only at `k` and only on locally simulated
sender steps. -/
public theorem not_emulatesDummyWithin_fauthDuplex_forge {S Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol S Msg) (sc : DuplexScenario)
    (sender : Fin 2) (pD q : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ sc.target → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ sc.target sc tStep)
    (hq : tInit + sc.queryBound * (tStep + 1) ≤ q.eval κ)
    (hne : sender ≠ sc.target) (hpred : sc.pred none = false)
    (hgap : err q κ < P.acceptProb κ sc) :
    ¬ EmulatesDummyWithin P.toProtocol (fauthDuplex dom).toProtocol pD err :=
  not_emulatesDummyWithin_forgeEnv (fauthDuplex dom) P sc pD q err κ hInit hStep
    (by simpa only [Nat.reduceSub, Nat.one_mul] using hq)
    (fun Sim => eval_exec_fauthDuplex_forgeEnv_eq_pure_false dom P (fun _ => sc) sender Sim κ []
      hne hpred) hgap

/-- Concrete single-`k` statistical UC impossibility (`RealizesWithin`) via unauthenticated
forgery (`forgeEnv`). -/
public theorem not_realizesWithin_fauthDuplex_forge {S Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol S Msg) (sc : DuplexScenario)
    (sender : Fin 2) (g q : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (κ : ℕ) {tInit tStep : ℕ}
    (hInit : ∀ i, i ≠ sc.target → (P.init κ i).IsQueryBounded tInit)
    (hStep : SessionStepBounded P κ sc.target sc tStep)
    (hq : tInit + sc.queryBound * (tStep + 1) ≤ q.eval κ)
    (hne : sender ≠ sc.target) (hpred : sc.pred none = false)
    (hgap : err 1 q κ < P.acceptProb κ sc) :
    ¬ RealizesWithin P.toProtocol (fauthDuplex dom) g err :=
  not_realizesWithin_forgeEnv (fauthDuplex dom) P sc g q err κ hInit hStep
    (by simpa only [Nat.reduceSub, Nat.one_mul] using hq)
    (fun Sim => eval_exec_fauthDuplex_forgeEnv_eq_pure_false dom P (fun _ => sc) sender Sim κ []
      hne hpred) hgap

/-- Sharp asymptotic statistical UC impossibility (`Realizes`) via unauthenticated forgery
(`forgeEnv`): requires only non-negligible completeness and eventual call/scenario bounds. -/
public theorem not_realizes_fauthDuplex_forge {S Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol S Msg) (sc : ℕ → DuplexScenario) (sender : ℕ → Fin 2)
    (pInit pStep pB : Polynomial ℕ)
    (hInit : ∀ᶠ κ in Filter.atTop,
      ∀ i, i ≠ (sc κ).target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStep : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ (sc κ).target (sc κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (sc κ).queryBound ≤ pB.eval κ)
    (hne : ∀ᶠ κ in Filter.atTop, sender κ ≠ (sc κ).target)
    (hpred : ∀ᶠ κ in Filter.atTop, (sc κ).pred none = false)
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (sc κ)) :
    ¬ Realizes P.toProtocol (fauthDuplex dom) :=
  not_realizes_forgeEnv (fauthDuplex dom) P sc pInit pStep pB hInit hStep hpB
    (fun Sim => by
      filter_upwards [hne, hpred] with κ h1 h2
      exact eval_exec_fauthDuplex_forgeEnv_eq_pure_false dom P sc (sender κ) Sim κ [] h1 h2) hacc

/-- Concrete single-`k` statistical impossibility against `dummyAdversary` via two-session MITM
message substitution (`mitmEnv`). -/
public theorem not_emulatesDummyWithin_fauthDuplex_tamper {S Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol S Msg) (owner target : Fin 2)
    (scA scB : DuplexScenario) (w₀ : List Bool) (pD q : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hne : owner ≠ target) (htB : scB.target = target)
    (hpredB0 : scB.pred none = false) (hpredB1 : scB.pred (some w₀) = false)
    (hA : ∀ x ∈ scA.inputs, x.1 = owner → DuplexCommittedTo w₀ x.2)
    (hPollA : scA.target = owner → DuplexCommittedTo w₀ scA.poll)
    (hInitA : ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded tInit)
    (hInitB : ∀ i, i ≠ target → (P.init κ i).IsQueryBounded tInit)
    (hStepA : SessionStepBounded P κ owner scA tStep)
    (hStepB : SessionStepBounded P κ target scB tStep)
    (hq : 2 * tInit + (scA.queryBound + scB.queryBound) * (tStep + 1) ≤ q.eval κ)
    (hgap : err q κ < P.acceptProb κ scA * P.acceptProb κ scB) :
    ¬ EmulatesDummyWithin P.toProtocol (fauthDuplex dom).toProtocol pD err :=
  not_emulatesDummyWithin_mitmEnv (fauthDuplex dom) P hne scA scB pD q err κ
    hInitA hInitB hStepA hStepB (by simpa only [Nat.reduceSub, Nat.one_mul] using hq)
    (fun Sim => eval_exec_fauthDuplex_mitmEnv_eq_pure_false dom P owner target
      (fun _ => scA) (fun _ => scB) w₀ Sim κ [] hne htB hpredB0 hpredB1 hA hPollA) hgap

/-- Concrete single-`k` statistical UC impossibility (`RealizesWithin`) via two-session MITM
message substitution (`mitmEnv`). -/
public theorem not_realizesWithin_fauthDuplex_tamper {S Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol S Msg) (owner target : Fin 2)
    (scA scB : DuplexScenario) (w₀ : List Bool) (g q : Polynomial ℕ)
    (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {tInit tStep : ℕ}
    (hne : owner ≠ target) (htB : scB.target = target)
    (hpredB0 : scB.pred none = false) (hpredB1 : scB.pred (some w₀) = false)
    (hA : ∀ x ∈ scA.inputs, x.1 = owner → DuplexCommittedTo w₀ x.2)
    (hPollA : scA.target = owner → DuplexCommittedTo w₀ scA.poll)
    (hInitA : ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded tInit)
    (hInitB : ∀ i, i ≠ target → (P.init κ i).IsQueryBounded tInit)
    (hStepA : SessionStepBounded P κ owner scA tStep)
    (hStepB : SessionStepBounded P κ target scB tStep)
    (hq : 2 * tInit + (scA.queryBound + scB.queryBound) * (tStep + 1) ≤ q.eval κ)
    (hgap : err 1 q κ < P.acceptProb κ scA * P.acceptProb κ scB) :
    ¬ RealizesWithin P.toProtocol (fauthDuplex dom) g err :=
  not_realizesWithin_mitmEnv (fauthDuplex dom) P hne scA scB g q err κ
    hInitA hInitB hStepA hStepB (by simpa only [Nat.reduceSub, Nat.one_mul] using hq)
    (fun Sim => eval_exec_fauthDuplex_mitmEnv_eq_pure_false dom P owner target
      (fun _ => scA) (fun _ => scB) w₀ Sim κ [] hne htB hpredB0 hpredB1 hA hPollA) hgap

/-- Sharp asymptotic statistical UC impossibility (`Realizes`) via two-session MITM message
substitution (`mitmEnv`): requires only non-negligible product completeness and eventual
call/scenario bounds. -/
public theorem not_realizes_fauthDuplex_tamper {S Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol S Msg) (owner target : Fin 2)
    (scA scB : ℕ → DuplexScenario) (w₀ : ℕ → List Bool)
    (pInit pStep pB : Polynomial ℕ) (hne : owner ≠ target)
    (hInitA : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ owner → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hInitB : ∀ᶠ κ in Filter.atTop, ∀ i, i ≠ target → (P.init κ i).IsQueryBounded (pInit.eval κ))
    (hStepA : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ owner (scA κ) (pStep.eval κ))
    (hStepB : ∀ᶠ κ in Filter.atTop, SessionStepBounded P κ target (scB κ) (pStep.eval κ))
    (hpB : ∀ᶠ κ in Filter.atTop, (scA κ).queryBound + (scB κ).queryBound ≤ pB.eval κ)
    (htB : ∀ᶠ κ in Filter.atTop, (scB κ).target = target)
    (hpredB0 : ∀ᶠ κ in Filter.atTop, (scB κ).pred none = false)
    (hpredB1 : ∀ᶠ κ in Filter.atTop, (scB κ).pred (some (w₀ κ)) = false)
    (hA : ∀ᶠ κ in Filter.atTop,
      ∀ q ∈ (scA κ).inputs, q.1 = owner → DuplexCommittedTo (w₀ κ) q.2)
    (hPollA : ∀ᶠ κ in Filter.atTop,
      (scA κ).target = owner → DuplexCommittedTo (w₀ κ) (scA κ).poll)
    (hacc : ¬ Negligible fun κ => P.acceptProb κ (scA κ) * P.acceptProb κ (scB κ)) :
    ¬ Realizes P.toProtocol (fauthDuplex dom) :=
  not_realizes_mitmEnv (fauthDuplex dom) P hne scA scB pInit pStep pB
    hInitA hInitB hStepA hStepB hpB
    (fun Sim => by
      filter_upwards [htB, hpredB0, hpredB1, hA, hPollA] with κ h1 h2 h3 h4 h5
      exact eval_exec_fauthDuplex_mitmEnv_eq_pure_false dom P owner target scA scB (w₀ κ)
        Sim κ [] hne h1 h2 h3 h4 h5) hacc

/-! ### Concrete witness protocols and closed non-vacuous examples -/

private structure ForwardDuplexState : Type where
  pending : Option (List Bool) := none
  received : Option (List Bool) := none

private def plainForwardDuplex : PlainDuplexProtocol ForwardDuplexState (List Bool) where
  init _ _ := pure {}
  onInput _ _ x s :=
    match x with
    | .send w => pure (none, { s with pending := some w })
    | .recv => pure (s.received, s)
  send _ _ _ s := pure (s.pending, { s with pending := none })
  recv _ _ _ m d := pure { d with received := d.received.orElse (fun _ => some m) }

private noncomputable def halfDuplex : PlainDuplexProtocol ForwardDuplexState (List Bool) where
  init _ _ := pure {}
  onInput := plainForwardDuplex.onInput
  send _ _ _ s := do
    let coin ← ProbComp.uniform Bool
    pure (if coin then s.pending else none, { s with pending := none })
  recv := plainForwardDuplex.recv

private def duplexSc (dir : Fin 2) (w : List Bool) : DuplexScenario :=
  { preSched := []
    inputs := [(dir, .send w)]
    postSched := [(dir, 1 - dir)]
    target := 1 - dir
    poll := .recv
    pred := hasDeliveredWord w }

private theorem plainForwardDuplex_acceptProb (dir : Fin 2) (κ : ℕ) (w : List Bool) :
    plainForwardDuplex.acceptProb κ (duplexSc dir w) = 1 := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  simp only [duplexSc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs,
    pure_bind]
  rw [initMap_pure_eq _ κ {} (fun _ => rfl)]
  fin_cases dir <;> simp [plainForwardDuplex, hasDeliveredWord, Game.succProbability_pure_true]

private theorem halfDuplex_acceptProb (dir : Fin 2) (κ : ℕ) (w : List Bool) :
    halfDuplex.acceptProb κ (duplexSc dir w) = (1 / 2 : ℝ≥0) := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  refine (congrArg Game.succProbability (?_ : _ = (ProbComp.uniform Bool).eval)).trans ?_
  · simp only [duplexSc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs,
      pure_bind]
    rw [initMap_pure_eq _ κ {} (fun _ => rfl)]
    fin_cases dir
    · simp only [halfDuplex, plainForwardDuplex, List.mem_finRange, ↓reduceIte,
        Function.update_self, pure_bind, bind_assoc, ProbComp.eval_bind]
      refine (congrArg (PMF.bind _) (funext fun coin => ?_)).trans (PMF.bind_pure _)
      cases coin <;> simp [hasDeliveredWord, Option.orElse]
    · simp only [halfDuplex, plainForwardDuplex, List.mem_finRange, ↓reduceIte,
        Function.update_self, pure_bind, bind_assoc, ProbComp.eval_bind]
      refine (congrArg (PMF.bind _) (funext fun coin => ?_)).trans (PMF.bind_pure _)
      cases coin <;> simp [hasDeliveredWord, Option.orElse]
  · simp only [Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

private def rejectDuplex : PlainDuplexProtocol Unit Unit where
  init _ _ := pure ()
  onInput _ _ _ s := pure (none, s)
  send _ _ _ s := pure (none, s)
  recv _ _ _ _ s := pure s

private noncomputable def handshakeDuplex :
    PlainDuplexProtocol (Option Bool × Option (List Bool)) (Option (List Bool)) where
  init _ _ := pure (none, none)
  onInput _ _ x s :=
    match x with
    | .send w => pure (none, (s.1, some w))
    | .recv => pure (s.2, s)
  send _ src _ s :=
    if src = 0 then
      match s.1, s.2 with
      | none, _ => do
        let k ← ProbComp.uniform Bool
        pure (some (if k then some [true] else some [false]), (some k, s.2))
      | some k, some w => pure (some (some (k :: w)), (some k, none))
      | some _, none => pure (none, s)
    else
      match s.1 with
      | some k => pure (some (if k then some [true] else some [false]), s)
      | none => pure (none, s)
  recv _ _ _ m s :=
    match m with
    | some [b] => pure (some b, s.2)
    | some (_ :: w) => pure (s.1, some w)
    | _ => pure s

private theorem plainForwardDuplex_stepBounded (κ : ℕ) (active : Fin 2) (sc : DuplexScenario) :
    SessionStepBounded plainForwardDuplex κ active sc 0 :=
  SessionStepBounded.of_forall
    (fun _ x _ => by cases x <;> exact OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ => OracleComp.IsCostBounded.pure _ 0)
    (fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 0)

-- Closed bidirectional (`dir = 0`, `dir = 1`) and two-session tamper witnesses against
-- `fauthDuplex (fun _ _ => true)`.
private example :
    ¬ Realizes plainForwardDuplex.toProtocol (fauthDuplex (fun _ _ => true)) ∧
      ¬ Realizes plainForwardDuplex.toProtocol (fauthDuplex (fun _ _ => true)) := by
  have hStep0 : ∀ κ active b, SessionStepBounded plainForwardDuplex κ active (duplexSc 0 b) 0 :=
    fun κ active b => plainForwardDuplex_stepBounded κ active _
  refine ⟨not_realizes_fauthDuplex_tamper (fun _ _ => true) plainForwardDuplex 0 1
      (fun _ => duplexSc 0 [false]) (fun _ => duplexSc 0 [true]) (fun _ => [false]) 0 0 8
      (by decide)
      (Filter.Eventually.of_forall fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (Filter.Eventually.of_forall fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (Filter.Eventually.of_forall fun κ => by
        rw [Polynomial.eval_zero]
        exact hStep0 κ 0 [false])
      (Filter.Eventually.of_forall fun κ => by
        rw [Polynomial.eval_zero]
        exact hStep0 κ 1 [true])
      (Filter.Eventually.of_forall fun _ => by simp [duplexSc, PlainNetScenario.queryBound])
      (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ q hq _ => by
        simp only [duplexSc, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl
        rfl)
      (Filter.Eventually.of_forall fun _ h => absurd h (by decide))
      (by
        simp_rw [plainForwardDuplex_acceptProb, mul_one]
        exact not_negligible_const one_ne_zero),
    not_realizes_fauthDuplex_forge (fun _ _ => true) plainForwardDuplex
      (fun _ => duplexSc 1 [true]) (fun _ => 1) 0 0 4
      (Filter.Eventually.of_forall fun _ _ _ => by
        rw [Polynomial.eval_zero]
        exact OracleComp.IsCostBounded.pure _ 0)
      (Filter.Eventually.of_forall fun κ => by
        rw [Polynomial.eval_zero]
        exact plainForwardDuplex_stepBounded κ _ _)
      (Filter.Eventually.of_forall fun _ => by simp [duplexSc, PlainNetScenario.queryBound])
      (Filter.Eventually.of_forall fun _ => by decide)
      (Filter.Eventually.of_forall fun _ => rfl)
      (by
        simp_rw [plainForwardDuplex_acceptProb]
        exact not_negligible_const one_ne_zero)⟩

-- Closed fractional witness (`0 < 1/2 < 1`, refuting `EmulatesDummyWithin` via `forgeEnv` at
-- `1/4` and via two-session MITM substitution `mitmEnv` at `1/8`).
private example (dom : ℕ → List Bool → Bool) :
    0 < halfDuplex.acceptProb 0 (duplexSc 0 [true]) ∧
      halfDuplex.acceptProb 0 (duplexSc 0 [true]) < 1 ∧
      ¬ EmulatesDummyWithin halfDuplex.toProtocol (fauthDuplex dom).toProtocol
          0 (fun _ _ => (1 / 4 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin halfDuplex.toProtocol (fauthDuplex dom).toProtocol
          0 (fun _ _ => (1 / 8 : ℝ≥0)) := by
  have hhalf : ∀ w, halfDuplex.acceptProb 0 (duplexSc 0 w) = (1 / 2 : ℝ≥0) :=
    fun w => halfDuplex_acceptProb 0 0 w
  have hStep (active : Fin 2) (w : List Bool) :
      SessionStepBounded halfDuplex 0 active (duplexSc 0 w) 1 :=
    SessionStepBounded.of_forall
      (fun _ x _ => by cases x <;> exact OracleComp.IsCostBounded.pure _ 1)
      (fun _ _ _ => (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 1)
  refine ⟨by norm_num [hhalf], by norm_num [hhalf],
    not_emulatesDummyWithin_fauthDuplex_forge dom halfDuplex (duplexSc 0 [true]) 0
      0 8 (fun _ _ => (1 / 4 : ℝ≥0)) 0
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0) (hStep 1 [true])
      (by simp [duplexSc, PlainNetScenario.queryBound]) (by decide) rfl
      (by norm_num [hhalf]),
    not_emulatesDummyWithin_fauthDuplex_tamper dom halfDuplex 0 1
      (duplexSc 0 [false]) (duplexSc 0 [true]) [false] 0 16 (fun _ _ => (1 / 8 : ℝ≥0)) 0
      (by decide) rfl rfl (by decide)
      (fun x hx _ => by
        simp only [duplexSc, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl
        rfl)
      (fun h => absurd h (by decide))
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0)
      (hStep 0 [false]) (hStep 1 [true])
      (by simp [duplexSc, PlainNetScenario.queryBound])
      (by norm_num [hhalf])⟩

-- Closed zero-baseline witness (`acceptProb = 0`, matching `fauthDuplex`'s exact `0` baseline).
private example :
    rejectDuplex.acceptProb 0 (duplexSc 0 [true]) = 0 := by
  rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
  simp only [duplexSc, runDirectSched, directSchedStep, runDirectInputs, pure_bind]
  rw [initMap_pure_eq _ 0 () (fun _ => rfl)]
  simp [rejectDuplex, hasDeliveredWord, List.mem_finRange, Game.succProbability_pure_false]

-- Closed multi-phase random-mask handshake witness (`preSched = [(0, 1), (1, 0)]`,
-- `postSched = [(0, 1)]`, `acceptProb = 1`, refuting `Realizes`).
private example :
    ¬ Realizes handshakeDuplex.toProtocol (fauthDuplex (fun _ _ => true)) := by
  let sc : DuplexScenario :=
    { preSched := [(0, 1), (1, 0)]
      inputs := [(0, .send [true])]
      postSched := [(0, 1)]
      target := 1
      poll := .recv
      pred := hasDeliveredWord [true] }
  refine not_realizes_fauthDuplex_forge (fun _ _ => true) handshakeDuplex (fun _ => sc)
    (fun _ => 0) 0 1 8
    (Filter.Eventually.of_forall fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact OracleComp.IsCostBounded.pure _ 0)
    (Filter.Eventually.of_forall fun κ =>
      ⟨fun p _ _ _ => by
          simp only [Polynomial.eval_one]
          cases p.2 <;> exact OracleComp.IsCostBounded.pure _ 1,
       fun h => absurd rfl h,
       fun p _ _ s => by
          simp only [Polynomial.eval_one]
          by_cases hs : p.1 = 0
          · simp only [handshakeDuplex, hs, ↓reduceIte]
            rcases s with ⟨_ | k, _ | w⟩
            · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
            · exact (ProbComp.isQueryBounded_uniform Bool).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0
            · exact OracleComp.IsCostBounded.pure _ 1
            · exact OracleComp.IsCostBounded.pure _ 1
          · simp only [handshakeDuplex, hs, ↓reduceIte]
            rcases s with ⟨_ | k, _⟩ <;> exact OracleComp.IsCostBounded.pure _ 1,
       fun _ _ _ m _ => by
          simp only [Polynomial.eval_one, handshakeDuplex]
          rcases m with _ | (_ | ⟨b, _ | ⟨_, _⟩⟩) <;> exact OracleComp.IsCostBounded.pure _ 1⟩)
    (Filter.Eventually.of_forall fun _ => by simp [sc, PlainNetScenario.queryBound])
    (Filter.Eventually.of_forall fun _ => by decide)
    (Filter.Eventually.of_forall fun _ => rfl) ?_
  have h1 : ∀ κ, handshakeDuplex.acceptProb κ sc = 1 := fun κ => by
    rw [PlainNetProtocol.acceptProb, PlainNetProtocol.acceptGame]
    refine (congrArg Game.succProbability ?_).trans Game.succProbability_pure_true
    simp only [sc, runDirectSched, directSchedStep, directDeliverStep, runDirectInputs]
    rw [initMap_pure_eq _ κ (none, none) (fun _ => rfl)]
    simp only [handshakeDuplex, List.mem_finRange, ↓reduceIte,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), pure_bind, bind_assoc,
      ProbComp.eval_bind]
    refine (congrArg (PMF.bind _) (funext fun k => ?_)).trans (PMF.bind_const _ _)
    cases k <;> simp [hasDeliveredWord]
  simp_rw [h1]
  exact not_negligible_const one_ne_zero

end Cslib.Crypto.Protocols.UC.DuplexChannel
