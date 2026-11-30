/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Commitment

/-!
# Ideal UC Value-Commitment and Zero-Knowledge Functionalities

Single-session, two-party ideal functionalities in the static-corruption, call-bounded UC port
model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`):

* `fcomVal sender E`: ideal value commitment $\mathcal{F}_{\mathrm{com}}$ over `E`
  ([CanettiFischlin2001], Figure 2), parameterized by committer `sender : Fin 2` and reusing
  `CommitmentBackdoor` and `CommitmentPhase`. Setting `sender = 1` lets verifier `1` commit to
  challenges under the same static corruption set `C : Finset (Fin 2)` in `UC.compose`.
* `fzkMembership R`: ideal single-session two-party language-membership UC zero-knowledge
  functionality for $L_R = \{x \mid \exists w,\, R\, w\, x\}$ in the UC framework of [Canetti2020],
  with prover `0` and verifier `1`. An honest prover submits `(x, w)` and is ignored unless `R w x`
  holds; a corrupted prover's simulator submits `ZKBackdoor.corruptProve x`, which records `some x`
  iff `∃ w, R w x`. The witness is never stored in `ZKState`. Unlike Canetti's witness-submission
  $\mathcal{F}_{\mathrm{zk}}$ (where a corrupted prover's simulator must supply a witness `w` with
  `R w x`, requiring straight-line witness extraction), `fzkMembership` is this library's
  membership-only variant; witness-submission $\mathcal{F}_{\mathrm{zk}}$ remains open.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ValComInput`, `Cslib.Crypto.Protocols.UC.ValComOutput`,
  `Cslib.Crypto.Protocols.UC.ValComState`, `Cslib.Crypto.Protocols.UC.valComStepInput`,
  `Cslib.Crypto.Protocols.UC.valComStepBackdoor`, `Cslib.Crypto.Protocols.UC.valComStepRouted`,
  `Cslib.Crypto.Protocols.UC.fcomVal`, `Cslib.Crypto.Protocols.UC.FcomValAdversary`.
* `Cslib.Crypto.Protocols.UC.ZKInput`, `Cslib.Crypto.Protocols.UC.ZKOutput`,
  `Cslib.Crypto.Protocols.UC.ZKBackdoor`, `Cslib.Crypto.Protocols.UC.ZKState`,
  `Cslib.Crypto.Protocols.UC.fzkMembership`, `Cslib.Crypto.Protocols.UC.FzkMembershipAdversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.fcomVal_isBounded`, `Cslib.Crypto.Protocols.UC.fcomVal_polyBounded`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_fcomVal_isBounded`.
* `Cslib.Crypto.Protocols.UC.fzkMembership_isBounded`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_polyBounded`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_fzkMembership_isBounded`,
  `Cslib.Crypto.Protocols.UC.fzkMembership_soundness_invariant`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: Figure 2.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities; `fzkMembership` is a language-membership-only variant distinct from Canetti's
  witness-submission $\mathcal{F}_{\mathrm{zk}}$.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal

private theorem corruptRouter_isBounded_zero {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (hP : P.IsBounded 0) : (corruptRouter C P).IsBounded 0 := by
  refine ⟨hP.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure]
      exact OracleComp.IsCostBounded.pure _ 0
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]; exact hP.2 (.inl (i, x)) s
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hi]; erw [StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inl (i, x)) s)
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure]
      exact OracleComp.IsCostBounded.pure _ 0
  · simp only [corruptRouter_handle_inr_inr]; erw [StateT.run_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hP.2 (.inr q) s)

/-! ### Ideal two-party value-commitment functionality `fcomVal` -/

/-- Party inputs to `fcomVal sender E`: `sender` sends `commit v` and `openCom`; the other party
polls `query`. -/
inductive ValComInput (E : Type) : Type
  | commit (v : E)
  | openCom
  | query
  deriving DecidableEq, Repr

/-- Party outputs of `fcomVal sender E`. -/
inductive ValComOutput (E : Type) : Type
  | receipt
  | opened (v : E)
  deriving DecidableEq, Repr

/-- Internal state of `fcomVal sender E`, reusing `CommitmentPhase` from `Commitment.lean`. -/
inductive ValComState (E : Type) : Type
  | idle
  | active (v : E) (phase : CommitmentPhase)
  deriving DecidableEq, Repr

/-- Committed state of `fcomVal` (`opened = false`, `openDelivered = false`). -/
def ValComState.committed {E : Type} (v : E) (recDelivered : Bool) : ValComState E :=
  .active v { opened := false, recDelivered := recDelivered, openDelivered := false }

/-- Receiver's party-port output on `query` in state `s`. -/
def valComReceiverView {E : Type} : ValComState E → Option (ValComOutput E)
  | .idle => none
  | .active v ph =>
    if ph.openDelivered then some (.opened v)
    else if ph.recDelivered then some .receipt
    else none

/-- Backdoor `query` output of `fcomVal` in state `s`. -/
def valComBackdoorView {E : Type} : ValComState E → Option (ValComOutput E)
  | .idle => none
  | .active v ph => if ph.opened then some (.opened v) else some .receipt

/-- Apply `openCom` to a `ValComState`. -/
def valComApplyOpen {E : Type} : ValComState E → ValComState E
  | .idle => .idle
  | .active v ph => .active v { ph with opened := true }

/-- Apply backdoor `deliverCommit` to a `ValComState`. -/
def valComApplyDeliverCommit {E : Type} : ValComState E → ValComState E
  | .idle => .idle
  | .active v ph => .active v { ph with recDelivered := true }

/-- Apply backdoor `deliverOpen` to a `ValComState`. -/
def valComApplyDeliverOpen {E : Type} : ValComState E → ValComState E
  | .idle => .idle
  | .active v ph =>
    if ph.opened && ph.recDelivered then .active v { ph with openDelivered := true }
    else .active v ph

/-- Pure party-port transition of `fcomVal sender E`, shared with simulators that emulate it
internally. -/
def valComStepInput {E : Type} (sender i : Fin 2) (x : ValComInput E) (s : ValComState E) :
    Option (ValComOutput E) × ValComState E :=
  if i = sender then
    match x, s with
    | .commit v, .idle => (none, .committed v false)
    | .openCom, s => (none, valComApplyOpen s)
    | _, _ => (none, s)
  else
    match x with
    | .query => (valComReceiverView s, s)
    | _ => (none, s)

/-- Pure backdoor transition of `fcomVal sender E`, shared with simulators that emulate it
internally. -/
def valComStepBackdoor {E : Type} (q : CommitmentBackdoor) (s : ValComState E) :
    Option (ValComOutput E) × ValComState E :=
  match q with
  | .query => (valComBackdoorView s, s)
  | .deliverCommit => (none, valComApplyDeliverCommit s)
  | .deliverOpen => (none, valComApplyDeliverOpen s)

/-- Pure routed-network transition of `corruptRouter C (fcomVal sender E)`: party-port inputs act
via `valComStepInput` only for `i ∈ C`, and backdoor queries act via `valComStepBackdoor`. -/
def valComStepRouted {E : Type} (sender : Fin 2) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor) (s : ValComState E) :
    RoutedNetR (ValComOutput E) (Option (ValComOutput E)) × ValComState E :=
  match q with
  | .inl (i, cx) =>
    if i ∈ C then
      let res := valComStepInput sender i cx s
      (.inl res.1, res.2)
    else (.inl none, s)
  | .inr bq =>
    let res := valComStepBackdoor bq s
    (.inr res.1, res.2)

/-- Ideal two-party value-commitment functionality $\mathcal{F}_{\mathrm{com}}$ over values in `E`
([CanettiFischlin2001], Figure 2), parameterized by committer `sender : Fin 2`. -/
def fcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure (valComStepInput sender i x s)
  onBackdoor q s := pure (valComStepBackdoor q s)

/-- `fcomVal` is deterministic and makes zero oracle calls per activation. -/
theorem fcomVal_isBounded (sender : Fin 2) (E : Type) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fcomVal sender E).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fcomVal` has polynomial call budget `0`. -/
theorem fcomVal_polyBounded (sender : Fin 2) (E : Type) :
    (fcomVal sender E).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]; exact fcomVal_isBounded sender E κ C

/-- Routing static corruptions around `fcomVal` still makes zero oracle calls per activation. -/
theorem corruptRouter_fcomVal_isBounded (sender : Fin 2) (E : Type)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((fcomVal sender E).toProtocol κ C)).IsBounded 0 :=
  corruptRouter_isBounded_zero C _ (fcomVal_isBounded sender E κ C)

/-- Adversaries (and simulators) facing `fcomVal sender E`. -/
abbrev FcomValAdversary (E AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 (ValComInput E) (ValComOutput E) CommitmentBackdoor (Option (ValComOutput E))
    AdvQ AdvR

/-! ### Ideal two-party language-membership zero-knowledge functionality `fzkMembership` -/

/-- Party inputs to `fzkMembership`: prover `0` submits `prove x w`, verifier `1` polls `query`. -/
inductive ZKInput (X W : Type) : Type
  | prove (x : X) (w : W)
  | query
  deriving DecidableEq, Repr

/-- Party output of `fzkMembership`: verifier `1` receives `verified x` once `x` is proved and
delivered. -/
inductive ZKOutput (X : Type) : Type
  | verified (x : X)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fzkMembership`: `query` leaks `stmt`, `corruptProve x` lets corrupted
prover `0` record `x` iff `∃ w, R w x` (language membership, without submitting a witness), and
`deliver` authorizes output delivery to verifier `1`. -/
inductive ZKBackdoor (X : Type) : Type
  | query
  | corruptProve (x : X)
  | deliver
  deriving DecidableEq, Repr

/-- Internal state of `fzkMembership`. The witness `w : W` is never stored (structural witness
hiding). -/
structure ZKState (X : Type) : Type where
  /-- Whether prover `0` is statically corrupted (`0 ∈ C`). -/
  corrupt0 : Bool := false
  /-- The unique proved statement, if any. -/
  stmt : Option X := none
  /-- Whether the simulator has authorized delivery to verifier `1`. -/
  delivered : Bool := false
  deriving DecidableEq, Repr

open Classical in
/-- Ideal single-session two-party language-membership UC zero-knowledge functionality for
$L_R = \{x \mid \exists w,\, R\, w\, x\}$ in the static-corruption UC model ([Canetti2020]).
Honest prover `0` records `some x` on `prove x w` iff `stmt = none ∧ R w x`; corrupted prover `0`
records `some x` via `corruptProve x` iff `stmt = none ∧ ∃ w, R w x` (classically checking
membership rather than requiring the simulator to submit a witness); verifier `1` reads
`some (.verified x)` on `query` once `deliver` has been sent.

Unlike Canetti's witness-submission $\mathcal{F}_{\mathrm{zk}}$ (which demands straight-line
witness extraction for a corrupted prover), `fzkMembership` is this library's membership-only
variant. -/
noncomputable def fzkMembership {W X : Type} (R : W → X → Prop) :
    IdealFunctionality 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) where
  State := ZKState X
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  onInput i inp s :=
    if i = 0 then
      match inp with
      | .prove x w =>
        if s.stmt.isNone then
          if R w x then pure (none, { s with stmt := some x }) else pure (none, s)
        else pure (none, s)
      | .query => pure (none, s)
    else
      match inp with
      | .query => if s.delivered then pure (s.stmt.map .verified, s) else pure (none, s)
      | .prove _ _ => pure (none, s)
  onBackdoor q s :=
    match q with
    | .query => pure (s.stmt, s)
    | .corruptProve x =>
      if s.corrupt0 && s.stmt.isNone then
        if ∃ w, R w x then pure (none, { s with stmt := some x }) else pure (none, s)
      else pure (none, s)
    | .deliver =>
      if s.stmt.isSome then pure (none, { s with delivered := true }) else pure (none, s)

/-- `fzkMembership R` makes zero oracle calls per activation. -/
theorem fzkMembership_isBounded {W X : Type} (R : W → X → Prop) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fzkMembership R).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, inp⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run]
  · by_cases hi : i = 0 <;> cases inp <;> simp only [hi, ↓reduceIte] <;>
      (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases q <;> dsimp only <;> (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fzkMembership R` has polynomial call budget `0`. -/
theorem fzkMembership_polyBounded {W X : Type} (R : W → X → Prop) :
    (fzkMembership R).toProtocol.PolyBounded 0 :=
  fun κ C => by rw [Polynomial.eval_zero]; exact fzkMembership_isBounded R κ C

/-- Routing static corruptions around `fzkMembership R` still makes zero oracle calls per
activation. -/
theorem corruptRouter_fzkMembership_isBounded {W X : Type} (R : W → X → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((fzkMembership R).toProtocol κ C)).IsBounded 0 :=
  corruptRouter_isBounded_zero C _ (fzkMembership_isBounded R κ C)

/-- Every activation of `fzkMembership R` preserves language membership of any recorded statement
(`s.stmt = some x → ∃ w, R w x`). -/
theorem fzkMembership_soundness_invariant {W X : Type} (R : W → X → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) (q : (Fin 2 × ZKInput X W) ⊕ ZKBackdoor X) (s : ZKState X)
    (hs : ∀ x, s.stmt = some x → ∃ w, R w x)
    {r : protocolSpec 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) q} {s' : ZKState X}
    (hmem : (r, s') ∈
      (Machine.closeEval ((((fzkMembership R).toProtocol κ C).handle q).run s)).support) :
    ∀ x, s'.stmt = some x → ∃ w, R w x := by
  rcases q with ⟨i, inp⟩ | q <;>
    dsimp only [IdealFunctionality.toProtocol, fzkMembership, StateT.run] at hmem
  · by_cases hi : i = 0 <;> cases inp <;> simp only [hi, ↓reduceIte] at hmem
    · split_ifs at hmem with h1 h2
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; intro x hx
      · exact Option.some.inj hx ▸ ⟨_, h2⟩
      all_goals exact hs x hx
    all_goals
      try split_ifs at hmem
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact hs
  · cases q <;> dsimp only at hmem
    · erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩; exact hs
    · split_ifs at hmem with h1 h2
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; intro x hx
      · exact Option.some.inj hx ▸ h2
      all_goals exact hs x hx
    · split_ifs at hmem
      all_goals
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩; exact hs

/-- When prover `0` is honest (`s.corrupt0 = false`), `ZKBackdoor.corruptProve` leaves
`fzkMembership`'s state unchanged. -/
theorem fzkMembership_onBackdoor_corruptProve_of_false {W X : Type} (R : W → X → Prop)
    (x : X) (s : ZKState X) (h0 : s.corrupt0 = false) :
    ((fzkMembership R).onBackdoor (.corruptProve x)).run s = pure (none, s) := by
  dsimp only [fzkMembership, StateT.run]
  simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Adversaries (and simulators) facing `fzkMembership`. -/
abbrev FzkMembershipAdversary (X W AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) AdvQ AdvR

end Cslib.Crypto.Protocols.UC

end
