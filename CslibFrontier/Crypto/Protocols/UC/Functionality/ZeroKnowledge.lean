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
* `fzk R`: ideal single-session two-party UC zero-knowledge functionality
  $\mathcal{F}_{\mathrm{zk}}^R$ for language membership $L_R = \{x \mid \exists w,\, R\, w\, x\}$
  (Canetti 2001, Section 6.2; [Canetti2020]), with prover `0` and verifier `1`. An honest prover
  submits `(x, w)` and is ignored unless `R w x` holds; a corrupted prover's simulator submits
  `ZKBackdoor.corruptProve x`, which records `some x` iff `∃ w, R w x`. The witness is never
  stored in `ZKState`. This models UC zero-knowledge for language membership rather than
  straight-line UC proof of knowledge.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ValComInput`, `Cslib.Crypto.Protocols.UC.ValComOutput`,
  `Cslib.Crypto.Protocols.UC.ValComState`, `Cslib.Crypto.Protocols.UC.fcomVal`,
  `Cslib.Crypto.Protocols.UC.FcomValAdversary`.
* `Cslib.Crypto.Protocols.UC.ZKInput`, `Cslib.Crypto.Protocols.UC.ZKOutput`,
  `Cslib.Crypto.Protocols.UC.ZKBackdoor`, `Cslib.Crypto.Protocols.UC.ZKState`,
  `Cslib.Crypto.Protocols.UC.fzk`, `Cslib.Crypto.Protocols.UC.FzkAdversary`.

## Main results

* `Cslib.Crypto.Protocols.UC.fcomVal_isBounded`, `Cslib.Crypto.Protocols.UC.fcomVal_polyBounded`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_fcomVal_isBounded`.
* `Cslib.Crypto.Protocols.UC.fzk_isBounded`, `Cslib.Crypto.Protocols.UC.fzk_polyBounded`,
  `Cslib.Crypto.Protocols.UC.corruptRouter_fzk_isBounded`,
  `Cslib.Crypto.Protocols.UC.fzk_soundness_invariant`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: Figure 2.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities; $\mathcal{F}_{\mathrm{zk}}$ follows Canetti (2001), Section 6.2.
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

/-- Ideal two-party value-commitment functionality $\mathcal{F}_{\mathrm{com}}$ over values in `E`
([CanettiFischlin2001], Figure 2), parameterized by committer `sender : Fin 2`. -/
def fcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s :=
    if i = sender then
      match x, s with
      | .commit v, .idle => pure (none, .committed v false)
      | .openCom, .active v ph => pure (none, .active v { ph with opened := true })
      | _, _ => pure (none, s)
    else
      match x with
      | .query => pure (valComReceiverView s, s)
      | _ => pure (none, s)
  onBackdoor q s :=
    match q with
    | .query => pure (valComBackdoorView s, s)
    | .deliverCommit => pure (none, valComApplyDeliverCommit s)
    | .deliverOpen => pure (none, valComApplyDeliverOpen s)

/-- `fcomVal` is deterministic and makes zero oracle calls per activation. -/
theorem fcomVal_isBounded (sender : Fin 2) (E : Type) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fcomVal sender E).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · dsimp only [IdealFunctionality.toProtocol, fcomVal, StateT.run]
    split_ifs <;> cases x <;> cases s <;> exact OracleComp.IsCostBounded.pure _ 0
  · dsimp only [IdealFunctionality.toProtocol, fcomVal, StateT.run]
    cases q <;> exact OracleComp.IsCostBounded.pure _ 0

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

/-! ### Ideal two-party zero-knowledge functionality `fzk` -/

/-- Party inputs to `fzk`: prover `0` submits `prove x w`, verifier `1` polls `query`. -/
inductive ZKInput (X W : Type) : Type
  | prove (x : X) (w : W)
  | query
  deriving DecidableEq, Repr

/-- Party output of `fzk`: verifier `1` receives `verified x` once `x` is proved and delivered. -/
inductive ZKOutput (X : Type) : Type
  | verified (x : X)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fzk`: `query` leaks `stmt`, `corruptProve x` lets corrupted prover `0`
record `x` iff `∃ w, R w x`, and `deliver` authorizes output delivery to verifier `1`. -/
inductive ZKBackdoor (X : Type) : Type
  | query
  | corruptProve (x : X)
  | deliver
  deriving DecidableEq, Repr

/-- Internal state of `fzk`. The witness `w : W` is never stored (structural witness hiding). -/
structure ZKState (X : Type) : Type where
  /-- Whether prover `0` is statically corrupted (`0 ∈ C`). -/
  corrupt0 : Bool := false
  /-- The unique proved statement, if any. -/
  stmt : Option X := none
  /-- Whether the simulator has authorized delivery to verifier `1`. -/
  delivered : Bool := false
  deriving DecidableEq, Repr

open Classical in
/-- Ideal single-session two-party UC Zero-Knowledge functionality for language membership
$L_R = \{x \mid \exists w,\, R\, w\, x\}$ (Canetti 2001, Section 6.2; [Canetti2020]). Honest prover
`0` records `some x` on `prove x w` iff `stmt = none ∧ R w x`; corrupted prover `0` records `some x`
via `corruptProve x` iff `stmt = none ∧ ∃ w, R w x`; verifier `1` reads `some (.verified x)` on
`query` once `deliver` has been sent. -/
noncomputable def fzk {W X : Type} (R : W → X → Prop) :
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

/-- `fzk R` makes zero oracle calls per activation. -/
theorem fzk_isBounded {W X : Type} (R : W → X → Prop) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fzk R).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, inp⟩ | q <;> dsimp only [IdealFunctionality.toProtocol, fzk, StateT.run]
  · by_cases hi : i = 0 <;> cases inp <;> simp only [hi, ↓reduceIte] <;>
      (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases q <;> dsimp only <;> (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fzk R` has polynomial call budget `0`. -/
theorem fzk_polyBounded {W X : Type} (R : W → X → Prop) : (fzk R).toProtocol.PolyBounded 0 :=
  fun κ C => by rw [Polynomial.eval_zero]; exact fzk_isBounded R κ C

/-- Routing static corruptions around `fzk R` still makes zero oracle calls per activation. -/
theorem corruptRouter_fzk_isBounded {W X : Type} (R : W → X → Prop)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((fzk R).toProtocol κ C)).IsBounded 0 :=
  corruptRouter_isBounded_zero C _ (fzk_isBounded R κ C)

/-- Every activation of `fzk R` preserves language membership of any recorded statement
(`s.stmt = some x → ∃ w, R w x`). -/
theorem fzk_soundness_invariant {W X : Type} (R : W → X → Prop) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ZKInput X W) ⊕ ZKBackdoor X) (s : ZKState X)
    (hs : ∀ x, s.stmt = some x → ∃ w, R w x)
    {r : protocolSpec 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) q} {s' : ZKState X}
    (hmem : (r, s') ∈
      (Machine.closeEval ((((fzk R).toProtocol κ C).handle q).run s)).support) :
    ∀ x, s'.stmt = some x → ∃ w, R w x := by
  rcases q with ⟨i, inp⟩ | q <;> dsimp only [IdealFunctionality.toProtocol, fzk, StateT.run] at hmem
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

/-- When prover `0` is honest (`s.corrupt0 = false`), `ZKBackdoor.corruptProve` leaves `fzk`'s
state unchanged. -/
theorem fzk_onBackdoor_corruptProve_of_false {W X : Type} (R : W → X → Prop)
    (x : X) (s : ZKState X) (h0 : s.corrupt0 = false) :
    ((fzk R).onBackdoor (.corruptProve x)).run s = pure (none, s) := by
  dsimp only [fzk, StateT.run]
  simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Adversaries (and simulators) facing `fzk`. -/
abbrev FzkAdversary (X W AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 (ZKInput X W) (ZKOutput X) (ZKBackdoor X) (Option X) AdvQ AdvR

end Cslib.Crypto.Protocols.UC

end
