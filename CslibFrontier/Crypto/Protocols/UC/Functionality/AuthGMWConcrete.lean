/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.WordInterfaceConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Call-Budget, Runtime, Invariant, and Sharpness Bounds for `fAuthGMW`

Original library infrastructure (no cited external theorem) equipping the `n`-party ideal
authenticated committed-wire-share functionality `fAuthGMW n cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean`) with concrete resource bounds,
monotonicity and composition helpers, execution invariants, zero-error security guarantees, and
sharpness witnesses in the static-corruption, pull-only UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`, `#11047`, `#1212`):

1. **Execution call budgets & `fAuthGMW`-hybrid composition (`execMachine_fAuthGMW_isBounded`,
   `fAuthGMW_compose_indistinguishableWithin`):**
   `corruptRouter C ((fAuthGMW n cap).toProtocol κ C)` adds `0` oracle/coin calls per activation,
   leaving `execMachine (fAuthGMW n cap).toProtocol A κ C` at the adversary's exact budget `tA`.
   Any call-bounded dummy-adversary realization `(π, S_D, ε)` of `fAuthGMW n cap` composes with any
   `qρ`-bounded `fAuthGMW`-hybrid protocol `ρ` (such as `maliciousGMWAuthHybrid`) with explicit
   simulator call budget `ucCompSimBound (qD κ + 1) (qA κ)` and composed error
   `ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`.
2. **Certified binary word ports & `RuntimeBudget` bounds (`authGMWPartyPort`, `authGMWBackPort`,
   `authGMWIdealNetPort`, `execReplyBoundedOn_fAuthGMW_dummy`,
   `fAuthGMW_compose_runtime_concreteEmulates`):**
   Every party reply fits in `4` bits (`length_authGMWPartyPort_reply_le`) and every backdoor reply
   fits in `authGMWBackReplyBound n = 3 * n + 11` bits, independently of `κ` and `cap κ`, giving
   constant `ExecReplyBoundedOn` certificates and `RuntimeBudget` `ConcreteWitness` /
   `ConcreteEmulates` lifts for `fAuthGMW`-hybrid compositions.
3. **Capacity and state monotonicity (`exec_fAuthGMW_eq_of_cap_le`,
   `fAuthGMW_cap_indistinguishableWithin`, `fAuthGMW_cap_runtime_concreteWitness`,
   `execMachine_fAuthGMW_monotone`):**
   Every execution grows `wireCmd`, `inputVal`, `openVote`, `opened`, `wires`, and `aborted`
   monotonically. Whenever `cap₁ κ ≤ cap₂ κ` and queries stay strictly below `cap₁ κ`
   (`AuthGMWWithinCap`), `fAuthGMW n cap₁` and `fAuthGMW n cap₂` yield identical executions (`0`
   advantage in `Game.IndistinguishableWithin` and `RuntimeBudget` `ConcreteWitness`).
4. **Execution invariants, `0`-error consensus & pre-opening privacy (`execMachine_fAuthGMW_inv`,
   `fAuthGMW_consensus_succWithin`, `exec_fAuthGMW_mapInput_eq`,
   `fAuthGMW_preOpen_indistinguishableWithin`):**
   Every defined or opened wire carries `< cap κ`, unanimous party agreement, and consistent
   `evalWireOp` evaluation (`Game.SuccWithin` error `0` for `authGMWConsensusGame`), and when an
   honest party `i₀ ∉ C` never votes `.openTo`, rewriting `.commitInput` bits preserves executions
   identically (`Game.IndistinguishableWithin` error `0` over arbitrary `A`, `Resource`,
   `Within`).
5. **Sharpness & separation witnesses:**
   `5`-query capacity probe `authGMWCapProbe` (exact advantage `1` separating `cap = 0` from
   `cap = 1`), `5`-query opening-privacy probe `authGMWOpenProbe` (advantage `1` once
   `AuthGMWNoOpenVote` is omitted), `3`-query consensus break `authGMWConsensusAttack` against
   unchecked opening delivery `fAuthGMWUncheckedMonitor` (`succProbability = 1`), and exact `3`
   vs. `4`-bit party reply-truncation collision (`authGMWPartyPort_reply_sharp`).

## Scope and model conventions

Results live in the static-corruption, fixed-`n`-party, pull-only UC execution model
(`Execution.lean`, `ConcreteCalls.lean`, `RuntimeConcrete.lean`); no equivalence to ITM UC
([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWPartyPort`, `Cslib.Crypto.Protocols.UC.authGMWBackPort`,
  `Cslib.Crypto.Protocols.UC.authGMWIdealNetPort`: certified polynomial-time binary `WordPort`
  presentations for `fAuthGMW`.
* `Cslib.Crypto.Protocols.UC.authGMWDummyReplyBound`,
  `Cslib.Crypto.Protocols.UC.authGMWRuntimeProfile`: uniform reply-length cap and `RuntimeBudget`
  profile.
* `Cslib.Crypto.Protocols.UC.AuthGMWState.Le`, `Cslib.Crypto.Protocols.UC.AuthGMWExecInv`,
  `Cslib.Crypto.Protocols.UC.AuthGMWNetWireBound`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWithinCap`: state monotonicity, reachable invariants, and
  wire-ID capacity admission predicates.
* `Cslib.Crypto.Protocols.UC.fAuthGMWMonitor`, `Cslib.Crypto.Protocols.UC.authGMWConsensusGame`,
  `Cslib.Crypto.Protocols.UC.mapAuthGMWInputEnv`,
  `Cslib.Crypto.Protocols.UC.AuthGMWNoOpenVote`: monitored consensus game and pre-opening privacy
  transform.
* `Cslib.Crypto.Protocols.UC.authGMWCapProbe`, `Cslib.Crypto.Protocols.UC.authGMWOpenProbe`,
  `Cslib.Crypto.Protocols.UC.fAuthGMWUncheckedMonitor`,
  `Cslib.Crypto.Protocols.UC.authGMWConsensusAttack`: concrete sharpness and separation witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.corruptRouter_fAuthGMW_isBounded`,
  `Cslib.Crypto.Protocols.UC.execMachine_fAuthGMW_isBounded`,
  `Cslib.Crypto.Protocols.UC.execMachine_fAuthGMW_polyBounded`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_compose_indistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.length_authGMWPartyPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_authGMWBackPort_reply_le`,
  `Cslib.Crypto.Protocols.UC.execReplyBoundedOn_fAuthGMW_dummy`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_compose_runtime_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_compose_runtime_concreteEmulates`.
* `Cslib.Crypto.Protocols.UC.execMachine_fAuthGMW_monotone`,
  `Cslib.Crypto.Protocols.UC.exec_fAuthGMW_eq_of_cap_le`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_cap_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_cap_runtime_concreteWitness`.
* `Cslib.Crypto.Protocols.UC.execMachine_fAuthGMW_inv`,
  `Cslib.Crypto.Protocols.UC.authGMWConsensusGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_consensus_succWithin`,
  `Cslib.Crypto.Protocols.UC.exec_fAuthGMW_mapInput_eq`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_preOpen_indistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.authGMWCapProbe_separates`,
  `Cslib.Crypto.Protocols.UC.authGMWOpenProbe_separates`,
  `Cslib.Crypto.Protocols.UC.authGMWConsensusAttack_wins_unchecked`,
  `Cslib.Crypto.Protocols.UC.authGMWPartyPort_reply_sharp`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  ideal SFE and concrete security context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3: multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Execution call-budget bounds and hybrid composition -/

section CallBudgets

/-- `corruptRouter C ((fAuthGMW n cap).toProtocol κ C)` makes `0` oracle or coin calls per
activation. -/
theorem corruptRouter_fAuthGMW_isBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (corruptRouter C ((fAuthGMW n cap).toProtocol κ C)).IsBounded 0 :=
  isBounded_routeCorrupt C (fAuthGMW_isBounded n cap κ C)

/-- `execMachine (fAuthGMW n cap).toProtocol A κ C` adds `0` calls to adversary `A`'s per-step
call budget `tA`. -/
theorem execMachine_fAuthGMW_isBounded {AdvQ AdvR : Type} (n : ℕ) (cap : ℕ → ℕ)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR}
    {κ tA : ℕ} {C : Finset (Fin n)} (hA : (A κ C).IsBounded tA) :
    (execMachine (fAuthGMW n cap).toProtocol A κ C).IsBounded tA := by
  simpa using isBounded_execMachine (fAuthGMW_isBounded n cap κ C) hA

/-- Polynomial call-budget preservation for `execMachine (fAuthGMW n cap).toProtocol A`. -/
theorem execMachine_fAuthGMW_polyBounded {AdvQ AdvR : Type} (n : ℕ) (cap : ℕ → ℕ)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR}
    {pA : Polynomial ℕ} (hA : ∀ κ C, (A κ C).IsBounded (pA.eval κ)) (κ : ℕ)
    (C : Finset (Fin n)) :
    (execMachine (fAuthGMW n cap).toProtocol A κ C).IsBounded (pA.eval κ) :=
  execMachine_fAuthGMW_isBounded n cap (hA κ C)

/-- **Concrete `ucWithinCalls` composition helper for `fAuthGMW`-hybrid protocols:** if `π`
concretely realizes `fAuthGMW n cap` against `dummyAdversary` with simulator `S_D` (budget `qD`) and
error `ε`, then composing `π` inside any `fAuthGMW`-hybrid protocol `ρ` (budget `qρ`) against any
adversary `A` (budget `qA`) yields a simulator of budget `ucCompSimBound (qD κ + 1) (qA κ)` and
composed distinguishing error `ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem fAuthGMW_compose_indistinguishableWithin
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR NQ₁ NR₁ : Type} (cap : ℕ → ℕ)
    {ρ : HybridProtocol n In Out NetQ NetR (AuthGMWInput n) AuthGMWOutput}
    {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ₁ NR₁}
    {S_D : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ₁) (RoutedNetR AuthGMWOutput NR₁)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π)
      (ucGame (fAuthGMW n cap).toProtocol S_D) ucWithinCalls ε)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (AuthGMWInput n) NQ₁)
      (NetR ⊕ RoutedNetR AuthGMWOutput NR₁) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim (hybridSim S_D) A) κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A)
        (ucGame (UC.compose ρ (fAuthGMW n cap).toProtocol) (compSim (hybridSim S_D) A))
        ucWithinCalls (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  compose_indistinguishableWithin hρ hSD hReal A hA

end CallBudgets

/-! ### 2. Certified word ports, constant reply bounds, and `RuntimeBudget` composition -/

section WordPorts

private def authGMWGateOpEquiv :
    AuthGMWGateOp ≃ Bool ⊕ (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))) where
  toFun
    | .const b => .inl b
    | .not w₁ => .inr (.inl w₁)
    | .xor w₁ w₂ => .inr (.inr (.inl (w₁, w₂)))
    | .and w₁ w₂ => .inr (.inr (.inr (w₁, w₂)))
  invFun
    | .inl b => .const b
    | .inr (.inl w₁) => .not w₁
    | .inr (.inr (.inl (w₁, w₂))) => .xor w₁ w₂
    | .inr (.inr (.inr (w₁, w₂))) => .and w₁ w₂
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | (w₁ | (⟨w₁, w₂⟩ | ⟨w₁, w₂⟩)) <;> rfl

private def authGMWWireOpEquiv (n : ℕ) : AuthGMWWireOp n ≃ Fin n ⊕ AuthGMWGateOp where
  toFun
    | .input owner => .inl owner
    | .gate op => .inr op
  invFun
    | .inl owner => .input owner
    | .inr op => .gate op
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def authGMWInputEquiv (n : ℕ) :
    AuthGMWInput n ≃ (ℕ × Fin n × Bool) ⊕ ((ℕ × AuthGMWGateOp) ⊕ ((ℕ × Fin n) ⊕ (ℕ ⊕ ℕ))) where
  toFun
    | .commitInput w owner b => .inl (w, owner, b)
    | .gate w op => .inr (.inl (w, op))
    | .openTo w r => .inr (.inr (.inl (w, r)))
    | .queryWire w => .inr (.inr (.inr (.inl w)))
    | .queryOpen w => .inr (.inr (.inr (.inr w)))
  invFun
    | .inl (w, owner, b) => .commitInput w owner b
    | .inr (.inl (w, op)) => .gate w op
    | .inr (.inr (.inl (w, r))) => .openTo w r
    | .inr (.inr (.inr (.inl w))) => .queryWire w
    | .inr (.inr (.inr (.inr w))) => .queryOpen w
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨w, owner, b⟩ | ⟨w, op⟩ | ⟨w, r⟩ | w | w <;> rfl

/-- Bijective payload representation of `AuthGMWOutput` as `Option (Option Bool)` (`none` for
`.wireReady`, `some none` for `.aborted`, `some (some b)` for `.opened b`). -/
@[expose] port_equiv AuthGMWOutput.equivOptionOptionBool :
    AuthGMWOutput ≃ Option (Option Bool) where
  | .wireReady <=> none
  | .aborted <=> some none
  | .opened b <=> some (some b)

private def authGMWBackQEquiv (n : ℕ) :
    AuthGMWBackQ n ≃
      Option (((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n)) ⊕ ((ℕ × AuthGMWWireOp n) ⊕ (ℕ × Fin n))) where
  toFun
    | .abort => none
    | .queryWire w op => some (.inl (.inl (w, op)))
    | .queryOpen w r => some (.inl (.inr (w, r)))
    | .deliverWire w op => some (.inr (.inl (w, op)))
    | .deliverOpen w r => some (.inr (.inr (w, r)))
  invFun
    | none => .abort
    | some (.inl (.inl (w, op))) => .queryWire w op
    | some (.inl (.inr (w, r))) => .queryOpen w r
    | some (.inr (.inl (w, op))) => .deliverWire w op
    | some (.inr (.inr (w, r))) => .deliverOpen w r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | ((⟨w, op⟩ | ⟨w, r⟩) | (⟨w, op⟩ | ⟨w, r⟩)) <;> rfl

/-- Fixed-arity Boolean tuple type matching right-nested binary products for `Fin n → Bool`. -/
private def FinBoolTuple : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × FinBoolTuple k

private def finBoolTupleEquiv : (n : ℕ) → (Fin n → Bool) ≃ FinBoolTuple n
  | 0 =>
    { toFun := fun _ => ()
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun u => by cases u; rfl }
  | k + 1 =>
    { toFun := fun f => (f 0, (finBoolTupleEquiv k).toFun (fun j => f j.succ))
      invFun := fun p => Fin.cases p.1 ((finBoolTupleEquiv k).invFun p.2)
      left_inv := fun f => funext fun i => by
        refine Fin.cases rfl (fun j => ?_) i
        simp only
        exact congrFun ((finBoolTupleEquiv k).left_inv (fun j' => f j'.succ)) j
      right_inv := fun ⟨b, t⟩ => Prod.ext rfl (by simp) }

private def finBoolTupleEnc : (n : ℕ) → FinBoolTuple n ↪ List Bool
  | 0 => encUnit
  | k + 1 => encProd encBool (finBoolTupleEnc k)

private def finBoolTupleDecoder : (n : ℕ) → Decoder (finBoolTupleEnc n)
  | 0 => Decoder.unit
  | k + 1 => Decoder.bool.pair (finBoolTupleDecoder k)

private theorem length_finBoolTupleEnc_le :
    ∀ (n : ℕ) (x : FinBoolTuple n), (finBoolTupleEnc n x).length ≤ 3 * n
  | 0, () => by decide
  | k + 1, (b, t) => by
    have hk := length_finBoolTupleEnc_le k t
    have hd : (delimit (encBool b)).length = 3 := by cases b <;> decide
    calc ((finBoolTupleEnc (k + 1)) (b, t)).length
        = (delimit (encBool b)).length + (finBoolTupleEnc k t).length :=
          length_encProd encBool (finBoolTupleEnc k) (b, t)
      _ = 3 + (finBoolTupleEnc k t).length := by rw [hd]
      _ ≤ 3 * (k + 1) := by omega

private def authGMWBackREquiv (n : ℕ) :
    AuthGMWBackR n ≃
      Option (((Bool × Bool) × FinBoolTuple n) ⊕ ((Bool × Bool) × FinBoolTuple n)) where
  toFun
    | .ack => none
    | .wireStatus votes def_ ab => some (.inl ((def_, ab), (finBoolTupleEquiv n) votes))
    | .openStatus votes op ab => some (.inr ((op, ab), (finBoolTupleEquiv n) votes))
  invFun
    | none => .ack
    | some (.inl ((def_, ab), votes)) => .wireStatus ((finBoolTupleEquiv n).symm votes) def_ ab
    | some (.inr ((op, ab), votes)) => .openStatus ((finBoolTupleEquiv n).symm votes) op ab
  left_inv x := by cases x <;> simp
  right_inv x := by rcases x with _ | (⟨⟨d, a⟩, v⟩ | ⟨⟨o, a⟩, v⟩) <;> simp

private def authGMWGateOpDecoder :=
  (Decoder.bool.sum (Decoder.nat.sum ((Decoder.nat.pair Decoder.nat).sum
    (Decoder.nat.pair Decoder.nat)))).mapEquiv authGMWGateOpEquiv

private def authGMWWireOpDecoder (n : ℕ) [NeZero n] :=
  ((WordPort.finDecoder n).sum authGMWGateOpDecoder).mapEquiv (authGMWWireOpEquiv n)

/-- Certified binary word port for `fAuthGMW` party interactions (`Fin n × AuthGMWInput n` to
`Option AuthGMWOutput`, requiring `n ≥ 1` via `[NeZero n]`). Every party reply encodes in at most
`4` bits. -/
def authGMWPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × AuthGMWInput n) (Option AuthGMWOutput) :=
  let dIn : Decoder _ :=
    ((Decoder.nat.pair ((WordPort.finDecoder n).pair Decoder.bool)).sum
      ((Decoder.nat.pair authGMWGateOpDecoder).sum
        ((Decoder.nat.pair (WordPort.finDecoder n)).sum (Decoder.nat.sum Decoder.nat)))).mapEquiv
      (authGMWInputEquiv n)
  let dOut : Decoder _ :=
    (Decoder.option (Decoder.option Decoder.bool)).mapEquiv AuthGMWOutput.equivOptionOptionBool
  WordPort.party (WordPort.ofDecoder dIn dOut)

/-- Certified binary word port for the `fAuthGMW` backdoor (`AuthGMWBackQ n` to
`AuthGMWBackR n`). Every backdoor reply encodes in at most `3 * n + 11` bits. -/
def authGMWBackPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWBackQ n) (AuthGMWBackR n) :=
  let dBranch := Decoder.pair Decoder.nat (authGMWWireOpDecoder n) |>.sum
    (Decoder.pair Decoder.nat (WordPort.finDecoder n))
  let dQ : Decoder _ := (Decoder.option (dBranch.sum dBranch)).mapEquiv (authGMWBackQEquiv n)
  let dStatus := (Decoder.bool.pair Decoder.bool).pair (finBoolTupleDecoder n)
  let dR : Decoder _ := (Decoder.option (dStatus.sum dStatus)).mapEquiv (authGMWBackREquiv n)
  WordPort.ofDecoder dQ dR

/-- Certified routed ideal network word port for `fAuthGMW n cap`. -/
def authGMWIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  WordPort.sum (authGMWPartyPort n) (authGMWBackPort n)

/-- Constant encoded reply-length bound `3 * n + 11` for `authGMWBackPort n`. -/
@[expose] def authGMWBackReplyBound (n : ℕ) : ℕ := 3 * n + 11

/-- Constant encoded reply-length bound `3 * n + 12` for `authGMWIdealNetPort n` / `dummyAdversary`.
-/
@[expose] def authGMWDummyReplyBound (n : ℕ) : ℕ := authGMWBackReplyBound n + 1

/-- Every reply of `authGMWPartyPort n` encodes in at most `4` bits (`none ↦ []`,
`some .wireReady ↦ [true]`, `some .aborted ↦ [true, true]`, `some (.opened b) ↦ [true, true, true,
b]`). -/
theorem length_authGMWPartyPort_reply_le (n : ℕ) [NeZero n] (r : Option AuthGMWOutput) :
    ((authGMWPartyPort n).reply r).length ≤ 4 := by
  simp only [authGMWPartyPort, WordPort.party, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, encSilentOption]
  rcases r with _ | (_ | b | _)
  · decide
  · decide
  · cases b <;> decide
  · decide

/-- Every reply of `authGMWBackPort n` encodes in at most `3 * n + 11` bits, independently of `κ`
and `cap κ`. -/
theorem length_authGMWBackPort_reply_le (n : ℕ) [NeZero n] (r : AuthGMWBackR n) :
    ((authGMWBackPort n).reply r).length ≤ authGMWBackReplyBound n := by
  have hflags : ∀ a b : Bool, (delimit (delimit (encBool a) ++ encBool b)).length = 9 := by
    intro a b
    cases a <;> cases b <;> decide
  cases r with
  | ack =>
    simp [authGMWBackPort, WordPort.ofDecoder, authGMWBackREquiv, encSilentOption,
      authGMWBackReplyBound]
  | wireStatus votes def_ ab =>
    have hv := length_finBoolTupleEnc_le n (finBoolTupleEquiv n votes)
    have hf := hflags def_ ab
    simp only [authGMWBackPort, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, authGMWBackREquiv,
      Equiv.coe_fn_mk, encSilentOption_some, List.length_cons, encSum_inl, encProd_apply,
      List.length_append, authGMWBackReplyBound]
    omega
  | openStatus votes op ab =>
    have hv := length_finBoolTupleEnc_le n (finBoolTupleEquiv n votes)
    have hf := hflags op ab
    simp only [authGMWBackPort, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, authGMWBackREquiv,
      Equiv.coe_fn_mk, encSilentOption_some, List.length_cons, encSum_inr, encProd_apply,
      List.length_append, authGMWBackReplyBound]
    omega

/-- Uniform reply-length bound `authGMWDummyReplyBound n = 3 * n + 12` for
`authGMWIdealNetPort n`. -/
theorem length_authGMWIdealNetPort_reply_le (n : ℕ) [NeZero n]
    (r : RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :
    ((authGMWIdealNetPort n).reply r).length ≤ authGMWDummyReplyBound n := by
  rcases r with rP | rB
  · have hP := length_authGMWPartyPort_reply_le n rP
    simp only [authGMWIdealNetPort, WordPort.sum, encSum_inl, List.length_cons,
      authGMWDummyReplyBound, authGMWBackReplyBound]
    omega
  · have hB := length_authGMWBackPort_reply_le n rB
    simp only [authGMWIdealNetPort, WordPort.sum, encSum_inr, List.length_cons,
      authGMWDummyReplyBound]
    omega

/-- Unconditional `ExecReplyBoundedOn` certificate for any protocol `π` matching `fAuthGMW`'s
party interface against an arbitrary adversary `A` whose control port `ctl` has replies bounded by
`ctrlCap`. -/
theorem execReplyBoundedOn_fAuthGMW_of_control (n : ℕ) [NeZero n]
    {NetQ NetR AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
    (π : Protocol n (AuthGMWInput n) AuthGMWOutput NetQ NetR)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput NetQ NetR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {ctrlCap : ℕ}
    (hctl : ∀ r, (ctl.reply r).length ≤ ctrlCap) :
    Computational.ExecReplyBoundedOn (authGMWPartyPort n) ctl π A κ C (max 4 ctrlCap) :=
  Computational.execReplyBoundedOn_of_forall π A κ C fun q r => by
    rcases q with ⟨i, x⟩ | aq
    · exact (length_authGMWPartyPort_reply_le n r).trans (le_max_left 4 ctrlCap)
    · exact (hctl r).trans (le_max_right 4 ctrlCap)

/-- Unconditional `ExecReplyBoundedOn` certificate for `fAuthGMW n cap` against `dummyAdversary`
with uniform reply cap `authGMWDummyReplyBound n = 3 * n + 12`. -/
theorem execReplyBoundedOn_fAuthGMW_dummy (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin n)) :
    Computational.ExecReplyBoundedOn (authGMWPartyPort n) (authGMWIdealNetPort n)
      (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) κ C (authGMWDummyReplyBound n) := by
  have h := execReplyBoundedOn_fAuthGMW_of_control n (authGMWIdealNetPort n)
    (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) κ C (length_authGMWIdealNetPort_reply_le n)
  simpa [authGMWDummyReplyBound, authGMWBackReplyBound] using h

/-- Concrete `RuntimeBudget`-indexed profile for `(fAuthGMW n cap).toProtocol` on
`(authGMWPartyPort n, authGMWIdealNetPort n)`. -/
@[expose] def authGMWRuntimeProfile (n : ℕ) [NeZero n]
    (p : Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) (authGMWIdealNetPort n) p
    (fun _ => authGMWDummyReplyBound n)

/-- **Runtime-to-`ucWithinCalls` equivalence for `fAuthGMW` (`dummyAdversary`):** any environment
satisfying `WithinEnvControlTime` with `authGMWDummyReplyBound n ≤ replyCap` matches a
`2 * b.steps`-call `ucWithinCalls` environment identically across all `(C, z)` with
`z.length ≤ auxLen`. -/
theorem fAuthGMW_withinRuntime_of_withinEnvControlTime (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {κ replyCap auxLen : ℕ} {b : StageControlBudget}
    {Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))}
    (hZ : Computational.WithinEnvControlTime (authGMWPartyPort n) (authGMWIdealNetPort n)
      κ replyCap auxLen b Z)
    (hrc : authGMWDummyReplyBound n ≤ replyCap) :
    ∃ Z' : Environment n (AuthGMWInput n) AuthGMWOutput
        (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n)),
      (∀ C' z', ucWithinCalls κ (2 * b.steps) ⟨C', Z', z'⟩) ∧
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
      ∀ (C : Finset (Fin n)) (z : List Bool), z.length ≤ auxLen →
        (exec (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) C Z κ z).eval =
          (exec (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) C Z' κ z).eval := by
  obtain ⟨Z', hCalls, hExt, hEq⟩ :=
    Computational.exists_ucWithinCalls_equiv_of_withinEnvControlTime hZ hrc
  exact ⟨Z', hCalls, hExt, fun C z hz =>
    hEq C (fAuthGMW n cap).toProtocol (dummyAdversary n _ _) z hz
      (execReplyBoundedOn_fAuthGMW_dummy n cap κ C)⟩

/-- **Runtime-aware concrete witness for `fAuthGMW`-hybrid UC composition:** lifts a dummy
`ucWithinCalls` realization `(π, S_D, ε)` of `fAuthGMW n cap` through any `qρ`-bounded
`fAuthGMW`-hybrid protocol `ρ` against any `qA`-bounded adversary `A` onto
`ConcreteProfile.ofRuntime`, certifying both `ucCompSimBound (qD κ + 1) (qA κ)` and the composed
runtime error `ε κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))`. -/
theorem fAuthGMW_compose_runtime_concreteWitness
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR NQ₁ NR₁ : Type} (cap : ℕ → ℕ)
    {party : WordPort (Fin n × In) (Option Out)} {control : WordPort AdvQ AdvR}
    {p : Computational.Profile n In Out (NetQ ⊕ RoutedNetQ n (AuthGMWInput n) NQ₁)
      (NetR ⊕ RoutedNetR AuthGMWOutput NR₁) AdvQ AdvR}
    {t : Computational.Profile n In Out (NetQ ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (NetR ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {ρ : HybridProtocol n In Out NetQ NetR (AuthGMWInput n) AuthGMWOutput}
    {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ₁ NR₁}
    {S_D : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ₁) (RoutedNetR AuthGMWOutput NR₁)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))}
    {A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (AuthGMWInput n) NQ₁)
      (NetR ⊕ RoutedNetR AuthGMWOutput NR₁) AdvQ AdvR}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π)
      (ucGame (fAuthGMW n cap).toProtocol S_D) ucWithinCalls ε)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hsim : t.Eligible control (compSim (hybridSim S_D) A))
    (hcarry : ∀ κ b C Z draw, p.tester A C Z → minCap₁ κ ≤ b.replyCap →
      Computational.WithinRuntime party control κ b Z draw →
      t.tester (compSim (hybridSim S_D) A) C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdReal : ∀ κ C Z, p.tester A C Z →
      Computational.ExecReplyBoundedOn party control (UC.compose ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C Z, p.tester A C Z →
      Computational.ExecReplyBoundedOn party control
        (UC.compose ρ (fAuthGMW n cap).toProtocol) (compSim (hybridSim S_D) A) κ C (minCap₁ κ)) :
    (∀ κ C, ((compSim (hybridSim S_D) A) κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Computational.ConcreteWitness
        (Computational.ConcreteProfile.ofRuntime party control p minCap₁)
        (Computational.ConcreteProfile.ofRuntime party control t minCap₂)
        (UC.compose ρ π) (UC.compose ρ (fAuthGMW n cap).toProtocol)
        A (compSim (hybridSim S_D) A) (fun _ b => b)
        (fun κ b => ε κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))) :=
  Computational.compose_concreteWitness_runtime hρ hSD hReal hA hsim hcarry hbdReal hbdIdeal

/-- **Runtime-aware `ConcreteEmulates` for `fAuthGMW`-hybrid UC composition:** packages
`fAuthGMW_compose_runtime_concreteWitness` uniformly over every adversary eligible under `p`. -/
theorem fAuthGMW_compose_runtime_concreteEmulates
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR NQ₁ NR₁ : Type} (cap : ℕ → ℕ)
    {party : WordPort (Fin n × In) (Option Out)} {control : WordPort AdvQ AdvR}
    {p : Computational.Profile n In Out (NetQ ⊕ RoutedNetQ n (AuthGMWInput n) NQ₁)
      (NetR ⊕ RoutedNetR AuthGMWOutput NR₁) AdvQ AdvR}
    {t : Computational.Profile n In Out (NetQ ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (NetR ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {ρ : HybridProtocol n In Out NetQ NetR (AuthGMWInput n) AuthGMWOutput}
    {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ₁ NR₁}
    {S_D : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ₁) (RoutedNetR AuthGMWOutput NR₁)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π)
      (ucGame (fAuthGMW n cap).toProtocol S_D) ucWithinCalls ε)
    (hA : ∀ A, p.Eligible control A → ∀ κ C, (A κ C).IsBounded (qA κ))
    (hsim : ∀ A, p.Eligible control A → t.Eligible control (compSim (hybridSim S_D) A))
    (hcarry : ∀ A, p.Eligible control A → ∀ κ b C Z draw, p.tester A C Z →
      minCap₁ κ ≤ b.replyCap → Computational.WithinRuntime party control κ b Z draw →
      t.tester (compSim (hybridSim S_D) A) C Z ∧ minCap₂ κ ≤ b.replyCap)
    (hbdReal : ∀ A, p.Eligible control A → ∀ κ C Z, p.tester A C Z →
      Computational.ExecReplyBoundedOn party control (UC.compose ρ π) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ A, p.Eligible control A → ∀ κ C Z, p.tester A C Z →
      Computational.ExecReplyBoundedOn party control
        (UC.compose ρ (fAuthGMW n cap).toProtocol) (compSim (hybridSim S_D) A) κ C (minCap₁ κ)) :
    Computational.ConcreteEmulates
      (Computational.ConcreteProfile.ofRuntime party control p minCap₁)
      (Computational.ConcreteProfile.ofRuntime party control t minCap₂)
      (UC.compose ρ π) (UC.compose ρ (fAuthGMW n cap).toProtocol)
      (fun _ b => b)
      (fun κ b => ε κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ))) :=
  Computational.compose_concreteEmulates_runtime hρ hSD hReal hA hsim hcarry hbdReal hbdIdeal

end WordPorts

/-! ### 3. State and capacity monotonicity -/

section Monotonicity

/-- Monotone transition order on `AuthGMWState n`: `cap` stays fixed while every recorded
`wires`, `inputVal`, `wireCmd`, `openVote`, `opened`, and `aborted` entry persists. -/
structure AuthGMWState.Le {n : ℕ} (s₀ s₁ : AuthGMWState n) : Prop where
  cap_eq : s₁.cap = s₀.cap
  wires_mono : ∀ w b, s₀.wires w = some b → s₁.wires w = some b
  inputVal_mono : ∀ w j b, s₀.inputVal w j = some b → s₁.inputVal w j = some b
  wireCmd_mono : ∀ w j op, s₀.wireCmd w j = some op → s₁.wireCmd w j = some op
  openVote_mono : ∀ w r j, s₀.openVote w r j = true → s₁.openVote w r j = true
  opened_mono : ∀ w r, s₀.opened w r = true → s₁.opened w r = true
  aborted_mono : s₀.aborted = true → s₁.aborted = true

private theorem AuthGMWState.Le.refl {n : ℕ} (s : AuthGMWState n) : s.Le s :=
  ⟨rfl, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ h => h, fun h => h⟩

private theorem AuthGMWState.Le.trans {n : ℕ} {s₀ s₁ s₂ : AuthGMWState n}
    (h₀₁ : s₀.Le s₁) (h₁₂ : s₁.Le s₂) : s₀.Le s₂ :=
  ⟨h₁₂.cap_eq.trans h₀₁.cap_eq,
    fun w b h => h₁₂.wires_mono w b (h₀₁.wires_mono w b h),
    fun w j b h => h₁₂.inputVal_mono w j b (h₀₁.inputVal_mono w j b h),
    fun w j op h => h₁₂.wireCmd_mono w j op (h₀₁.wireCmd_mono w j op h),
    fun w r j h => h₁₂.openVote_mono w r j (h₀₁.openVote_mono w r j h),
    fun w r h => h₁₂.opened_mono w r (h₀₁.opened_mono w r h),
    fun h => h₁₂.aborted_mono (h₀₁.aborted_mono h)⟩

private theorem AuthGMWState.le_onInput {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    {s : AuthGMWState n} (hclean : ∀ w j, s.wireCmd w j = none → s.inputVal w j = none) :
    s.Le (s.onInput i x).2 := by
  obtain ⟨hc, hw, ho, hab, _, _, hov, hin, hcmd⟩ := AuthGMWState.onInput_frame i x s
  refine ⟨hc, fun w b hb => hw ▸ hb, (hin hclean).1, hcmd, fun w r j hj => ?_,
    fun w r hr => ho ▸ hr, fun ha => hab ▸ ha⟩
  by_cases hji : j = i
  · subst hji
    cases x <;> dsimp only [AuthGMWState.onInput] <;> split_ifs <;>
      first | exact hj | simp only [hj, ite_self]
  · exact (hov w r j hji).symm ▸ hj

private theorem AuthGMWState.le_onBackdoor {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWState n) :
    s.Le (s.onBackdoor q).2 := by
  obtain ⟨hc, hcmd, hin, hov⟩ := AuthGMWState.onBackdoor_fields q s
  refine ⟨hc, fun w b hw => ?_, fun w j b hi => hi ▸ (congrFun (congrFun hin w) j).symm ▸ rfl,
    fun w j op ho => ho ▸ (congrFun (congrFun hcmd w) j).symm ▸ rfl,
    fun w r j hv => hv ▸ (congrFun (congrFun (congrFun hov w) r) j).symm ▸ rfl,
    fun w r ho => ?_, fun ha => ?_⟩
  · cases q with
    | deliverWire w' op =>
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs with hcond
      · cases hev : s.evalWireOp w' op with
        | none => exact hw
        | some v =>
          by_cases hww : w = w'
          · subst hww; simp [hw] at hcond
          · simp [hww, hw]
      · exact hw
    | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ =>
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs <;> exact hw
    | abort => exact hw
  · cases q with
    | deliverOpen w' r' =>
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs
      · by_cases hwr : w = w' ∧ r = r'
        · simp [hwr]
        · simp [hwr, ho]
      · exact ho
    | deliverWire w' op' =>
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs
      · cases s.evalWireOp w' op' <;> exact ho
      · exact ho
    | queryWire _ _ | queryOpen _ _ =>
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs <;> exact ho
    | abort => exact ho
  · cases q with
    | deliverWire w' op' =>
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs
      · cases s.evalWireOp w' op' <;> exact ha
      · exact ha
    | abort => simp [AuthGMWState.onBackdoor]
    | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ =>
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs <;> exact ha

/-- Wire-ID bound predicate on `AuthGMWInput n`: every referenced wire and gate dependency is
strictly below `c`. -/
@[expose] def AuthGMWInput.wiresLt {n : ℕ} (c : ℕ) : AuthGMWInput n → Prop
  | .commitInput w _ _ => w < c
  | .gate w op => w < c ∧ op.inBounds c = true
  | .openTo w _ => w < c
  | .queryWire w => w < c
  | .queryOpen w => w < c

/-- Wire-ID bound predicate on `AuthGMWBackQ n`: every referenced wire and gate dependency is
strictly below `c`. -/
@[expose] def AuthGMWBackQ.wiresLt {n : ℕ} (c : ℕ) : AuthGMWBackQ n → Prop
  | .queryWire w op => w < c ∧ op.inBounds c = true
  | .queryOpen w _ => w < c
  | .deliverWire w op => w < c ∧ op.inBounds c = true
  | .deliverOpen w _ => w < c
  | .abort => True

/-- Wire-ID bound predicate on routed network queries `RoutedNetQ n (AuthGMWInput n)
(AuthGMWBackQ n)`. -/
@[expose] def AuthGMWNetWireBound {n : ℕ} (c : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → Prop
  | .inl (_, x) => x.wiresLt c
  | .inr q => q.wiresLt c

/-- Admission predicate on `UCTest` for dummy-adversary capacity monotonicity: every party and
backdoor query in `test.env κ test.aux` keeps all wire IDs below `c`. -/
@[expose] def AuthGMWWithinCap {n : ℕ} (c : ℕ)
    (test : UCTest n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) (κ : ℕ) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (Sum.elim (fun p => AuthGMWInput.wiresLt c p.2) (AuthGMWNetWireBound c))
    (test.env κ test.aux)

private def AuthGMWCapRel {n : ℕ} (c₁ c₂ : ℕ) (s₁ s₂ : AuthGMWState n) : Prop :=
  s₁.cap = c₁ ∧ s₂.cap = c₂ ∧ s₁.wires = s₂.wires ∧ s₁.inputVal = s₂.inputVal ∧
    s₁.wireCmd = s₂.wireCmd ∧ s₁.openVote = s₂.openVote ∧ s₁.opened = s₂.opened ∧
    s₁.aborted = s₂.aborted

private theorem AuthGMWCapRel.onInput {n : ℕ} {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    (i : Fin n) {x : AuthGMWInput n} (hx : x.wiresLt c₁)
    {s₁ s₂ : AuthGMWState n} (hrel : AuthGMWCapRel c₁ c₂ s₁ s₂) :
    (s₁.onInput i x).1 = (s₂.onInput i x).1 ∧
      AuthGMWCapRel c₁ c₂ (s₁.onInput i x).2 (s₂.onInput i x).2 := by
  obtain ⟨hc1, hc2, hw, hin, hcmd, hov, ho, hab⟩ := hrel
  have hop : ∀ op : AuthGMWGateOp, op.inBounds c₁ = true → op.inBounds c₂ = true := fun op h => by
    cases op <;> simp only [AuthGMWGateOp.inBounds, decide_eq_true_eq] at h ⊢ <;> omega
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMWInput.wiresLt] at hx
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hx hle
    simp only [AuthGMWState.onInput, hc1, hc2, hcmd, hx, hw2, true_and]
    split_ifs <;> simp [AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho, hab]
  | gate w op =>
    obtain ⟨hw1, hop1⟩ := hx
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hw1 hle
    have hop2 := hop op hop1
    simp only [AuthGMWState.onInput, hc1, hc2, hcmd, hw1, hw2, hop1, hop2, true_and]
    split_ifs <;> simp [AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho, hab]
  | openTo w r =>
    dsimp only [AuthGMWInput.wiresLt] at hx
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hx hle
    simp only [AuthGMWState.onInput, hc1, hc2, hx, hw2]
    split_ifs <;> simp [AuthGMWCapRel, hw, hin, hcmd, hov, ho, hab]
  | queryWire w =>
    dsimp only [AuthGMWInput.wiresLt] at hx
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hx hle
    simp only [AuthGMWState.onInput, hc1, hc2, hx, hw2, hw, hab, true_and]
    split_ifs <;> simp [AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho, hab]
  | queryOpen w =>
    dsimp only [AuthGMWInput.wiresLt] at hx
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hx hle
    simp only [AuthGMWState.onInput, hc1, hc2, hx, hw2, ho, hab, hw, true_and]
    split_ifs <;> simp [AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho, hab]

private theorem AuthGMWCapRel.onBackdoor {n : ℕ} {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    {q : AuthGMWBackQ n} (hq : q.wiresLt c₁)
    {s₁ s₂ : AuthGMWState n} (hrel : AuthGMWCapRel c₁ c₂ s₁ s₂) :
    (s₁.onBackdoor q).1 = (s₂.onBackdoor q).1 ∧
      AuthGMWCapRel c₁ c₂ (s₁.onBackdoor q).2 (s₂.onBackdoor q).2 := by
  obtain ⟨hc1, hc2, hw, hin, hcmd, hov, ho, hab⟩ := hrel
  have hop : ∀ op : AuthGMWWireOp n, op.inBounds c₁ = true → op.inBounds c₂ = true := by
    intro op h
    rw [AuthGMWWireOp.inBounds_iff_deps] at h ⊢
    exact fun u hu => Nat.lt_of_lt_of_le (h u hu) hle
  have hev : ∀ w op, s₁.evalWireOp w op = s₂.evalWireOp w op := fun w op => by
    cases op with
    | input owner => simp [AuthGMWState.evalWireOp, hin]
    | gate g => cases g <;> simp [AuthGMWState.evalWireOp, hw]
  cases q with
  | queryWire w op =>
    obtain ⟨hw1, hop1⟩ := hq
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hw1 hle
    have hop2 := hop op hop1
    simp [AuthGMWState.onBackdoor, AuthGMWCapRel, hc1, hc2, hw1, hw2, hop1, hop2, hw, hin, hcmd,
      hov, ho, hab]
  | queryOpen w r =>
    dsimp only [AuthGMWBackQ.wiresLt] at hq
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hq hle
    simp [AuthGMWState.onBackdoor, AuthGMWCapRel, hc1, hc2, hq, hw2, hw, hin, hcmd, hov, ho, hab]
  | deliverWire w op =>
    obtain ⟨hw1, hop1⟩ := hq
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hw1 hle
    have hop2 := hop op hop1
    dsimp only [AuthGMWState.onBackdoor]
    rw [hc1, hc2, hw, hcmd, hab]
    simp only [hw1, hw2, hop1, hop2, true_and]
    split_ifs
    · rw [hev w op]
      cases s₂.evalWireOp w op <;> simp [AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho, hab]
    · simp [AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho, hab]
  | deliverOpen w r =>
    dsimp only [AuthGMWBackQ.wiresLt] at hq
    have hw2 : w < c₂ := Nat.lt_of_lt_of_le hq hle
    simp only [AuthGMWState.onBackdoor, hc1, hc2, hq, hw2, hw, hov, hab]
    split_ifs <;> simp [AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho, hab]
  | abort =>
    simp [AuthGMWState.onBackdoor, AuthGMWCapRel, hc1, hc2, hw, hin, hcmd, hov, ho]

private theorem corruptRouter_fAuthGMW_cap_intertwine {n : ℕ} {α β : Type}
    (cap₁ cap₂ : ℕ → ℕ) (hle : ∀ κ, cap₁ κ ≤ cap₂ κ) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp
      (protocolSpec n (AuthGMWInput n) AuthGMWOutput
        (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) α)
    (hprog : ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun p => p.2.wiresLt (cap₁ κ)) (AuthGMWNetWireBound (cap₁ κ))) prog)
    (s₁ s₂ : AuthGMWState n) (hs : AuthGMWCapRel (cap₁ κ) (cap₂ κ) s₁ s₂)
    (f g : α × AuthGMWState n → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a s₁' s₂', AuthGMWCapRel (cap₁ κ) (cap₂ κ) s₁' s₂' → f (a, s₁') = g (a, s₂')) :
    ((corruptRouter C ((fAuthGMW n cap₁).toProtocol κ C)).runFrom prog s₁ >>= f) =
      ((corruptRouter C ((fAuthGMW n cap₂).toProtocol κ C)).runFrom prog s₂ >>= g) := by
  refine Machine.runFrom_intertwine
    (corruptRouter C ((fAuthGMW n cap₁).toProtocol κ C))
    (corruptRouter C ((fAuthGMW n cap₂).toProtocol κ C))
    (Sum.elim (fun p => p.2.wiresLt (cap₁ κ)) (AuthGMWNetWireBound (cap₁ κ)))
    (AuthGMWCapRel (cap₁ κ) (cap₂ κ)) prog hprog s₁ s₂ hs f g hfg
    fun q sf₁ sf₂ k₁ k₂ hq hsf hk => ?_
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi, corruptRouter_handle_inl_of_mem _ _ hi]
      uc_norm
      exact hk none _ _ hsf
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi, corruptRouter_handle_inl_of_notMem _ _ hi]
      uc_norm [IdealFunctionality.toProtocol, fAuthGMW, StateT.map, StateT.run, map_pure]
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, fAuthGMW] at sf₁ sf₂ k₁ k₂ hk
      have hx := hsf.onInput (hle κ) i (by simpa using hq)
      rw [← Prod.mk.eta (p := AuthGMWState.onInput i x sf₁),
        ← Prod.mk.eta (p := AuthGMWState.onInput i x sf₂), hx.1]
      exact hk _ _ _ hx.2
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi,
        corruptRouter_handle_inr_inl_of_mem _ _ hi]
      erw [StateT.run_map, StateT.run_map]
      uc_norm [IdealFunctionality.toProtocol, fAuthGMW, StateT.run, map_pure]
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, fAuthGMW] at sf₁ sf₂ k₁ k₂ hk
      have hx := hsf.onInput (hle κ) i (by simpa [AuthGMWNetWireBound] using hq)
      rw [← Prod.mk.eta (p := AuthGMWState.onInput i x sf₁),
        ← Prod.mk.eta (p := AuthGMWState.onInput i x sf₂), hx.1]
      exact hk _ _ _ hx.2
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi,
        corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      uc_norm [IdealFunctionality.toProtocol, fAuthGMW, StateT.map, StateT.run, map_pure]
      exact hk _ _ _ hsf
  · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
    erw [StateT.run_map, StateT.run_map]
    uc_norm [IdealFunctionality.toProtocol, fAuthGMW, StateT.run, map_pure]
    dsimp only [corruptRouter, IdealFunctionality.toProtocol, fAuthGMW] at sf₁ sf₂ k₁ k₂ hk
    have hbq := hsf.onBackdoor (hle κ) (by simpa [AuthGMWNetWireBound] using hq)
    rw [← Prod.mk.eta (p := AuthGMWState.onBackdoor bq sf₁),
      ← Prod.mk.eta (p := AuthGMWState.onBackdoor bq sf₂), hbq.1]
    exact hk _ _ _ hbq.2

/-- **Capacity monotonicity of `fAuthGMW`:** whenever `cap₁ κ ≤ cap₂ κ`, any adversary/environment
pair whose syntactic queries reference only wires below `cap₁ κ` induces identical execution
distributions under `fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem exec_fAuthGMW_eq_of_cap_le {n : ℕ} {AdvQ AdvR : Type} (cap₁ cap₂ : ℕ → ℕ)
    (hle : ∀ κ, cap₁ κ ≤ cap₂ κ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (hA : ∀ κ C a s, ProbOracleComp.QueriesSatisfy (AuthGMWNetWireBound (cap₁ κ))
      (((A κ C).handle a).run s))
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (hZ : ∀ κ z, ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun p => p.2.wiresLt (cap₁ κ)) (fun _ => True)) (Z κ z))
    (κ : ℕ) (z : List Bool) :
    exec (fAuthGMW n cap₁).toProtocol A C Z κ z =
      exec (fAuthGMW n cap₂).toProtocol A C Z κ z := by
  let M₁ := execMachine (fAuthGMW n cap₁).toProtocol A κ C
  let M₂ := execMachine (fAuthGMW n cap₂).toProtocol A κ C
  have hinit1 : (execMachine (fAuthGMW n cap₁).toProtocol A κ C).init =
      (fun sA => (sA, ({ cap := cap₁ κ } : AuthGMWState n))) <$> (A κ C).init := by
    uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, bind_pure_comp]
  have hinit2 : (execMachine (fAuthGMW n cap₂).toProtocol A κ C).init =
      (fun sA => (sA, ({ cap := cap₂ κ } : AuthGMWState n))) <$> (A κ C).init := by
    uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, bind_pure_comp]
  uc_norm [exec, Machine.run, Machine.link, hinit1, hinit2]
  refine bind_congr fun (sA : (A κ C).State) => ?_
  rw [← Machine.closeProgram_map, ← Machine.closeProgram_map]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  refine Machine.runFrom_intertwine M₁ M₂
    (Sum.elim (fun p => p.2.wiresLt (cap₁ κ)) (fun _ => True))
    (fun st₁ st₂ => st₁.1 = st₂.1 ∧ AuthGMWCapRel (cap₁ κ) (cap₂ κ) st₁.2 st₂.2)
    (Z κ z) (hZ κ z) (sA, ({ cap := cap₁ κ } : AuthGMWState n))
    (sA, ({ cap := cap₂ κ } : AuthGMWState n)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q st₁ st₂ k₁ k₂ hq ⟨hAeq, hrel⟩ hk => ?_
  rcases q with ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem _ A κ C hi, execMachine_handle_inl_of_mem _ A κ C hi]
      uc_norm
      exact hk none _ _ ⟨hAeq, hrel⟩
    · rw [execMachine_handle_inl_of_notMem _ A κ C hi,
        execMachine_handle_inl_of_notMem _ A κ C hi]
      dsimp only [M₁, M₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
        corruptRouter, IdealFunctionality.toProtocol, fAuthGMW] at st₁ st₂ k₁ k₂ hk
      uc_norm [IdealFunctionality.toProtocol, fAuthGMW, StateT.run, StateT.map, map_pure, pure_bind]
      have hx := hrel.onInput (hle κ) i (by simpa using hq)
      rw [hx.1]
      exact hk _ _ _ ⟨hAeq, hx.2⟩
  · rw [execMachine_handle_inr, execMachine_handle_inr]
    dsimp only [M₁, M₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW] at st₁ st₂ k₁ k₂ hk
    uc_norm [hAeq, map_eq_pure_bind]
    refine corruptRouter_fAuthGMW_cap_intertwine cap₁ cap₂ hle κ C
      (liftNet (((A κ C).handle a).run st₂.1))
      (by
        have hp := hA κ C a st₂.1
        dsimp only [liftNet, Machine.liftRightProgram]
        refine OracleComp.IsCostBounded.interpret (fun q => ?_) hp
        rcases q with k | q
        · dsimp only [OracleComp.sumHandler]
          refine (OracleComp.IsCostBounded.query (Sum.inl k)).mono (by simp)
        · dsimp only [OracleComp.sumHandler, ProbOracleComp.query]
          by_cases hq' : AuthGMWNetWireBound (cap₁ κ) q <;>
            refine (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr q))).mono (by simp [hq']))
      st₁.2 st₂.2 hrel _ _ fun ⟨r, sA'⟩ s₁' s₂' hr => hk r (sA', s₁') (sA', s₂') ⟨rfl, hr⟩

/-- **Dummy-adversary capacity monotonicity of `fAuthGMW`:** whenever `cap₁ κ ≤ cap₂ κ`, any
environment whose queries stay strictly below `cap₁ κ` induces identical distributions under
`fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem exec_fAuthGMW_dummy_eq_of_cap_le {n : ℕ} (cap₁ cap₂ : ℕ → ℕ) (hle : ∀ κ, cap₁ κ ≤ cap₂ κ)
    (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.QueriesSatisfy
      (Sum.elim (fun p => AuthGMWInput.wiresLt (cap₁ κ) p.2) (AuthGMWNetWireBound (cap₁ κ)))
      (Z κ z)) :
    exec (fAuthGMW n cap₁).toProtocol (dummyAdversary n _ _) C Z κ z =
      exec (fAuthGMW n cap₂).toProtocol (dummyAdversary n _ _) C Z κ z := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  uc_norm [Machine.run, Machine.link, corruptRouter, IdealFunctionality.toProtocol, fAuthGMW]
  rw [← Machine.closeProgram_map, ← Machine.closeProgram_map]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  exact corruptRouter_fAuthGMW_cap_intertwine cap₁ cap₂ hle κ C (Z κ z) hZ
    ({ cap := cap₁ κ } : AuthGMWState n) ({ cap := cap₂ κ } : AuthGMWState n)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun p => pure p.1) (fun p => pure p.1)
    fun _ _ _ _ => rfl

/-- **Concrete `0`-error capacity monotonicity (`Game.IndistinguishableWithin`, dummy adversary):**
when `∀ κ, cap₁ κ ≤ cap₂ κ`, every test admitted by `AuthGMWWithinCap (cap₁ κ)` induces
advantage `0` between `fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem fAuthGMW_cap_indistinguishableWithin {n : ℕ} {Resource : Type*}
    (cap₁ cap₂ : ℕ → ℕ) (hle : ∀ κ, cap₁ κ ≤ cap₂ κ)
    (Within : ℕ → Resource → UCTest n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)) → Prop) :
    Game.IndistinguishableWithin
      (ucDummyGame (fAuthGMW n cap₁).toProtocol)
      (ucDummyGame (fAuthGMW n cap₂).toProtocol)
      (fun κ r test => Within κ r test ∧ AuthGMWWithinCap (cap₁ κ) test κ)
      (fun _ _ => 0) := fun κ r test ⟨_, hcap⟩ => by
  dsimp only [ucDummyGame, ucGame]
  rw [exec_fAuthGMW_dummy_eq_of_cap_le cap₁ cap₂ hle test.corrupted test.env κ test.aux hcap,
    Game.advantage_self]

/-- **Concrete `0`-error capacity monotonicity (`RuntimeBudget`):** restricts
`authGMWRuntimeProfile` to environments whose queries stay strictly below `cap₁ κ`, giving a
`0`-error identity-cost `ConcreteWitness` between `fAuthGMW n cap₁` and `fAuthGMW n cap₂`. -/
theorem fAuthGMW_cap_runtime_concreteWitness (n : ℕ) [NeZero n] (cap₁ cap₂ : ℕ → ℕ)
    (hle : ∀ κ, cap₁ κ ≤ cap₂ κ) :
    let prof := authGMWRuntimeProfile n
      ((Computational.Profile.all (authGMWIdealNetPort n)).andTester
        (fun _ _ Z => ∀ κ z, ProbOracleComp.QueriesSatisfy
          (Sum.elim (fun p => AuthGMWInput.wiresLt (cap₁ κ) p.2) (AuthGMWNetWireBound (cap₁ κ)))
          (Z κ z)))
    Computational.ConcreteWitness prof prof (fAuthGMW n cap₁).toProtocol
      (fAuthGMW n cap₂).toProtocol (dummyAdversary n _ _) (dummyAdversary n _ _)
      (fun _ b => b) (fun _ _ => 0) := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary n (authGMWIdealNetPort n), trivial⟩,
    fun _ _ _ _ _ h => h, fun κ _ C Z draw h => ?_⟩
  have hs : Computational.sampled
      (exec (fAuthGMW n cap₁).toProtocol (dummyAdversary n _ _) C Z) draw κ =
      Computational.sampled
        (exec (fAuthGMW n cap₂).toProtocol (dummyAdversary n _ _) C Z) draw κ := by
    unfold Computational.sampled
    congr 1
    funext z
    rw [exec_fAuthGMW_dummy_eq_of_cap_le cap₁ cap₂ hle C Z κ z (h.1.2 κ z)]
  rw [hs, Game.advantage_self]

end Monotonicity

/-! ### 4. Reachable-state invariants, consensus soundness, and pre-opening privacy -/

section Security

/-- Reachable-state consistency invariant of `fAuthGMW n cap`: preserves `capVal`, tracks
`wireCmd = none → inputVal = none`, keeps all recorded commands within `capVal`, and certifies that
every defined wire has unanimous matching commands and consistent `evalWireOp`, and every opened
entry has a defined wire and unanimous `openVote`. -/
structure AuthGMWExecInv (n : ℕ) (capVal : ℕ) (s : AuthGMWState n) : Prop where
  cap_eq : s.cap = capVal
  cmd_none_input : ∀ w j, s.wireCmd w j = none → s.inputVal w j = none
  cmd_inBounds : ∀ w j op, s.wireCmd w j = some op → w < capVal ∧ op.inBounds capVal = true
  wires_spec : ∀ w b, s.wires w = some b →
    w < capVal ∧ ∃ op, op.inBounds capVal = true ∧
      (∀ j : Fin n, s.wireCmd w j = some op) ∧ s.evalWireOp w op = some b
  opened_spec : ∀ w r, s.opened w r = true →
    w < capVal ∧ (s.wires w).isSome = true ∧ ∀ j : Fin n, s.openVote w r j = true

private theorem evalWireOp_mono {n : ℕ} {s s' : AuthGMWState n} (hle : s.Le s')
    {w : ℕ} {op : AuthGMWWireOp n} {b : Bool} (hev : s.evalWireOp w op = some b) :
    s'.evalWireOp w op = some b := by
  cases op with
  | input owner => exact hle.inputVal_mono w owner b hev
  | gate g =>
    cases g with
    | const _ => exact hev
    | not w₁ =>
      cases h₁ : s.wires w₁ with
      | none => simp [AuthGMWState.evalWireOp, h₁] at hev
      | some a =>
        simp only [AuthGMWState.evalWireOp, h₁, Option.map_some, Option.some.injEq] at hev
        simp [AuthGMWState.evalWireOp, hle.wires_mono w₁ a h₁, hev]
    | xor w₁ w₂ =>
      cases h₁ : s.wires w₁ <;> cases h₂ : s.wires w₂ <;>
        simp only [AuthGMWState.evalWireOp, h₁, h₂] at hev
      · cases hev
      · cases hev
      · cases hev
      · simp only [Option.some.injEq] at hev
        subst hev
        simp [AuthGMWState.evalWireOp, hle.wires_mono _ _ h₁, hle.wires_mono _ _ h₂]
    | and w₁ w₂ =>
      cases h₁ : s.wires w₁ <;> cases h₂ : s.wires w₂ <;>
        simp only [AuthGMWState.evalWireOp, h₁, h₂] at hev
      · cases hev
      · cases hev
      · cases hev
      · simp only [Option.some.injEq] at hev
        subst hev
        simp [AuthGMWState.evalWireOp, hle.wires_mono _ _ h₁, hle.wires_mono _ _ h₂]

private theorem AuthGMWExecInv.onInput {n capVal : ℕ} (i : Fin n) (x : AuthGMWInput n)
    {s : AuthGMWState n} (hinv : AuthGMWExecInv n capVal s) :
    AuthGMWExecInv n capVal (s.onInput i x).2 := by
  have hle := AuthGMWState.le_onInput i x hinv.cmd_none_input
  obtain ⟨hc, hw, ho, _, _, _, _, hin, _⟩ := AuthGMWState.onInput_frame i x s
  have hcm := (hin hinv.cmd_none_input).2
  have hcap : (s.onInput i x).2.cap = capVal := hc.trans hinv.cap_eq
  refine ⟨hcap, hcm, fun w j op hop => ?_, fun w b hwb => ?_, fun w r hor => ?_⟩
  · cases x with
    | commitInput w' owner b =>
      dsimp only [AuthGMWState.onInput] at hop
      by_cases hcond : w' < s.cap ∧ (s.wireCmd w' i).isNone = true
      · rw [ite_eq_left hcond] at hop
        dsimp only at hop
        by_cases hww : w = w' ∧ j = i
        · obtain ⟨rfl, rfl⟩ := hww
          simp only [true_and, ↓reduceIte, Option.some.injEq] at hop
          subst hop
          exact ⟨hinv.cap_eq ▸ hcond.1, rfl⟩
        · simp only [hww, ↓reduceIte] at hop
          exact hinv.cmd_inBounds w j op hop
      · rw [ite_eq_right hcond] at hop
        exact hinv.cmd_inBounds w j op hop
    | gate w' op' =>
      dsimp only [AuthGMWState.onInput] at hop
      by_cases hcond : w' < s.cap ∧ op'.inBounds s.cap = true ∧ (s.wireCmd w' i).isNone = true
      · rw [ite_eq_left hcond] at hop
        dsimp only at hop
        by_cases hww : w = w' ∧ j = i
        · obtain ⟨rfl, rfl⟩ := hww
          simp only [true_and, ↓reduceIte, Option.some.injEq] at hop
          subst hop
          exact ⟨hinv.cap_eq ▸ hcond.1, hinv.cap_eq ▸ hcond.2.1⟩
        · simp only [hww, ↓reduceIte] at hop
          exact hinv.cmd_inBounds w j op hop
      · rw [ite_eq_right hcond] at hop
        exact hinv.cmd_inBounds w j op hop
    | openTo _ _ =>
      dsimp only [AuthGMWState.onInput] at hop
      split_ifs at hop <;> exact hinv.cmd_inBounds w j op hop
    | queryWire _ | queryOpen _ =>
      dsimp only [AuthGMWState.onInput] at hop
      split_ifs at hop <;> exact hinv.cmd_inBounds w j op hop
  · obtain ⟨hwc, op, hopb, hall, hev⟩ := hinv.wires_spec w b (hw ▸ hwb)
    exact ⟨hwc, op, hopb, fun j => hle.wireCmd_mono w j op (hall j), evalWireOp_mono hle hev⟩
  · obtain ⟨hwc, hws, hov⟩ := hinv.opened_spec w r (ho ▸ hor)
    exact ⟨hwc, hw ▸ hws, fun j => hle.openVote_mono w r j (hov j)⟩

private theorem AuthGMWExecInv.onBackdoor_wires {n capVal : ℕ} (q : AuthGMWBackQ n)
    {s : AuthGMWState n} (hinv : AuthGMWExecInv n capVal s)
    (hle : s.Le (s.onBackdoor q).2) (w : ℕ) (b : Bool) (hwb : (s.onBackdoor q).2.wires w = some b) :
    w < capVal ∧ ∃ op : AuthGMWWireOp n, op.inBounds capVal = true ∧
      (∀ j : Fin n, (s.onBackdoor q).2.wireCmd w j = some op) ∧
      (s.onBackdoor q).2.evalWireOp w op = some b := by
  have hkeep : s.wires w = some b →
      w < capVal ∧ ∃ op : AuthGMWWireOp n, op.inBounds capVal = true ∧
        (∀ j : Fin n, (s.onBackdoor q).2.wireCmd w j = some op) ∧
        (s.onBackdoor q).2.evalWireOp w op = some b := fun hw =>
    let ⟨hwc, op, hopb, hall, hev'⟩ := hinv.wires_spec w b hw
    ⟨hwc, op, hopb, fun j => hle.wireCmd_mono w j op (hall j), evalWireOp_mono hle hev'⟩
  cases q with
  | deliverWire w' op' =>
    dsimp only [AuthGMWState.onBackdoor] at hwb
    split_ifs at hwb with hcond
    · cases hev : s.evalWireOp w' op' with
      | none =>
        rw [hev] at hwb
        exact hkeep hwb
      | some v =>
        rw [hev] at hwb
        by_cases hww : w = w'
        · subst hww
          simp only [↓reduceIte, Option.some.injEq] at hwb
          subst hwb
          exact ⟨hinv.cap_eq ▸ hcond.1, op', hinv.cap_eq ▸ hcond.2.1,
            fun j => hle.wireCmd_mono w j op' (hcond.2.2.2.2 j), evalWireOp_mono hle hev⟩
        · exact hkeep (by simpa [hww] using hwb)
    · exact hkeep hwb
  | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor] at hwb
    split_ifs at hwb <;> exact hkeep hwb
  | abort => exact hkeep hwb

private theorem AuthGMWExecInv.onBackdoor_opened {n capVal : ℕ} (q : AuthGMWBackQ n)
    {s : AuthGMWState n} (hinv : AuthGMWExecInv n capVal s)
    (hle : s.Le (s.onBackdoor q).2) (w : ℕ) (r : Fin n)
    (hor : (s.onBackdoor q).2.opened w r = true) :
    w < capVal ∧ ((s.onBackdoor q).2.wires w).isSome = true ∧
      ∀ j : Fin n, (s.onBackdoor q).2.openVote w r j = true := by
  have hkeep : s.opened w r = true →
      w < capVal ∧ ((s.onBackdoor q).2.wires w).isSome = true ∧
        ∀ j : Fin n, (s.onBackdoor q).2.openVote w r j = true := fun ho =>
    let ⟨hwc, hws, hov'⟩ := hinv.opened_spec w r ho
    let ⟨b, hb⟩ := Option.isSome_iff_exists.mp hws
    ⟨hwc, Option.isSome_iff_exists.mpr ⟨b, hle.wires_mono w b hb⟩,
      fun j => hle.openVote_mono w r j (hov' j)⟩
  cases q with
  | deliverOpen w' r' =>
    have hw_eq : (s.onBackdoor (.deliverOpen w' r')).2.wires = s.wires := by
      dsimp only [AuthGMWState.onBackdoor]
      split_ifs <;> rfl
    dsimp only [AuthGMWState.onBackdoor] at hor
    split_ifs at hor with hcond
    · by_cases hwr : w = w' ∧ r = r'
      · obtain ⟨rfl, rfl⟩ := hwr
        exact ⟨hinv.cap_eq ▸ hcond.1, hw_eq ▸ hcond.2.2.1,
          fun j => hle.openVote_mono w r j (hcond.2.2.2 j)⟩
      · exact hkeep (by simpa [hwr] using hor)
    · exact hkeep hor
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor] at hor
    split_ifs at hor <;> exact hkeep hor
  | deliverWire w' op' =>
    dsimp only [AuthGMWState.onBackdoor] at hor
    split_ifs at hor
    · cases hev : s.evalWireOp w' op' <;> rw [hev] at hor <;> exact hkeep hor
    · exact hkeep hor
  | abort => exact hkeep hor

private theorem AuthGMWExecInv.onBackdoor {n capVal : ℕ} (q : AuthGMWBackQ n)
    {s : AuthGMWState n} (hinv : AuthGMWExecInv n capVal s) :
    AuthGMWExecInv n capVal (s.onBackdoor q).2 := by
  have hle := AuthGMWState.le_onBackdoor q s
  obtain ⟨hc, hcmd, hin, _⟩ := AuthGMWState.onBackdoor_fields q s
  have hcap : (s.onBackdoor q).2.cap = capVal := hc.trans hinv.cap_eq
  exact ⟨hcap, fun w j hj => hinv.cmd_none_input w j (hcmd ▸ hj) ▸ (congrFun (congrFun hin w) j),
    fun w j op hop => hinv.cmd_inBounds w j op (hcmd ▸ hop),
    hinv.onBackdoor_wires q hle, hinv.onBackdoor_opened q hle⟩

/-- **Execution state invariant of `fAuthGMW`:** every state reachable along any execution preserves
`AuthGMWExecInv n (cap κ)`. -/
theorem execMachine_fAuthGMW_inv {n : ℕ} {AdvQ AdvR α : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) α)
    {st₀ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fAuthGMW n cap).toProtocol A κ C).init.eval.support)
    {a : α} {st₁ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW n cap).toProtocol A κ C).runFrom prog st₀)).support) :
    AuthGMWExecInv n (cap κ) st₁.2 := by
  have hinit : AuthGMWExecInv n (cap κ) st₀.2 := by
    have hP := (mem_support_execMachine_init hst₀).2
    supp_cases hP [IdealFunctionality.toProtocol, fAuthGMW] with hP
    rw [hP]
    exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h)⟩
  refine execMachine_invariant_of_mem_support_runFrom (fAuthGMW n cap).toProtocol A κ C
    (fun s s' => AuthGMWExecInv n (cap κ) s → AuthGMWExecInv n (cap κ) s')
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (fun q₀ s₀ r₀ hr₀ hs => ?_) prog st₀ hx hinit
  rcases q₀ with ⟨i, x⟩ | q₀
  · rw [Machine.mem_support_closeEval_pure.mp hr₀]
    exact hs.onInput i x
  · rw [Machine.mem_support_closeEval_pure.mp hr₀]
    exact hs.onBackdoor q₀

/-- **Execution monotonicity of `fAuthGMW`:** starting from any reachable state `st₀` (at
`(execMachine (fAuthGMW n cap).toProtocol A κ C).init.eval.support`), every step advances
`AuthGMWState` monotonically (`st₀.2.Le st₁.2`). -/
theorem execMachine_fAuthGMW_monotone {n : ℕ} {AdvQ AdvR α : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) α)
    {st₀ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fAuthGMW n cap).toProtocol A κ C).init.eval.support)
    {a : α} {st₁ : (execMachine (fAuthGMW n cap).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW n cap).toProtocol A κ C).runFrom prog st₀)).support) :
    st₀.2.Le st₁.2 := by
  have hinit : AuthGMWExecInv n (cap κ) st₀.2 :=
    execMachine_fAuthGMW_inv cap A κ C (pure () : ProbOracleComp _ Unit) hst₀ (a := ())
      (by simp [Machine.runFrom_pure, Machine.closeEval_pure])
  have hpair := execMachine_invariant_of_mem_support_runFrom (fAuthGMW n cap).toProtocol A κ C
    (fun s s' => AuthGMWExecInv n (cap κ) s → AuthGMWExecInv n (cap κ) s' ∧ s.Le s')
    (fun _ h => ⟨h, .refl _⟩)
    (fun h₁₂ h₂₃ h =>
      let ⟨h₂, l₁₂⟩ := h₁₂ h
      let ⟨h₃, l₂₃⟩ := h₂₃ h₂
      ⟨h₃, l₁₂.trans l₂₃⟩)
    (fun q₀ s₀ r₀ hr₀ hs => by
      rcases q₀ with ⟨i, x⟩ | q₀
      · rw [Machine.mem_support_closeEval_pure.mp hr₀]
        exact ⟨hs.onInput i x, AuthGMWState.le_onInput i x hs.cmd_none_input⟩
      · rw [Machine.mem_support_closeEval_pure.mp hr₀]
        exact ⟨hs.onBackdoor q₀, AuthGMWState.le_onBackdoor q₀ s₀⟩)
    prog st₀ hx hinit
  exact hpair.2

/-- Passive consensus/integrity monitor state for `fAuthGMW`: forwards every `AuthGMWState` step
verbatim while recording if any `queryOpen w` output contradicts unanimous agreement or if any
wire definition violates `w < cap`, unanimous `wireCmd`, or `evalWireOp`. -/
structure AuthGMWMonitorState (n : ℕ) : Type where
  /-- Underlying `fAuthGMW` state. -/
  gmw : AuthGMWState n
  /-- Raised if any observed output or wire definition violates consensus/bounds. -/
  consensusBroken : Bool := false

/-- Monitored `fAuthGMW` party step matching `AuthGMWState.onInput` verbatim on `(out, gmw')`. -/
@[expose] noncomputable def AuthGMWMonitorState.input {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (s : AuthGMWMonitorState n) : Option AuthGMWOutput × AuthGMWMonitorState n :=
  let step := s.gmw.onInput i x
  let broken' := s.consensusBroken ||
    match x, step.1 with
    | .queryOpen w, some (.opened b) =>
      letI := Classical.propDecidable
      !(decide (w < step.2.cap ∧ step.2.wires w = some b ∧
          ∀ j : Fin n, step.2.openVote w i j = true) &&
        decide (w < step.2.cap ∧ ∃ op : AuthGMWWireOp n, op.inBounds step.2.cap = true ∧
          (∀ j : Fin n, step.2.wireCmd w j = some op) ∧ step.2.evalWireOp w op = some b))
    | _, _ => false
  (step.1, { gmw := step.2, consensusBroken := broken' })

/-- Monitored `fAuthGMW` backdoor step matching `AuthGMWState.onBackdoor` verbatim on
`(r, gmw')`. -/
@[expose] noncomputable def AuthGMWMonitorState.backdoor {n : ℕ} (q : AuthGMWBackQ n)
    (s : AuthGMWMonitorState n) : AuthGMWBackR n × AuthGMWMonitorState n :=
  let step := s.gmw.onBackdoor q
  let broken' := s.consensusBroken ||
    match q with
    | .deliverWire w _ =>
      match step.2.wires w with
      | some b =>
        letI := Classical.propDecidable
        !decide (w < step.2.cap ∧ ∃ op : AuthGMWWireOp n, op.inBounds step.2.cap = true ∧
          (∀ j : Fin n, step.2.wireCmd w j = some op) ∧ step.2.evalWireOp w op = some b)
      | none => false
    | _ => false
  (step.1, { gmw := step.2, consensusBroken := broken' })

/-- Passive invariant-monitored `fAuthGMW` ideal functionality. -/
@[expose] noncomputable def fAuthGMWMonitor (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := AuthGMWMonitorState n
  init κ _ := pure { gmw := { cap := cap κ } }
  onInput i x s := pure (AuthGMWMonitorState.input i x s)
  onBackdoor q s := pure (AuthGMWMonitorState.backdoor q s)

/-- `fAuthGMWMonitor n cap` induces the exact same `exec` distribution as `fAuthGMW n cap` for
every adversary `A`, corruption set `C`, environment `Z`, security parameter `κ`, and `z`. -/
theorem exec_fAuthGMWMonitor_eq {n : ℕ} {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fAuthGMWMonitor n cap).toProtocol A C Z κ z =
      exec (fAuthGMW n cap).toProtocol A C Z κ z := by
  let P := (fAuthGMW n cap).toProtocol κ C
  let PM := (fAuthGMWMonitor n cap).toProtocol κ C
  let s₀ : AuthGMWMonitorState n := { gmw := { cap := cap κ } }
  let s₁ : AuthGMWState n := s₀.gmw
  rw [exec_eq_exec_dummy (fAuthGMWMonitor n cap).toProtocol,
    exec_eq_exec_dummy (fAuthGMW n cap).toProtocol, exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link]
  rw [show (corruptRouter C ((fAuthGMWMonitor n cap).toProtocol κ C)).init = pure s₀ from rfl,
    show (corruptRouter C ((fAuthGMW n cap).toProtocol κ C)).init = pure s₁ from rfl]
  erw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  refine congrArg Machine.closeProgram ?_
  have hStep : ∀ q (s : AuthGMWMonitorState n),
      (P.handle q).run s.gmw =
        Prod.map _root_.id AuthGMWMonitorState.gmw <$> (PM.handle q).run s := by
    rintro (⟨i, x⟩ | bq) s <;>
    · change ProbOracleComp.sample (pure _) =
        Prod.map _root_.id AuthGMWMonitorState.gmw <$> ProbOracleComp.sample (pure _)
      rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure]
      rfl
  have hrun := Machine.runFrom_map_state (corruptRouter C P) (corruptRouter C PM)
    AuthGMWMonitorState.gmw (handle_corruptRouter_map_state C P PM AuthGMWMonitorState.gmw hStep)
    (absorbAdversary C A Z κ z) s₀
  change Prod.fst <$> (corruptRouter C PM).runFrom (absorbAdversary C A Z κ z) s₀ =
    Prod.fst <$> (corruptRouter C P).runFrom (absorbAdversary C A Z κ z) s₁
  rw [hrun, Functor.map_map]
  rfl

/-- Concrete UC consensus soundness game for `AuthGMWMonitor`-typed ideal functionalities. -/
@[expose] noncomputable def authGMWConsensusGame {n : ℕ} {AdvQ AdvR : Type}
    (F : IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n))
    (extractBroken : F.State → Bool)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) (κ : ℕ) : Game :=
  ((ProbComp.eval (execMachine F.toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => extractBroken s)

private theorem authGMWMonitorInv_step_in {n : ℕ} (capVal : ℕ) (i : Fin n)
    (x : AuthGMWInput n) {s : AuthGMWMonitorState n} (hinv : AuthGMWExecInv n capVal s.gmw)
    (hbr : s.consensusBroken = false) :
    AuthGMWExecInv n capVal (AuthGMWMonitorState.input i x s).2.gmw ∧
      (AuthGMWMonitorState.input i x s).2.consensusBroken = false := by
  have hinv' := hinv.onInput i x
  refine ⟨hinv', ?_⟩
  dsimp only [AuthGMWMonitorState.input]
  rw [hbr, Bool.false_or]
  cases x with
  | queryOpen w =>
    by_cases hcond : w < s.gmw.cap ∧ s.gmw.opened w i = true
    · have hstep : s.gmw.onInput i (.queryOpen w) = ((s.gmw.wires w).map .opened, s.gmw) := by
        simp [AuthGMWState.onInput, hcond]
      rw [hstep]
      cases hw : s.gmw.wires w with
      | none => simp
      | some b =>
        obtain ⟨_, op, hopb, hall, hev⟩ := hinv.wires_spec w b hw
        obtain ⟨_, _, hov⟩ := hinv.opened_spec w i hcond.2
        simp only [Option.map_some, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hcond.1, hw, hov⟩, ⟨hcond.1, op, hinv.cap_eq ▸ hopb, hall, hev⟩⟩
    · by_cases hab : s.gmw.aborted = true
      · have hstep : s.gmw.onInput i (.queryOpen w) = (some .aborted, s.gmw) := by
          simp [AuthGMWState.onInput, hcond, hab]
        simp [hstep]
      · have hstep : s.gmw.onInput i (.queryOpen w) = (none, s.gmw) := by
          simp [AuthGMWState.onInput, hcond, hab]
        simp [hstep]
  | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ => rfl

private theorem authGMWMonitorInv_step_back {n : ℕ} (capVal : ℕ) (q : AuthGMWBackQ n)
    {s : AuthGMWMonitorState n} (hinv : AuthGMWExecInv n capVal s.gmw)
    (hbr : s.consensusBroken = false) :
    AuthGMWExecInv n capVal (AuthGMWMonitorState.backdoor q s).2.gmw ∧
      (AuthGMWMonitorState.backdoor q s).2.consensusBroken = false := by
  have hinv' := hinv.onBackdoor q
  refine ⟨hinv', ?_⟩
  dsimp only [AuthGMWMonitorState.backdoor]
  rw [hbr, Bool.false_or]
  cases q with
  | deliverWire w op =>
    cases hw : (s.gmw.onBackdoor (.deliverWire w op)).2.wires w with
    | none => simp [hw]
    | some b =>
      simp only [hw, Bool.not_eq_false', decide_eq_true_eq]
      obtain ⟨hwc, op', hopb, hall, hev⟩ := hinv'.wires_spec w b hw
      exact ⟨hinv'.cap_eq ▸ hwc, op', hinv'.cap_eq ▸ hopb, hall, hev⟩
  | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ | abort => rfl

/-- `authGMWConsensusGame` against `fAuthGMWMonitor n cap` outputs `false` almost surely for
every adversary `A`, corruption set `C`, `z`, `Z`, and `κ`. -/
theorem authGMWConsensusGame_eq_pure_false {n : ℕ} {AdvQ AdvR : Type} (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) (κ : ℕ) :
    authGMWConsensusGame (fAuthGMWMonitor n cap) AuthGMWMonitorState.consensusBroken A C z Z κ =
      PMF.pure false := by
  refine PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ =>
    PMF.map_eq_pure_iff.mpr fun ⟨out, ⟨stA₁, s₁⟩⟩ hrun => ?_
  dsimp only
  have hP₀ : st₀.2 = { gmw := { cap := cap κ } } := by
    have hmem := (mem_support_execMachine_init hst₀).2
    simp only [corruptRouter, IdealFunctionality.toProtocol, fAuthGMWMonitor,
      ProbComp.eval_pure, PMF.support_pure] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hInit : AuthGMWExecInv n (cap κ) st₀.2.gmw ∧ st₀.2.consensusBroken = false :=
    hP₀ ▸ ⟨⟨rfl, fun _ _ _ => rfl, fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h)⟩, rfl⟩
  have hFin := execMachine_invariant_of_mem_support_runFrom (fAuthGMWMonitor n cap).toProtocol A κ C
    (fun a b => (AuthGMWExecInv n (cap κ) a.gmw ∧ a.consensusBroken = false) →
      AuthGMWExecInv n (cap κ) b.gmw ∧ b.consensusBroken = false)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h))
    (fun q₀ s₀ r₀ hr₀ ⟨hi, hb⟩ => by
      rcases q₀ with ⟨i, x⟩ | q₀
      · have heq : r₀.2 = (AuthGMWMonitorState.input i x s₀).2 := by
          dsimp only [IdealFunctionality.toProtocol, fAuthGMWMonitor, StateT.run] at hr₀
          rw [Machine.closeEval_sample, ProbComp.eval_pure] at hr₀
          erw [PMF.mem_support_pure_iff] at hr₀
          exact congrArg Prod.snd hr₀
        rw [heq]
        exact authGMWMonitorInv_step_in (cap κ) i x hi hb
      · have heq : r₀.2 = (AuthGMWMonitorState.backdoor q₀ s₀).2 := by
          dsimp only [IdealFunctionality.toProtocol, fAuthGMWMonitor, StateT.run] at hr₀
          rw [Machine.closeEval_sample, ProbComp.eval_pure] at hr₀
          erw [PMF.mem_support_pure_iff] at hr₀
          exact congrArg Prod.snd hr₀
        rw [heq]
        exact authGMWMonitorInv_step_back (cap κ) q₀ hi hb)
    (Z κ z) st₀ hrun hInit
  exact hFin.2

/-- **Unconditional `0`-error consensus & opening soundness of `fAuthGMW`:** over arbitrary `A`,
`C`, `z`, `{Resource}`, and `Within`, `fAuthGMWMonitor` (execution-identical to `fAuthGMW`) never
raises `consensusBroken`. -/
theorem fAuthGMW_consensus_succWithin {n : ℕ} {AdvQ AdvR : Type} {Resource : Type*}
    (cap : ℕ → ℕ)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR → Prop) :
    Game.SuccWithin
      (authGMWConsensusGame (fAuthGMWMonitor n cap) AuthGMWMonitorState.consensusBroken A C z)
      Within (fun _ _ => 0) := fun κ _ Z _ => by
  simp [authGMWConsensusGame_eq_pure_false, Game.succProbability]

/-- Environment wrapper rewriting party `.commitInput w owner b` inputs via `f w owner b` while
leaving all other party and adversary queries untouched. -/
@[expose] def mapAuthGMWInputEnv {n : ℕ} {AdvQ AdvR : Type} (f : ℕ → Fin n → Bool → Bool)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) :
    Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR := fun κ z =>
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)) (.inl k))
      fun
        | .inl (i, .commitInput w owner b) =>
          ProbOracleComp.query
            (spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
            (.inl (i, .commitInput w owner (f w owner b)))
        | q =>
          ProbOracleComp.query
            (spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) q)
    (Z κ z)

/-- Syntactic guard asserting an environment program never votes `.openTo` on party `i₀`. -/
@[expose] def AuthGMWNoOpenVote {n : ℕ} {AdvQ AdvR α : Type} (i₀ : Fin n)
    (prog : ProbOracleComp (execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (Sum.elim (fun p => match p.2 with | .openTo _ _ => p.1 ≠ i₀ | _ => True) (fun _ => True))
    prog

private def AuthGMWBitBlindRel {n : ℕ} (i₀ : Fin n) (s₀ s₁ : AuthGMWState n) : Prop :=
  s₀.cap = s₁.cap ∧ s₀.wireCmd = s₁.wireCmd ∧ s₀.aborted = s₁.aborted ∧
    (∀ w, (s₀.wires w).isSome = (s₁.wires w).isSome) ∧
    (∀ w j, (s₀.inputVal w j).isSome = (s₁.inputVal w j).isSome) ∧
    (s₀.openVote = s₁.openVote ∧ ∀ w r, s₀.openVote w r i₀ = false) ∧
    (∀ w r, s₀.opened w r = false ∧ s₁.opened w r = false)

private theorem AuthGMWBitBlindRel.evalWireOp_isSome {n : ℕ} {i₀ : Fin n}
    {s₀ s₁ : AuthGMWState n} (hrel : AuthGMWBitBlindRel i₀ s₀ s₁) (w : ℕ)
    (op : AuthGMWWireOp n) :
    (s₀.evalWireOp w op).isSome = (s₁.evalWireOp w op).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [s₀.evalWireOp_isSome_iff_deps, s₁.evalWireOp_isSome_iff_deps]
  cases op with
  | input owner => simp [hrel.2.2.2.2.1]
  | gate _ => simp [hrel.2.2.2.1]

private theorem AuthGMWBitBlindRel.onCommitInput {n : ℕ} {i₀ : Fin n}
    (i : Fin n) (w : ℕ) (owner : Fin n) (b₀ b₁ : Bool)
    {s₀ s₁ : AuthGMWState n} (hrel : AuthGMWBitBlindRel i₀ s₀ s₁) :
    (s₀.onInput i (.commitInput w owner b₀)).1 =
        (s₁.onInput i (.commitInput w owner b₁)).1 ∧
      AuthGMWBitBlindRel i₀ (s₀.onInput i (.commitInput w owner b₀)).2
        (s₁.onInput i (.commitInput w owner b₁)).2 := by
  obtain ⟨hc, hcmd, hab, hw, hin, hov, ho⟩ := hrel
  dsimp only [AuthGMWState.onInput]
  have hiff : (w < s₀.cap ∧ (s₀.wireCmd w i).isNone = true) ↔
      (w < s₁.cap ∧ (s₁.wireCmd w i).isNone = true) := by simp [hc, hcmd]
  by_cases hcond : w < s₀.cap ∧ (s₀.wireCmd w i).isNone = true
  · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
    refine ⟨rfl, hc, ?_, hab, hw, fun w' j => ?_, hov, ho⟩
    · funext w' j
      by_cases hwi : w' = w ∧ j = i
      · simp [hwi]
      · simp [hwi, hcmd]
    · by_cases hio : i = owner
      · simp only [hio, ↓reduceIte]
        by_cases hwo : w' = w ∧ j = owner
        · simp [hwo]
        · simp [hwo, hin w' j]
      · simp [hio, hin w' j]
  · rw [ite_eq_right hcond, ite_eq_right (hiff.not.mp hcond)]
    exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩

private def authGMWMapInput {n : ℕ} (f : ℕ → Fin n → Bool → Bool) :
    AuthGMWInput n → AuthGMWInput n
  | .commitInput w owner b => .commitInput w owner (f w owner b)
  | y => y

private theorem AuthGMWBitBlindRel.onInput {n : ℕ} {i₀ : Fin n}
    (i : Fin n) (f : ℕ → Fin n → Bool → Bool) (x : AuthGMWInput n)
    (hx : match x with | .openTo _ _ => i ≠ i₀ | _ => True)
    {s₀ s₁ : AuthGMWState n} (hrel : AuthGMWBitBlindRel i₀ s₀ s₁) :
    (s₀.onInput i (authGMWMapInput f x)).1 = (s₁.onInput i x).1 ∧
      AuthGMWBitBlindRel i₀ (s₀.onInput i (authGMWMapInput f x)).2 (s₁.onInput i x).2 := by
  obtain ⟨hc, hcmd, hab, hw, hin, hov, ho⟩ := hrel
  cases x with
  | commitInput w owner b =>
    exact AuthGMWBitBlindRel.onCommitInput i w owner (f w owner b) b
      ⟨hc, hcmd, hab, hw, hin, hov, ho⟩
  | gate w op =>
    dsimp only [authGMWMapInput, AuthGMWState.onInput]
    rw [hc, hcmd]
    split_ifs
    · exact ⟨rfl, rfl, rfl, hab, hw, hin, hov, ho⟩
    · exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
  | openTo w r =>
    dsimp only [authGMWMapInput, AuthGMWState.onInput]
    rw [hc]
    split_ifs
    · refine ⟨rfl, rfl, hcmd, hab, hw, hin, ⟨?_, fun w' r' => ?_⟩, ho⟩
      · funext w' r' j
        by_cases hwrj : w' = w ∧ r' = r ∧ j = i
        · simp [hwrj]
        · simp [hwrj, hov.1]
      · simp [Ne.symm hx, hov.2 w' r']
    · exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
  | queryWire w =>
    dsimp only [authGMWMapInput, AuthGMWState.onInput]
    rw [hc, hw w, hab]
    split_ifs <;> exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
  | queryOpen w =>
    dsimp only [authGMWMapInput, AuthGMWState.onInput]
    rw [hc, (ho w i).1, (ho w i).2, hab]
    simp only [Bool.false_eq_true, and_false, ↓reduceIte]
    split_ifs <;> exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩

private theorem AuthGMWBitBlindRel.onBackdoor {n : ℕ} {i₀ : Fin n} (q : AuthGMWBackQ n)
    {s₀ s₁ : AuthGMWState n} (hrel : AuthGMWBitBlindRel i₀ s₀ s₁) :
    (s₀.onBackdoor q).1 = (s₁.onBackdoor q).1 ∧
      AuthGMWBitBlindRel i₀ (s₀.onBackdoor q).2 (s₁.onBackdoor q).2 := by
  have heval := hrel.evalWireOp_isSome
  obtain ⟨hc, hcmd, hab, hw, hin, hov, ho⟩ := hrel
  cases q with
  | queryWire w op =>
    dsimp only [AuthGMWState.onBackdoor]
    rw [hc, hcmd, hw w, hab]
    split_ifs <;> exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
  | queryOpen w r =>
    dsimp only [AuthGMWState.onBackdoor]
    rw [hc, hov.1, (ho w r).1, (ho w r).2, hab]
    split_ifs <;> exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
  | deliverWire w op =>
    have hwn : (s₀.wires w).isNone = (s₁.wires w).isNone := by
      cases h₀ : s₀.wires w <;> cases h₁ : s₁.wires w
      · rfl
      · have hw0 := hw w; simp [h₀, h₁] at hw0
      · have hw0 := hw w; simp [h₀, h₁] at hw0
      · rfl
    dsimp only [AuthGMWState.onBackdoor]
    rw [hc, hab, hcmd, hwn]
    split_ifs
    · cases h₀ : s₀.evalWireOp w op <;> cases h₁ : s₁.evalWireOp w op
      · dsimp only
        exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
      · have he := heval w op; rw [h₀, h₁] at he; cases he
      · have he := heval w op; rw [h₀, h₁] at he; cases he
      · dsimp only
        refine ⟨rfl, rfl, rfl, rfl, fun w' => ?_, hin, hov, ho⟩
        by_cases hw' : w' = w
        · simp [hw']
        · simp [hw', hw w']
    · exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
  | deliverOpen w r =>
    dsimp only [AuthGMWState.onBackdoor]
    rw [hc, hab, hw w, hov.1]
    split_ifs with hcond
    · exfalso
      have hi := hcond.2.2.2 i₀
      simp [← hov.1, hov.2 w r] at hi
    · exact ⟨rfl, hc, hcmd, hab, hw, hin, hov, ho⟩
  | abort => exact ⟨rfl, hc, hcmd, rfl, hw, hin, hov, ho⟩

private theorem authGMWMapInput_id {n : ℕ} (x : AuthGMWInput n) :
    authGMWMapInput (fun _ _ b => b) x = x := by
  cases x <;> rfl

private theorem corruptRouter_fAuthGMW_bitBlind_net {n : ℕ} {α β : Type}
    (i₀ : Fin n) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (hi₀ : i₀ ∉ C)
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) α)
    (s₀ s₁ : AuthGMWState n) (hs : AuthGMWBitBlindRel i₀ s₀ s₁)
    (f g : α × AuthGMWState n → ProbOracleComp OracleSpec.empty β)
    (hfg : ∀ a s₀' s₁', AuthGMWBitBlindRel i₀ s₀' s₁' → f (a, s₀') = g (a, s₁')) :
    ((corruptRouter C ((fAuthGMW n cap).toProtocol κ C)).runFrom (liftNet prog) s₀ >>= f) =
      ((corruptRouter C ((fAuthGMW n cap).toProtocol κ C)).runFrom (liftNet prog) s₁ >>= g) := by
  let Rnet := corruptRouter C ((fAuthGMW n cap).toProtocol κ C)
  refine Machine.runFrom_interpret_intertwine Rnet Rnet
    (fun q => ProbOracleComp.query (Sum.inr q)) (fun q => ProbOracleComp.query (Sum.inr q))
    (fun _ => True) (AuthGMWBitBlindRel i₀) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    s₀ s₁ hs f g hfg fun q sf₀ sf₁ k₀ k₁ _ hsf hk => ?_
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hne : ∀ y : AuthGMWInput n,
          match y with | .openTo _ _ => i ≠ i₀ | _ => True := fun
        | .openTo _ _ => fun h => hi₀ (h ▸ hi)
        | .commitInput _ _ _ | .gate _ _ | .queryWire _ | .queryOpen _ => trivial
      have hx := hsf.onInput i (fun _ _ b => b) x (hne x)
      rw [authGMWMapInput_id x] at hx
      uc_norm [Rnet, corruptRouter_handle_inr_inl_of_mem C _ hi, IdealFunctionality.toProtocol,
        fAuthGMW, Functor.map, StateT.map, StateT.run, hx.1]
      exact hk (.inl (sf₁.onInput i x).1) _ _ hx.2
    · uc_norm [Rnet, corruptRouter_handle_inr_inl_of_notMem C _ hi]
      exact hk (.inl none) sf₀ sf₁ hsf
  · have hbq := hsf.onBackdoor bq
    uc_norm [Rnet, corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fAuthGMW,
      Functor.map, StateT.map, StateT.run, hbq.1]
    exact hk (.inr (sf₁.onBackdoor bq).1) _ _ hbq.2

/-- Whenever honest party `i₀ ∉ C` never votes `.openTo`, transforming all party `.commitInput`
bits via `f w owner b` yields the exact same UC execution distribution against `fAuthGMW n cap`. -/
theorem exec_fAuthGMW_mapInput_eq {n : ℕ} {AdvQ AdvR : Type} (i₀ : Fin n) (cap : ℕ → ℕ)
    (f : ℕ → Fin n → Bool → Bool)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (hi₀ : i₀ ∉ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hZ : AuthGMWNoOpenVote i₀ (Z κ z)) :
    exec (fAuthGMW n cap).toProtocol A C (mapAuthGMWInputEnv f Z) κ z =
      exec (fAuthGMW n cap).toProtocol A C Z κ z := by
  let spec := execSpec n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR
  let EM := execMachine (fAuthGMW n cap).toProtocol A κ C
  let qMap : (q : (Fin n × AuthGMWInput n) ⊕ AdvQ) → ProbOracleComp spec (spec q)
    | .inl (i, .commitInput w owner b) =>
      ProbOracleComp.query (spec := spec) (.inl (i, .commitInput w owner (f w owner b)))
    | q => ProbOracleComp.query (spec := spec) q
  have hinit : (execMachine (fAuthGMW n cap).toProtocol A κ C).init =
      (fun sA => ((sA, ({ cap := cap κ } : AuthGMWState n)) : EM.State)) <$> (A κ C).init := by
    uc_norm [EM, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, bind_pure_comp]
  uc_norm [exec, Machine.run, Machine.link, mapAuthGMWInputEnv, hinit]
  refine bind_congr fun (sA : (A κ C).State) => ?_
  rw [← Machine.closeProgram_map, ← Machine.closeProgram_map]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  have hsum : OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec spec)
      (.inl k)) ProbOracleComp.query = OracleComp.query :=
    funext fun q => by cases q <;> rfl
  have hinter := Machine.runFrom_interpret_intertwine EM EM qMap ProbOracleComp.query
    (Sum.elim (fun p => match p.2 with | .openTo _ _ => p.1 ≠ i₀ | _ => True) (fun _ => True))
    (fun st₀ st₁ => st₀.1 = st₁.1 ∧ AuthGMWBitBlindRel i₀ st₀.2 st₁.2)
    (Z κ z) hZ (sA, { cap := cap κ }) (sA, { cap := cap κ })
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ⟨rfl, fun _ _ => rfl⟩,
      fun _ _ => ⟨rfl, rfl⟩⟩
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q st₀ st₁ k₀ k₁ hq ⟨hA, hrel⟩ hk => by
      rcases q with ⟨i, inp⟩ | a
      · have hx := hrel.onInput i f inp (by simpa using hq)
        cases inp <;> dsimp only [qMap] <;> rw [Machine.runFrom_query, Machine.runFrom_query] <;>
          dsimp only [EM]
        all_goals
          by_cases hi : i ∈ C
          · simp only [execMachine_handle_inl_of_mem _ A κ C hi]
            uc_norm [StateT.run]
            exact hk none _ _ ⟨hA, hrel⟩
          · simp only [execMachine_handle_inl_of_notMem _ A κ C hi]
            dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
              IdealFunctionality.toProtocol, fAuthGMW] at st₀ st₁ k₀ k₁ hk
            uc_norm [IdealFunctionality.toProtocol, fAuthGMW, StateT.map, StateT.run,
              authGMWMapInput, map_pure, pure_bind]
            dsimp only [authGMWMapInput] at hx
            rw [hA, hx.1]
            exact hk _ _ _ ⟨rfl, hx.2⟩
      · dsimp only [qMap]
        rw [Machine.runFrom_query, Machine.runFrom_query]
        dsimp only [EM]
        rw [execMachine_handle_inr, execMachine_handle_inr]
        dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
          IdealFunctionality.toProtocol, fAuthGMW] at st₀ st₁ k₀ k₁ hk
        uc_norm [hA, map_eq_pure_bind]
        exact corruptRouter_fAuthGMW_bitBlind_net i₀ cap κ C hi₀ (((A κ C).handle a).run st₁.1)
          st₀.2 st₁.2 hrel (fun ⟨⟨r, sA'⟩, sF'⟩ => k₀ (r, (sA', sF')))
          (fun ⟨⟨r, sA'⟩, sF'⟩ => k₁ (r, (sA', sF')))
          fun ⟨r, sA'⟩ s₀' s₁' hs' => hk r (sA', s₀') (sA', s₁') ⟨rfl, hs'⟩
  dsimp only [EM, qMap] at hinter
  rw [hsum, OracleComp.interpret_query_eq_self] at hinter
  exact hinter

/-- **Pre-opening `0`-error input privacy of `fAuthGMW`:** whenever honest party `i₀ ∉ C` never
submits `.openTo` under `Within`, rewriting all committed party input bits via `f w owner b` has
zero distinguishing advantage. -/
theorem fAuthGMW_preOpen_indistinguishableWithin {n : ℕ} {AdvQ AdvR : Type} {Resource : Type*}
    (i₀ : Fin n) (cap : ℕ → ℕ) (f : ℕ → Fin n → Bool → Bool)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      AdvQ AdvR)
    (C : Finset (Fin n)) (hi₀ : i₀ ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR → Prop)
    (hno : ∀ κ r Z, Within κ r Z → AuthGMWNoOpenVote i₀ (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fAuthGMW n cap).toProtocol A C (mapAuthGMWInputEnv f Z) κ z).eval)
      (fun Z κ => (exec (fAuthGMW n cap).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun κ r Z hZ => by
    dsimp only
    rw [exec_fAuthGMW_mapInput_eq i₀ cap f A C hi₀ Z κ z (hno κ r Z hZ), Game.advantage_self]

/-! ### 5. Sharpness and separation witnesses -/

/-- The `4`-bit party reply bound on `authGMWPartyPort` is sharp: any truncation to `k ≤ 3` bits
identifies `some (.opened false)` and `some (.opened true)`, whereas `4` bits distinguish them. -/
theorem authGMWPartyPort_reply_sharp (n : ℕ) [NeZero n] :
    (∀ k ≤ 3,
      List.take k ((authGMWPartyPort n).reply (some (.opened false))) =
        List.take k ((authGMWPartyPort n).reply (some (.opened true)))) ∧
      ((authGMWPartyPort n).reply (some (.opened false))).length = 4 ∧
      (authGMWPartyPort n).reply (some (.opened false)) ≠
        (authGMWPartyPort n).reply (some (.opened true)) := by
  simp only [authGMWPartyPort, WordPort.party, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, encSilentOption]
  refine ⟨fun k hk => ?_, by decide, by decide⟩
  interval_cases k <;> decide

/-- Single-wire `1`-party capacity probe: party `0` commits `true` on wire `0`, asks
`dummyAdversary` to deliver wire `0`, votes `.openTo 0 0`, asks `dummyAdversary` to deliver the
opening, and returns whether `queryOpen 0` yields `some (.opened true)`. -/
@[expose] def authGMWCapProbe :
    Environment 1 (AuthGMWInput 1) AuthGMWOutput
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) := fun _ _ => do
  let _ ← queryParty (0 : Fin 1) (.commitInput 0 0 true)
  let _ ← queryAdv (Sum.inr (.deliverWire 0 (.input 0)))
  let _ ← queryParty (0 : Fin 1) (.openTo 0 0)
  let _ ← queryAdv (Sum.inr (.deliverOpen 0 0))
  let out ← queryParty (0 : Fin 1) (.queryOpen 0)
  return out == some (.opened true)

/-- **Capacity-bound sharpness:** `authGMWCapProbe` executes `true` with probability `0` against
`fAuthGMW 1 (fun _ => 0)` and `1` against `fAuthGMW 1 (fun _ => 1)`, giving exact distinguishing
advantage `1`. -/
theorem authGMWCapProbe_separates :
    Game.advantage
      (exec (fAuthGMW 1 (fun _ => 0)).toProtocol
        (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 []).eval
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol
        (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 []).eval = 1 := by
  have h0 : exec (fAuthGMW 1 (fun _ => 0)).toProtocol
      (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 [] = pure false := by
    rw [exec_dummyAdversary]
    uc_norm [authGMWCapProbe, Machine.run, Machine.link, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, AuthGMWState.onInput, AuthGMWState.onBackdoor,
      StateT.run, queryParty, queryAdv]
  have h1 : exec (fAuthGMW 1 (fun _ => 1)).toProtocol
      (dummyAdversary 1 _ _) ∅ authGMWCapProbe 0 [] = pure true := by
    rw [exec_dummyAdversary]
    uc_norm [authGMWCapProbe, Machine.run, Machine.link, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, AuthGMWState.onInput, AuthGMWState.onBackdoor,
      AuthGMWState.evalWireOp, AuthGMWWireOp.inBounds, StateT.run, queryParty, queryAdv]
  rw [h0, h1, ProbComp.eval_pure, ProbComp.eval_pure]
  exact Game.advantage_pure_of_ne (by decide)

/-- Unchecked `fAuthGMW` monitor functionality missing unanimous opening authorization. -/
@[expose] noncomputable def fAuthGMWUncheckedMonitor (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := AuthGMWMonitorState n
  init κ _ := pure { gmw := { cap := cap κ } }
  onInput i x s := pure (AuthGMWMonitorState.input i x s)
  onBackdoor q s := pure <|
    match q with
    | .deliverOpen w r =>
      if w < s.gmw.cap ∧ !s.gmw.aborted ∧ (s.gmw.wires w).isSome then
        let gmw' :=
          { s.gmw with
            opened := fun w' r' => if w' = w ∧ r' = r then true else s.gmw.opened w' r' }
        let bad := !decide (∀ i : Fin n, s.gmw.openVote w r i = true)
        (.ack, { s with gmw := gmw', consensusBroken := s.consensusBroken || bad })
      else (.ack, s)
    | _ => AuthGMWMonitorState.backdoor q s

/-- `1`-party environment attacking `fAuthGMWUncheckedMonitor`: commits wire `0` and delivers an
opening without submitting `.openTo`, triggering `consensusBroken = true`. -/
@[expose] def authGMWConsensusAttack :
    Environment 1 (AuthGMWInput 1) AuthGMWOutput
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) := fun _ _ => do
  let _ ← queryParty (0 : Fin 1) (.commitInput 0 0 true)
  let _ ← queryAdv (Sum.inr (.deliverWire 0 (.input 0)))
  let _ ← queryAdv (Sum.inr (.deliverOpen 0 0))
  return true

private theorem authGMWConsensusGame_dummy {n : ℕ}
    (F : IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n))
    (extractBroken : F.State → Bool) (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) (κ : ℕ) :
    authGMWConsensusGame F extractBroken (dummyAdversary n _ _) C z Z κ =
      ((ProbComp.eval (F.init κ C)).bind fun s₀ =>
        (Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom (Z κ z) s₀)).map
          fun (_, s) => extractBroken s) := by
  let R := corruptRouter C (F.toProtocol κ C)
  let EM := execMachine F.toProtocol (dummyAdversary n _ _) κ C
  have hinit : EM.init = (fun s => (PUnit.unit, s)) <$> F.init κ C := by
    uc_norm [EM, execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, IdealFunctionality.toProtocol, bind_pure_comp]
  have hmap : ∀ (s₀ : R.State),
      EM.runFrom (Z κ z) (PUnit.unit, s₀) =
        Prod.map _root_.id (fun s => (PUnit.unit, s)) <$> R.runFrom (Z κ z) s₀ := by
    intro s₀
    refine Machine.runFrom_map_state EM R (fun s => (PUnit.unit, s)) (fun q s => ?_) (Z κ z) s₀
    rcases q with ⟨i, x⟩ | a
    · by_cases hi : i ∈ C
      · erw [execMachine_handle_inl_of_mem _ _ κ C hi, corruptRouter_handle_inl_of_mem _ _ hi]
        uc_norm [StateT.run]
      · erw [execMachine_handle_inl_of_notMem _ _ κ C hi,
          corruptRouter_handle_inl_of_notMem _ _ hi]
        rfl
    · erw [execMachine_handle_inr]
      dsimp only [EM, execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
        Machine.id, R, liftNet, StateT.lift, StateT.run]
      rw [bind_pure_comp, Machine.liftRightProgram_map, Machine.liftRightProgram_query,
        Machine.runFrom_map, Machine.runFrom_query]
      simp only [Functor.map_map, StateT.run]
      rfl
  dsimp only [authGMWConsensusGame]
  change (ProbComp.eval EM.init).bind (fun st₀ =>
    (Machine.closeEval (EM.runFrom (Z κ z) st₀)).map fun (_, (_, s)) => extractBroken s) = _
  erw [hinit, ProbComp.eval_map, PMF.bind_map]
  congr 1
  funext s₀
  dsimp only [Function.comp]
  erw [hmap s₀, Machine.closeEval_map, PMF.map_comp]
  rfl

/-- **Consensus-soundness separation:** against `fAuthGMWUncheckedMonitor 1 (fun _ => 1)`,
`authGMWConsensusAttack` wins `authGMWConsensusGame` with probability `1 > 0`. -/
theorem authGMWConsensusAttack_wins_unchecked :
    Game.succProbability
      (authGMWConsensusGame (fAuthGMWUncheckedMonitor 1 (fun _ => 1))
        AuthGMWMonitorState.consensusBroken (dummyAdversary 1 _ _)
        ∅ [] authGMWConsensusAttack 0) = 1 := by
  have hrun : authGMWConsensusGame (fAuthGMWUncheckedMonitor 1 (fun _ => 1))
      AuthGMWMonitorState.consensusBroken (dummyAdversary 1 _ _)
      ∅ [] authGMWConsensusAttack 0 = PMF.pure true := by
    erw [authGMWConsensusGame_dummy]
    dsimp only [authGMWConsensusAttack]
    erw [show (fAuthGMWUncheckedMonitor 1 (fun _ => 1)).init 0 ∅ =
        pure { gmw := { cap := 1 } } from rfl, ProbComp.eval_pure, PMF.pure_bind]
    let R := corruptRouter (∅ : Finset (Fin 1))
      ((fAuthGMWUncheckedMonitor 1 (fun _ => 1)).toProtocol 0 ∅)
    let s1 : AuthGMWMonitorState 1 :=
      ⟨{ cap := 1
         inputVal := fun w' j => if w' = 0 ∧ j = (0 : Fin 1) then some true else none
         wireCmd := fun w' j => if w' = 0 ∧ j = (0 : Fin 1) then some (.input 0) else none }, false⟩
    let s2 : AuthGMWMonitorState 1 :=
      { gmw := { s1.gmw with wires := fun w' => if w' = 0 then some true else none } }
    let s3 : AuthGMWMonitorState 1 :=
      { gmw := { s2.gmw with opened := fun w' r' => if w' = 0 ∧ r' = 0 then true else false },
        consensusBroken := true }
    have h1 : (R.handle (.inl (0, .commitInput 0 0 true))).run { gmw := { cap := 1 } } =
        pure ((none : Option AuthGMWOutput), s1) := by
      rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]
      uc_norm [IdealFunctionality.toProtocol, fAuthGMWUncheckedMonitor, AuthGMWMonitorState.input,
        AuthGMWState.onInput, StateT.run, ProbOracleComp.sample_pure, ↓reduceIte, s1]
    have h2 : (R.handle (.inr (.inr (.deliverWire 0 (.input 0))))).run s1 =
        pure (.inr .ack, s2) := by
      have hs12 : s1.gmw.onBackdoor (.deliverWire 0 (.input 0)) = (.ack, s2.gmw) := by
        simp [AuthGMWState.onBackdoor, AuthGMWState.evalWireOp, AuthGMWWireOp.inBounds,
          Fin.forall_fin_one, s1, s2]
      rw [corruptRouter_handle_inr_inr]
      erw [StateT.run_map]
      dsimp only [IdealFunctionality.toProtocol, fAuthGMWUncheckedMonitor,
        AuthGMWMonitorState.backdoor, StateT.run]
      rw [hs12]
      erw [ProbOracleComp.sample_pure, map_pure]
      dsimp only [s1, s2]
      simp only [↓reduceIte]
      refine congrArg (pure (f := ProbOracleComp OracleSpec.empty))
        (Prod.ext rfl (congrArg (AuthGMWMonitorState.mk _) ?_))
      simp only [Bool.false_or, Bool.not_eq_false', decide_eq_true_eq]
      exact ⟨Nat.zero_lt_one, .input 0, rfl, fun j => by fin_cases j; simp,
        by simp [AuthGMWState.evalWireOp]⟩
    have h3 : (R.handle (.inr (.inr (.deliverOpen 0 0)))).run s2 = pure (.inr .ack, s3) := by
      rw [corruptRouter_handle_inr_inr]
      erw [StateT.run_map]
      uc_norm [IdealFunctionality.toProtocol, fAuthGMWUncheckedMonitor, StateT.run,
        ProbOracleComp.sample_pure, ↓reduceIte, map_pure, Fin.forall_fin_one, s2, s3]
    change PMF.map _ (Machine.closeEval (R.runFrom _ { gmw := { cap := 1 } })) = PMF.pure true
    erw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_query, h1,
      Machine.closeEval_pure, PMF.pure_bind, Machine.runFrom_bind, Machine.closeEval_bind,
      Machine.runFrom_query, h2, Machine.closeEval_pure, PMF.pure_bind, Machine.runFrom_bind,
      Machine.closeEval_bind, Machine.runFrom_query, h3, Machine.closeEval_pure, PMF.pure_bind]
    rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rw [hrun]
  exact Game.succProbability_eq_one_iff.mpr rfl

/-- `1`-party environment omitting the `AuthGMWNoOpenVote 0` guard: party `0` commits `true`,
votes `.openTo 0 0`, and reads `.opened true`, distinguishing input bit flipping. -/
@[expose] def authGMWOpenProbe :
    Environment 1 (AuthGMWInput 1) AuthGMWOutput
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) := authGMWCapProbe

/-- **Pre-opening guard sharpness:** dropping `AuthGMWNoOpenVote 0` lets `authGMWOpenProbe`
distinguish `mapAuthGMWInputEnv (fun _ _ b => !b)` from the identity environment against
`fAuthGMW 1 (fun _ => 1)` with advantage `1`. -/
theorem authGMWOpenProbe_separates :
    Game.advantage
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅
        (mapAuthGMWInputEnv (fun _ _ b => !b) authGMWOpenProbe) 0 []).eval
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol
        (dummyAdversary 1 _ _) ∅ authGMWOpenProbe 0 []).eval = 1 := by
  have hflip : exec (fAuthGMW 1 (fun _ => 1)).toProtocol
      (dummyAdversary 1 _ _) ∅ (mapAuthGMWInputEnv (fun _ _ b => !b) authGMWOpenProbe) 0 [] =
      pure false := by
    rw [exec_dummyAdversary]
    uc_norm [mapAuthGMWInputEnv, authGMWOpenProbe, authGMWCapProbe, Machine.run, Machine.link,
      corruptRouter, IdealFunctionality.toProtocol, fAuthGMW, AuthGMWState.onInput,
      AuthGMWState.onBackdoor, AuthGMWState.evalWireOp, AuthGMWWireOp.inBounds, StateT.run,
      queryParty, queryAdv]
  have hid : exec (fAuthGMW 1 (fun _ => 1)).toProtocol
      (dummyAdversary 1 _ _) ∅ authGMWOpenProbe 0 [] = pure true := by
    rw [exec_dummyAdversary]
    uc_norm [authGMWOpenProbe, authGMWCapProbe, Machine.run, Machine.link, corruptRouter,
      IdealFunctionality.toProtocol, fAuthGMW, AuthGMWState.onInput, AuthGMWState.onBackdoor,
      AuthGMWState.evalWireOp, AuthGMWWireOp.inBounds, StateT.run, queryParty, queryAdv]
  rw [hflip, hid, ProbComp.eval_pure, ProbComp.eval_pure]
  exact Game.advantage_pure_of_ne (by decide)

end Security

end Cslib.Crypto.Protocols.UC

end
