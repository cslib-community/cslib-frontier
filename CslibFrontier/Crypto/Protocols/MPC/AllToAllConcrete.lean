/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Concrete Communication Budgets, Closeness, and Broadcast Equivalences for `MPC.AllToAll`

Concrete-security interface for `CslibFrontier/Crypto/Protocols/MPC/AllToAll.lean` and
`CslibFrontier/Crypto/Protocols/MPC/Broadcast.lean`:

1. **Concrete round, communication, and oracle-cost formulas (`length_allPairs`, `mem_allPairs`,
   `receivedScheduleOfInbox_eq_iff`, `isCostBounded_msgStepsWith_run`,
   `isCostBounded_oracleBroadcastProtocol_run`):**
   * `allPairs m` has exact length `m * m` and contains every ordered pair `(s, r) : Fin m × Fin m`.
   * Party `i`'s `Received` transcript `receivedScheduleOfInbox i inbox L` ignores messages
     to `r ≠ i` (`receivedScheduleOfInbox_eq_iff`).
   * Running `msgStepsWith` (and hence `allToAllStepsWith` and `broadcastSteps`) costs `0` queries
     and `0` private samples under arbitrary `OracleComp.IsCostBounded` cost functions, while
     `oracleBroadcastProtocol op query payload finish` performs at most one external call
     `(.inr ⟨op, fun i => query i (x i)⟩)` and zero private coin samples, satisfying
     `OracleComp.IsCostBounded cost _ n ↔ cost (.inr ⟨op, fun i => query i (x i)⟩) ≤ n`.
2. **Coalition non-interference, broadcast characterization, and `CloseTo` stability
   (`allToAllStepsWith_restrict_evalWith_eq_of_eq_on`, `exists_broadcastSteps_evalWith_eq_iff`,
   `oracleBroadcastProtocol_evalWith_closeTo`):**
   * Messages delivered to honest parties `r ∉ I` do not affect coalition `I`'s received
     transcripts across arbitrary `finish` maps and oracle worlds `W₁, W₂`.
   * `allToAllStepsWith m send finish` agrees on `evalWith` with some `broadcastSteps` schedule
     if and only if `send s (st s)` is receiver-independent across `r₁, r₂`.
   * Replacing an `oracleBroadcastProtocol` oracle world within `CloseTo` statistical distance `ε`
     preserves `evalWith` within `ε`.

## Scope and gaps

* Typed `ProbOracleComp` cost bounds (`OracleComp.IsCostBounded`) count oracle queries and private
  samples on the typed `MultiOracleSpec` interface rather than Turing machine tape steps (`#5293`,
  `#11120`); serialized word-length encodings for plain schedules reside in
  `CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding` and
  `CslibFrontier.Crypto.Protocols.MPC.PolyTime`.

## Main results

* `Cslib.Crypto.Protocols.MPC.length_allPairs`,
  `Cslib.Crypto.Protocols.MPC.mem_allPairs`
* `Cslib.Crypto.Protocols.MPC.receivedScheduleOfInbox_eq_iff`
* `Cslib.Crypto.Protocols.MPC.isCostBounded_msgStepsWith_run`,
  `Cslib.Crypto.Protocols.MPC.isCostBounded_oracleBroadcastProtocol_run`
* `Cslib.Crypto.Protocols.MPC.allToAllStepsWith_restrict_evalWith_eq_of_eq_on`
* `Cslib.Crypto.Protocols.MPC.exists_broadcastSteps_evalWith_eq_iff`
* `Cslib.Crypto.Protocols.MPC.oracleBroadcastProtocol_evalWith_closeTo`
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability
open scoped ENNReal

/-! ### Round, communication, and `Received` non-interference formulas -/

/-- Exact total ordered-pair count `(allPairs m).length = m * m`. -/
@[simp] theorem length_allPairs (m : ℕ) : (allPairs m).length = m * m := by
  simp [allPairs, List.length_flatMap]

/-- Every ordered sender-receiver pair `p : Fin m × Fin m` appears in `allPairs m`. -/
theorem mem_allPairs {m : ℕ} (p : Fin m × Fin m) : p ∈ allPairs m := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨p.1, p.2, rfl⟩

/-- Non-interference characterization of `receivedScheduleOfInbox` along any pair schedule `L`:
party `i`'s transcripts for `inbox₁` and `inbox₂` coincide iff `inbox₁` and `inbox₂` agree on
every sender paired with receiver `i` in `L`. -/
theorem receivedScheduleOfInbox_eq_iff {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    (i : Fin m) (inbox₁ inbox₂ : Fin m → Msg) (L : List (Fin m × Fin m)) :
    receivedScheduleOfInbox (spec := spec) i inbox₁ L =
      receivedScheduleOfInbox (spec := spec) i inbox₂ L ↔
      ∀ p ∈ L, p.2 = i → inbox₁ p.1 = inbox₂ p.1 := by
  induction L with
  | nil => simp only [receivedScheduleOfInbox, List.not_mem_nil, false_implies, implies_true]
  | cons p L ih =>
    rw [receivedScheduleOfInbox, receivedScheduleOfInbox, Prod.mk.injEq, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    refine and_congr ?_ Iff.rfl
    by_cases hi : i = p.2
    · subst hi
      exact ⟨fun h _ => congrFun h rfl, fun h => funext fun _ => h rfl⟩
    · refine ⟨fun _ hp => False.elim (hi hp.symm), fun _ => ?_⟩
      exact Round.received_message_eq_of_ne hi _ _

/-! ### Exact oracle-call and coin-sampling cost budgets -/

/-- Every point-to-point message schedule `msgStepsWith` (and hence `allToAllStepsWith` and
`broadcastSteps` via `Steps.run_mapState`) performs zero external oracle queries and zero private
coin samples under every `cost`. -/
theorem isCostBounded_msgStepsWith_run {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    [AddCommMonoid Msg] {State Out : Fin m → Type}
    (cost : (ℕ ⊕ Σ op : spec.Op, (s : Fin (spec.arity op)) → spec.Query op s) → ℕ)
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (L : List (Fin m × Fin m)) (st : (i : Fin m) → State i × (Fin m → Msg)) :
    OracleComp.IsCostBounded cost ((msgStepsWith (spec := spec) send finish L).run st) 0 := by
  induction L generalizing st with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons _ L ih =>
    dsimp only [msgStepsWith, Steps.run]
    rw [Steps.run_mapState, ← Nat.add_zero 0]
    exact (ih _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Running `oracleBroadcastProtocol op query payload finish` on input `x` uses zero private coin
samples and makes at most one oracle call `(.inr ⟨op, fun i => query i (x i)⟩)`: it satisfies
`OracleComp.IsCostBounded cost _ n` iff `cost (.inr ⟨op, fun i => query i (x i)⟩) ≤ n`. -/
theorem isCostBounded_oracleBroadcastProtocol_run {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg Out : Type} [AddCommMonoid Msg]
    (cost : (ℕ ⊕ Σ op' : spec.Op, (s : Fin (spec.arity op')) → spec.Query op' s) → ℕ)
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out)
    (x : Fin (spec.arity op) → Input) (n : ℕ) :
    OracleComp.IsCostBounded cost
      ((oracleBroadcastProtocol op query payload finish).run x) n ↔
      cost (.inr ⟨op, fun i => query i (x i)⟩) ≤ n := by
  dsimp only [Protocol.run, Protocol.sampleCoins, Protocol.steps, oracleBroadcastProtocol]
  rw [OracleComp.pi_pure, ProbOracleComp.sample_pure, pure_bind]
  dsimp only [Steps.run]
  refine ⟨fun h => (OracleComp.IsCostBounded.liftBind_iff.mp h).1, fun hle => ?_⟩
  refine (((OracleComp.IsCostBounded.query (cost := cost)
    (.inr ⟨op, fun i => query i (x i)⟩)).bind (m := 0) fun _ => ?_).bind (m := 0) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  rw [broadcastSteps, allToAllStepsWith, Steps.run_mapState, ← Nat.add_zero 0]
  exact (isCostBounded_msgStepsWith_run cost _ _ (allPairs (spec.arity op)) _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-! ### Coalition non-interference, broadcast characterization, and `CloseTo` stability -/

/-- **Coalition non-interference for `allToAllStepsWith`:** messages sent to honest parties `r ∉ I`
do not appear in coalition `I`'s received transcript distribution, even across distinct `finish`
maps and distinct oracle worlds `W₁, W₂`. -/
theorem allToAllStepsWith_restrict_evalWith_eq_of_eq_on {m : ℕ} {spec : MultiOracleSpec}
    {Msg : Type} [AddCommMonoid Msg] {State Out₁ Out₂ : Fin m → Type}
    (send₁ send₂ : (i : Fin m) → State i → Fin m → Msg)
    (finish₁ : (i : Fin m) → State i → (Fin m → Msg) → Out₁ i)
    (finish₂ : (i : Fin m) → State i → (Fin m → Msg) → Out₂ i)
    (W₁ W₂ : MultiOracleWorld spec) (st : (i : Fin m) → State i) (I : Finset (Fin m))
    (hI : ∀ s r, r ∈ I → send₁ s (st s) r = send₂ s (st s) r) :
    ((allToAllStepsWith m send₁ finish₁).evalWith W₁ st).map I.restrict =
      ((allToAllStepsWith m send₂ finish₂).evalWith W₂ st).map I.restrict := by
  rw [evalWith_allToAllStepsWith, evalWith_allToAllStepsWith, PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (funext fun r => ?_)
  dsimp only [Finset.restrict_def]
  rw [receivedScheduleOfInbox_eq_iff]
  intro p _ _
  exact hI p.1 r.val r.property

/-- **Receiver-independence characterization of `broadcastSteps`:** `allToAllStepsWith` matches
some `broadcastSteps m payload finish` under `evalWith W st` iff every sender sends the same value
to all receivers at `st`. -/
theorem exists_broadcastSteps_evalWith_eq_iff {m : ℕ} {spec : MultiOracleSpec}
    {Msg : Type} [AddCommMonoid Msg] {State Out : Fin m → Type}
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (∃ payload : (i : Fin m) → State i → Msg,
      (allToAllStepsWith m send finish).evalWith W st =
        (broadcastSteps m payload finish).evalWith W st) ↔
      ∀ s r₁ r₂, send s (st s) r₁ = send s (st s) r₂ := by
  constructor
  · rintro ⟨payload, heq⟩ s r₁ r₂
    rw [evalWith_allToAllStepsWith, evalWith_broadcastSteps] at heq
    have hfun := Set.singleton_eq_singleton_iff.mp
      (by simpa only [PMF.support_pure] using congrArg PMF.support heq)
    have h1 := ((receivedScheduleOfInbox_eq_iff (spec := spec) r₁ _ _ (allPairs m)).mp
      (congrFun hfun r₁)) (s, r₁) (mem_allPairs (s, r₁)) rfl
    have h2 := ((receivedScheduleOfInbox_eq_iff (spec := spec) r₂ _ _ (allPairs m)).mp
      (congrFun hfun r₂)) (s, r₂) (mem_allPairs (s, r₂)) rfl
    exact h1.trans h2.symm
  · intro hconst
    cases m with
    | zero =>
      refine ⟨fun i => i.elim0, ?_⟩
      rw [evalWith_allToAllStepsWith, evalWith_broadcastSteps]
      exact congrArg PMF.pure (funext fun i => i.elim0)
    | succ m =>
      refine ⟨fun s _ => send s (st s) 0, ?_⟩
      rw [evalWith_allToAllStepsWith, evalWith_broadcastSteps]
      refine congrArg PMF.pure (funext fun i => ?_)
      rw [receivedScheduleOfInbox_eq_iff]
      intro p _ hp
      rw [← hp]
      exact hconst p.1 p.2 0

/-- **Statistical world-perturbation bound for `oracleBroadcastProtocol`:** two oracle worlds within
statistical distance `ε` at `(fun i => query i (x i))` induce `(views, outputs)` distributions
within `CloseTo _ _ ε`. -/
theorem oracleBroadcastProtocol_evalWith_closeTo {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg Out : Type} [AddCommMonoid Msg]
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out)
    (W₁ W₂ : MultiOracleWorld spec) (x : Fin (spec.arity op) → Input) {ε : ℝ≥0∞}
    (hclose : CloseTo (ProbComp.eval (W₁ op (fun i => query i (x i))))
      (ProbComp.eval (W₂ op (fun i => query i (x i)))) ε) :
    CloseTo ((oracleBroadcastProtocol op query payload finish).evalWith W₁ x)
      ((oracleBroadcastProtocol op query payload finish).evalWith W₂ x) ε := by
  rw [evalWith_oracleBroadcastProtocol, evalWith_oracleBroadcastProtocol]
  exact hclose.map _

end Cslib.Crypto.Protocols.MPC
