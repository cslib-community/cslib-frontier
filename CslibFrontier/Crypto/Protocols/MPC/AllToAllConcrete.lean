/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
-- `import all` only to unfold unexposed `oracleBroadcastProtocol` and `broadcastSteps`
-- inside cost proofs.
import all CslibFrontier.Crypto.Protocols.MPC.Broadcast

/-!
# Concrete Communication Budgets, Closeness, and Separations for `MPC.AllToAll` and `Broadcast`

Original concrete-security infrastructure for `CslibFrontier/Crypto/Protocols/MPC/AllToAll.lean`
and `CslibFrontier/Crypto/Protocols/MPC/Broadcast.lean` with exact round/communication/oracle
budgets, `Received` non-interference, `CloseTo` world stability, and sharp point-to-point vs
broadcast equivocation and coalition-inbox separations:

1. **Concrete round, communication, and oracle-cost formulas (`allPairs_length`,
   `allToAllSchedule_length`, `mem_allPairs`, `allPairs_receiver_count`,
   `receivedScheduleOfInbox_eq_iff`, `receivedAt`, `receivedAt_receivedScheduleOfInbox`,
   `isCostBounded_msgStepsWith_run`, `isCostBounded_oracleBroadcastProtocol_run`):**
   * `allPairs m` and `allToAllSchedule m Msg` have exact length `m * m`, contain every ordered pair
     `(s, r) : Fin m × Fin m`, and deliver exactly `m` incoming rounds to each receiver `i : Fin m`.
   * Party `i`'s `Received` transcript `receivedScheduleOfInbox i inbox L` ignores messages
     to `r ≠ i` (`receivedScheduleOfInbox_eq_iff`), while `receivedAt` recovers each sender's
     payload along `allPairs m`.
   * Running `msgStepsWith` (and hence `allToAllStepsWith` and `broadcastSteps`) costs `0` queries
     and `0` private samples under arbitrary `OracleComp.IsCostBounded` cost functions, while
     `oracleBroadcastProtocol op query payload finish` costs exact
     `cost (.inr ⟨op, fun i => query i (x i)⟩)`.
2. **Coalition non-interference, broadcast characterization, and `CloseTo` stability
   (`allToAllStepsWith_restrict_evalWith_eq_of_eq_on`,
   `allToAllStepsWith_restrict_indistinguishableWithin`,
   `exists_broadcastSteps_evalWith_eq_iff`, `allToAllStepsWith_indistinguishableWithin_broadcast`,
   `oracleBroadcastProtocol_evalWith_closeTo`,
   `oracleBroadcastProtocol_indistinguishableWithin_of_closeTo`,
   `semiHonestAdvantage_oracleBroadcastProtocol_le_add`):**
   * Messages delivered to honest parties `r ∉ I` do not affect coalition `I`'s views (`0` error
     over `{Resource : Type*}` and arbitrary `Within` across arbitrary worlds `W₁, W₂`).
   * `allToAllStepsWith m send finish` agrees on `evalWith` with some `broadcastSteps` schedule
     if and only if `send s (st s)` is receiver-independent across `r₁, r₂`, yielding `0`-error
     concrete `Game.IndistinguishableWithin` equivalence with `broadcastSteps`.
   * Replacing an `oracleBroadcastProtocol` oracle world within `CloseTo` statistical distance `ε`
     preserves `(evalWith, realJoint)` within `ε`, transfers to `{Resource : Type*}`-polymorphic
     `Game.IndistinguishableWithin`, and adds at most `ε` to `semiHonestAdvantage`.
3. **Sharp equivocation and distinct-inbox separations
   (`equivocateDistinguisher`, `coalitionDiffDistinguisher`,
   `isCostBounded_equivocateDistinguisher`, `isCostBounded_coalitionDiffDistinguisher`,
   `advantage_allToAllStepsWith_equivocate_eq_one`,
   `not_broadcastSteps_indistinguishableWithin_of_equivocate`,
   `advantage_allToAll_coalition_diff_eq_one`,
   `not_allToAll_coalition_indistinguishableWithin_of_diff`,
   `m2_equivocate_not_broadcastSteps`):**
   * Whenever any sender `s` equivocates between `r₁` and `r₂` (`send κ s (st κ s) r₁ ≠
     send κ s (st κ s) r₂`), `equivocateDistinguisher s r₁ r₂` (using `0` private samples under
     any `cost`) achieves exact advantage `1` against **every** `broadcastSteps` schedule and
     payload, refuting any `Game.IndistinguishableWithin` bound `< 1` for `0`-cost distinguishers;
     we also record the minimal `m = 2`, `Msg := ℕ` witness (`m2_equivocate_not_broadcastSteps`)
     and the dual `r ∈ I` distinct-inbox coalition separation (`= 1` advantage once `r ∈ I`).

## Scope and gaps

* Typed `ProbOracleComp` cost bounds (`OracleComp.IsCostBounded`) count oracle queries and private
  samples on the typed `MultiOracleSpec` interface rather than Turing machine tape steps (`#5293`,
  `#11120`); serialized word-length encodings for plain schedules reside in
  `CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding` and
  `CslibFrontier.Crypto.Protocols.MPC.PolyTime`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.receivedAt`: partial inbox-entry projection from a received
  transcript along `msgSchedule Msg L`.
* `Cslib.Crypto.Protocols.MPC.equivocateDistinguisher`: explicit `0`-sample distinguisher comparing
  sender `s`'s delivered message at receivers `r₁` and `r₂`.
* `Cslib.Crypto.Protocols.MPC.coalitionDiffDistinguisher`: explicit `0`-sample coalition
  distinguisher testing whether receiver `r ∈ I` received `expected` from `s`.

## Main results

* `Cslib.Crypto.Protocols.MPC.allPairs_length`,
  `Cslib.Crypto.Protocols.MPC.allToAllSchedule_length`,
  `Cslib.Crypto.Protocols.MPC.mem_allPairs`,
  `Cslib.Crypto.Protocols.MPC.allPairs_receiver_count`
* `Cslib.Crypto.Protocols.MPC.receivedScheduleOfInbox_eq_iff`,
  `Cslib.Crypto.Protocols.MPC.receivedAt_receivedScheduleOfInbox`
* `Cslib.Crypto.Protocols.MPC.isCostBounded_msgStepsWith_run`,
  `Cslib.Crypto.Protocols.MPC.isCostBounded_oracleBroadcastProtocol_run`,
  `Cslib.Crypto.Protocols.MPC.isCostBounded_equivocateDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.isCostBounded_coalitionDiffDistinguisher`
* `Cslib.Crypto.Protocols.MPC.allToAllStepsWith_restrict_evalWith_eq_of_eq_on`,
  `Cslib.Crypto.Protocols.MPC.allToAllStepsWith_restrict_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.exists_broadcastSteps_evalWith_eq_iff`,
  `Cslib.Crypto.Protocols.MPC.allToAllStepsWith_indistinguishableWithin_broadcast`
* `Cslib.Crypto.Protocols.MPC.oracleBroadcastProtocol_evalWith_closeTo`,
  `Cslib.Crypto.Protocols.MPC.oracleBroadcastProtocol_indistinguishableWithin_of_closeTo`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_oracleBroadcastProtocol_le_add`
* `Cslib.Crypto.Protocols.MPC.advantage_allToAllStepsWith_equivocate_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_broadcastSteps_indistinguishableWithin_of_equivocate`,
  `Cslib.Crypto.Protocols.MPC.advantage_allToAll_coalition_diff_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_allToAll_coalition_indistinguishableWithin_of_diff`,
  `Cslib.Crypto.Protocols.MPC.m2_equivocate_not_broadcastSteps`
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Round, communication, and `Received` projection formulas -/

/-- Exact total ordered-pair count `(allPairs m).length = m * m`. -/
theorem allPairs_length (m : ℕ) : (allPairs m).length = m * m := by
  rw [allPairs, List.length_flatMap]
  have hmap :
      (List.finRange m).map (fun s => ((List.finRange m).map fun r => (s, r)).length) =
        List.replicate m m := by
    simp only [List.length_map, List.length_finRange, List.map_const']
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Exact round count `(allToAllSchedule m Msg).length = m * m`. -/
theorem allToAllSchedule_length (m : ℕ) {spec : MultiOracleSpec} (Msg : Type) :
    (allToAllSchedule m (spec := spec) Msg).length = m * m :=
  (List.length_map _).trans (allPairs_length m)

/-- Every ordered sender-receiver pair `p : Fin m × Fin m` appears in `allPairs m`. -/
theorem mem_allPairs {m : ℕ} (p : Fin m × Fin m) : p ∈ allPairs m := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨p.1, p.2, rfl⟩

private theorem countP_flatMap {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun x => (f x).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.countP_append, List.map_cons,
      List.sum_cons, ih]

/-- Along `allPairs m`, every receiver `i : Fin m` receives exactly `m` messages. -/
theorem allPairs_receiver_count (m : ℕ) (i : Fin m) :
    (allPairs m).countP (fun p => decide (p.2 = i)) = m := by
  rw [allPairs, countP_flatMap]
  have hrow (s : Fin m) :
      ((List.finRange m).map fun r => (s, r)).countP (fun p => decide (p.2 = i)) = 1 := by
    rw [List.countP_map]
    change (List.finRange m).countP (· == i) = 1
    have hnd : ((List.finRange m).filter (· == i)).Nodup := (List.nodup_finRange m).filter _
    have hset : ((List.finRange m).filter (· == i)).toFinset = {i} := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq, Finset.mem_singleton]
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd, hset,
      Finset.card_singleton]
  have hmap :
      (List.finRange m).map
          (fun s => ((List.finRange m).map fun r => (s, r)).countP (fun p => decide (p.2 = i))) =
        List.replicate m 1 := by
    simp only [hrow, List.map_const', List.length_finRange]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]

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

/-- Project the message delivered from sender `s` to receiver `i` out of party `i`'s received
transcript along `msgSchedule Msg L` (returning `none` when `(s, i) ∉ L`). -/
@[expose] def receivedAt {m : ℕ} {spec : MultiOracleSpec} {Msg : Type} (s i : Fin m) :
    (L : List (Fin m × Fin m)) → (msgSchedule (spec := spec) Msg L).Received i → Option Msg
  | [], _ => none
  | p :: L, r =>
    if h : p = (s, i) then some (r.1 (congrArg Prod.snd h).symm)
    else receivedAt s i L r.2

private theorem receivedAt_receivedScheduleOfInbox_of_mem {m : ℕ} {spec : MultiOracleSpec}
    {Msg : Type} (s i : Fin m) (inbox : Fin m → Msg) :
    ∀ L : List (Fin m × Fin m), (s, i) ∈ L →
      receivedAt (spec := spec) s i L (receivedScheduleOfInbox (spec := spec) i inbox L) =
        some (inbox s)
  | [], h => False.elim (List.not_mem_nil h)
  | p :: L, h => by
    by_cases hp : p = (s, i)
    · subst hp
      simp only [receivedAt, ↓reduceDIte, receivedScheduleOfInbox, receivedMsgOfInbox]
    · simp only [receivedAt, dite_eq_right hp, receivedScheduleOfInbox]
      exact receivedAt_receivedScheduleOfInbox_of_mem s i inbox L
        (Or.resolve_left (List.mem_cons.mp h) (fun heq => hp heq.symm))

/-- Along `allPairs m`, `receivedAt s i (allPairs m)` recovers `some (inbox s)` for every
`s i : Fin m`. -/
theorem receivedAt_receivedScheduleOfInbox {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    (s i : Fin m) (inbox : Fin m → Msg) :
    receivedAt (spec := spec) s i (allPairs m)
        (receivedScheduleOfInbox (spec := spec) i inbox (allPairs m)) =
      some (inbox s) :=
  receivedAt_receivedScheduleOfInbox_of_mem s i inbox (allPairs m) (mem_allPairs (s, i))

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

private theorem pi_pure_eq {m : ℕ} {ι : Type*} {spec : OracleSpec ι} {α : Fin m → Type*}
    (a : (i : Fin m) → α i) :
    OracleComp.pi (spec := spec) (fun i => pure (a i)) = pure a := by
  induction m with
  | zero => exact congrArg pure (funext fun i => i.elim0)
  | succ m ih =>
    rw [OracleComp.pi_succ, pure_bind, ih (fun i => a i.succ), map_pure]
    exact congrArg pure (funext fun i => by cases i using Fin.cases <;> rfl)

/-- Running `oracleBroadcastProtocol op query payload finish` on input `x` uses zero private coin
samples and makes exactly one oracle call `(.inr ⟨op, fun i => query i (x i)⟩)`, yielding exact
`OracleComp.IsCostBounded` budget `cost (.inr ⟨op, fun i => query i (x i)⟩)`. -/
theorem isCostBounded_oracleBroadcastProtocol_run {spec : MultiOracleSpec} (op : spec.Op)
    {Input Msg Out : Type} [AddCommMonoid Msg]
    (cost : (ℕ ⊕ Σ op' : spec.Op, (s : Fin (spec.arity op')) → spec.Query op' s) → ℕ)
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out)
    (x : Fin (spec.arity op) → Input) :
    OracleComp.IsCostBounded cost
      ((oracleBroadcastProtocol op query payload finish).run x)
      (cost (.inr ⟨op, fun i => query i (x i)⟩)) := by
  dsimp only [Protocol.run, Protocol.sampleCoins, Protocol.steps, oracleBroadcastProtocol]
  rw [pi_pure_eq (fun _ => ()), ProbOracleComp.sample_pure, pure_bind]
  dsimp only [Steps.run]
  have hq :
      OracleComp.IsCostBounded cost
        (ProbOracleComp.query (spec := spec.toOracleSpec) ⟨op, fun i => query i (x i)⟩)
        (cost (.inr ⟨op, fun i => query i (x i)⟩)) :=
    OracleComp.IsCostBounded.query (cost := cost) (.inr ⟨op, fun i => query i (x i)⟩)
  rw [← Nat.add_zero (cost (.inr ⟨op, fun i => query i (x i)⟩)),
    ← Nat.add_zero (cost (.inr ⟨op, fun i => query i (x i)⟩))]
  refine (hq.bind fun _ => ?_).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  rw [← Nat.add_zero 0, broadcastSteps, allToAllStepsWith, Steps.run_mapState]
  exact (isCostBounded_msgStepsWith_run cost _ _ (allPairs (spec.arity op)) _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-! ### Coalition non-interference, broadcast characterization, and `CloseTo` stability -/

private theorem eq_advantage_le_zero_of_pmf_eq {α : Type} (p q : PMF α) (hpq : p = q)
    (D : α → ProbComp Bool) :
    Game.advantage (p.bind fun r => ProbComp.eval (D r))
      (q.bind fun r => ProbComp.eval (D r)) ≤ 0 := by
  rw [hpq, Game.advantage_self]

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

/-- **Concrete `0`-error coalition non-interference (`Game.IndistinguishableWithin`):**
over arbitrary `{Resource : Type*}` and arbitrary `Within`, no distinguisher observing only
coalition `I`'s views can distinguish two `allToAllStepsWith` runs whose messages to `r ∈ I`
coincide, regardless of differences on honest receivers `r ∉ I` or oracle worlds `W₁, W₂`. -/
theorem allToAllStepsWith_restrict_indistinguishableWithin {Resource : Type*} {m : ℕ}
    {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
    {State : ℕ → Fin m → Type} {Out₁ Out₂ : ℕ → Fin m → Type}
    (send₁ send₂ : ∀ κ (i : Fin m), State κ i → Fin m → Msg)
    (finish₁ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₁ κ i)
    (finish₂ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₂ κ i)
    (W₁ W₂ : ℕ → MultiOracleWorld spec) (st : ∀ κ (i : Fin m), State κ i)
    (I : Finset (Fin m))
    (hI : ∀ κ s r, r ∈ I → send₁ κ s (st κ s) r = send₂ κ s (st κ s) r)
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ((i : I) → (allToAllSchedule m (spec := spec) Msg).Received i) → ProbComp Bool) →
        Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        (((allToAllStepsWith m (send₁ κ) (finish₁ κ)).evalWith (W₁ κ) (st κ)).map
          I.restrict).bind (fun r => ProbComp.eval (D κ r)))
      (fun D κ =>
        (((allToAllStepsWith m (send₂ κ) (finish₂ κ)).evalWith (W₂ κ) (st κ)).map
          I.restrict).bind (fun r => ProbComp.eval (D κ r)))
      Within (fun _ _ => 0) := fun κ _ D _ =>
  eq_advantage_le_zero_of_pmf_eq _ _
    (allToAllStepsWith_restrict_evalWith_eq_of_eq_on (send₁ κ) (send₂ κ) (finish₁ κ) (finish₂ κ)
      (W₁ κ) (W₂ κ) (st κ) I (hI κ))
    (D κ)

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
    have hfun : (fun i => receivedScheduleOfInbox (spec := spec) i
        (fun s => send s (st s) i) (allPairs m)) =
        (fun i => receivedScheduleOfInbox (spec := spec) i
          (fun s => payload s (st s)) (allPairs m)) := by
      by_contra hne
      have hpt := congrArg (fun μ => μ (fun i => receivedScheduleOfInbox (spec := spec) i
        (fun s => send s (st s) i) (allPairs m))) heq
      simp only [PMF.pure_apply, ↓reduceIte] at hpt
      split_ifs at hpt with h2
      · exact hne h2
      · exact one_ne_zero hpt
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

/-- **Concrete `0`-error equivalence of receiver-independent `allToAllStepsWith` and
`broadcastSteps`:** when `send κ s (st κ s) r = payload κ s (st κ s)` everywhere, arbitrary
`Within`-admissible distinguishers have `0` advantage even across distinct `W₁, W₂` and
`finish₁, finish₂`. -/
theorem allToAllStepsWith_indistinguishableWithin_broadcast {Resource : Type*} {m : ℕ}
    {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
    {State : ℕ → Fin m → Type} {Out₁ Out₂ : ℕ → Fin m → Type}
    (send : ∀ κ (i : Fin m), State κ i → Fin m → Msg)
    (payload : ∀ κ (i : Fin m), State κ i → Msg)
    (finish₁ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₁ κ i)
    (finish₂ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₂ κ i)
    (W₁ W₂ : ℕ → MultiOracleWorld spec) (st : ∀ κ (i : Fin m), State κ i)
    (hEq : ∀ κ s r, send κ s (st κ s) r = payload κ s (st κ s))
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ((i : Fin m) → (allToAllSchedule m (spec := spec) Msg).Received i) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((allToAllStepsWith m (send κ) (finish₁ κ)).evalWith (W₁ κ) (st κ)).bind
          (fun r => ProbComp.eval (D κ r)))
      (fun D κ =>
        ((broadcastSteps m (payload κ) (finish₂ κ)).evalWith (W₂ κ) (st κ)).bind
          (fun r => ProbComp.eval (D κ r)))
      Within (fun _ _ => 0) := fun κ _ D _ => by
  refine eq_advantage_le_zero_of_pmf_eq _ _ ?_ (D κ)
  rw [evalWith_allToAllStepsWith, evalWith_broadcastSteps]
  refine congrArg PMF.pure (funext fun i => ?_)
  rw [receivedScheduleOfInbox_eq_iff]
  intro p _ hp
  rw [← hp]
  exact hEq κ p.1 p.2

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

/-- **Concrete `Game.IndistinguishableWithin` perturbation transfer for `oracleBroadcastProtocol`:**
across arbitrary `{Resource : Type*}`, `Within`, coalition `I`, and inputs `x`, `ε`-`CloseTo` worlds
keep `realJoint` indistinguishable within `ε`. -/
theorem oracleBroadcastProtocol_indistinguishableWithin_of_closeTo {Resource : Type*}
    {spec : MultiOracleSpec} (op : spec.Op) {Input Msg Out : Type} [AddCommMonoid Msg]
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out)
    (W₁ W₂ : ℕ → MultiOracleWorld spec) (I : Finset (Fin (spec.arity op)))
    (x : ∀ _ : ℕ, Fin (spec.arity op) → Input) {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (ProbComp.eval (W₁ κ op (fun i => query i (x κ i))))
      (ProbComp.eval (W₂ κ op (fun i => query i (x κ i)))) (ε κ))
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ((i : I) → PartyView (fun _ => Input) (fun _ => Unit)
        (.oracle op (Function.Embedding.refl (Fin (spec.arity op))) ::
          allToAllSchedule (spec.arity op) (spec := spec) Msg) i) ×
        (Fin (spec.arity op) → Out) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ((oracleBroadcastProtocol op query payload finish).realJoint (W₁ κ) I (x κ)).bind
          fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((oracleBroadcastProtocol op query payload finish).realJoint (W₂ κ) I (x κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun κ _ => ε κ) := fun κ _ D _ => by
  have hev := oracleBroadcastProtocol_evalWith_closeTo op query payload finish (W₁ κ) (W₂ κ) (x κ)
    (hclose κ)
  have hreal : CloseTo
      ((oracleBroadcastProtocol op query payload finish).realJoint (W₁ κ) I (x κ))
      ((oracleBroadcastProtocol op query payload finish).realJoint (W₂ κ) I (x κ)) (ε κ) := by
    dsimp only [Protocol.realJoint]
    exact hev.map _
  exact Game.closeTo_iff_advantage_le.mp (hreal.bind_left fun r => ProbComp.eval (D κ r))

/-- **`semiHonestAdvantage` world-perturbation bound for `oracleBroadcastProtocol`:** shifting the
world `W₁ ↦ W₂` by statistical distance `ε` at `op` adds at most `ε` to `semiHonestAdvantage`. -/
theorem semiHonestAdvantage_oracleBroadcastProtocol_le_add {spec : MultiOracleSpec}
    (op : spec.Op) {Input Msg Out : Type} [AddCommMonoid Msg]
    (query : (i : Fin (spec.arity op)) → Input → spec.Query op i)
    (payload : (i : Fin (spec.arity op)) → Input → spec.Answer op i → Msg)
    (finish : (i : Fin (spec.arity op)) → (Fin (spec.arity op) → Msg) → spec.Answer op i → Out)
    (W₁ W₂ : MultiOracleWorld spec)
    (f : Functionality (spec.arity op) (fun _ => Input) (fun _ => Out))
    (I : Finset (Fin (spec.arity op)))
    (S : CoalitionSimulator (.oracle op (Function.Embedding.refl (Fin (spec.arity op))) ::
      allToAllSchedule (spec.arity op) (spec := spec) Msg)
      (fun _ => Input) (fun _ => Unit) (fun _ => Out) I)
    (x : Fin (spec.arity op) → Input)
    (D : ((i : I) → PartyView (fun _ => Input) (fun _ => Unit)
        (.oracle op (Function.Embedding.refl (Fin (spec.arity op))) ::
          allToAllSchedule (spec.arity op) (spec := spec) Msg) i) ×
      (Fin (spec.arity op) → Out) → ProbComp Bool)
    {ε : ℝ≥0}
    (hclose : CloseTo (ProbComp.eval (W₁ op (fun i => query i (x i))))
      (ProbComp.eval (W₂ op (fun i => query i (x i)))) ε) :
    semiHonestAdvantage (oracleBroadcastProtocol op query payload finish) W₂ f I S x D ≤
      semiHonestAdvantage (oracleBroadcastProtocol op query payload finish) W₁ f I S x D + ε := by
  have hreal : CloseTo
      ((oracleBroadcastProtocol op query payload finish).realJoint W₁ I x)
      ((oracleBroadcastProtocol op query payload finish).realJoint W₂ I x) ε :=
    (oracleBroadcastProtocol_evalWith_closeTo op query payload finish W₁ W₂ x hclose).map _
  have hle :
      Game.advantage
        (((oracleBroadcastProtocol op query payload finish).realJoint W₁ I x).bind
          fun r => ProbComp.eval (D r))
        (((oracleBroadcastProtocol op query payload finish).realJoint W₂ I x).bind
          fun r => ProbComp.eval (D r)) ≤ ε :=
    Game.closeTo_iff_advantage_le.mp (hreal.bind_left fun r => ProbComp.eval (D r))
  dsimp only [semiHonestAdvantage]
  exact (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl hle)

/-! ### Sharp equivocation and distinct-inbox separations -/

/-- Explicit `0`-sample distinguisher comparing sender `s`'s delivered message at receivers `r₁` and
`r₂` along `allPairs m`. -/
@[expose] def equivocateDistinguisher {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    [DecidableEq Msg] (s r₁ r₂ : Fin m) (_ : ℕ)
    (v : (i : Fin m) → (allToAllSchedule m (spec := spec) Msg).Received i) : ProbComp Bool :=
  pure (decide (receivedAt (spec := spec) s r₁ (allPairs m) (v r₁) =
    receivedAt (spec := spec) s r₂ (allPairs m) (v r₂)))

/-- `equivocateDistinguisher` uses zero sampling calls under every `cost`. -/
theorem isCostBounded_equivocateDistinguisher {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    [DecidableEq Msg] (cost : ℕ → ℕ) (s r₁ r₂ : Fin m) (κ : ℕ)
    (v : (i : Fin m) → (allToAllSchedule m (spec := spec) Msg).Received i) :
    OracleComp.IsCostBounded cost (equivocateDistinguisher (spec := spec) s r₁ r₂ κ v) 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- Explicit `0`-sample coalition distinguisher checking whether receiver `r ∈ I` received
`expected` from sender `s` along `allPairs m`. -/
@[expose] def coalitionDiffDistinguisher {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    [DecidableEq Msg] (I : Finset (Fin m)) (s r : Fin m) (hr : r ∈ I) (expected : Msg)
    (_ : ℕ) (v : (i : I) → (allToAllSchedule m (spec := spec) Msg).Received i) : ProbComp Bool :=
  pure (decide (receivedAt (spec := spec) s r (allPairs m) (v ⟨r, hr⟩) = some expected))

/-- `coalitionDiffDistinguisher` uses zero sampling calls under every `cost`. -/
theorem isCostBounded_coalitionDiffDistinguisher {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    [DecidableEq Msg] (cost : ℕ → ℕ) (I : Finset (Fin m)) (s r : Fin m) (hr : r ∈ I)
    (expected : Msg) (κ : ℕ)
    (v : (i : I) → (allToAllSchedule m (spec := spec) Msg).Received i) :
    OracleComp.IsCostBounded cost
      (coalitionDiffDistinguisher (spec := spec) I s r hr expected κ v) 0 :=
  OracleComp.IsCostBounded.pure _ 0

private theorem advantage_of_pure_bool {p₁ p₂ : PMF Bool} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂)
    (h1 : p₁ = PMF.pure b₁) (h2 : p₂ = PMF.pure b₂) :
    Game.advantage p₁ p₂ = 1 := by
  rw [h1, h2, Game.advantage, Game.succProbability, Game.succProbability, PMF.pure_apply,
    PMF.pure_apply]
  cases b₁ <;> cases b₂
  · exact False.elim (hb rfl)
  · simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_zero, ENNReal.toNNReal_one,
      NNReal.nnDist_eq, zero_tsub, tsub_zero, zero_le_one, max_eq_right]
  · simp only [Bool.true_eq_false, ↓reduceIte, ENNReal.toNNReal_one, ENNReal.toNNReal_zero,
      NNReal.nnDist_eq, tsub_zero, zero_tsub, zero_le_one, max_eq_left]
  · exact False.elim (hb rfl)

/-- **Exact `= 1` advantage witness for equivocation (`allToAllStepsWith` vs `broadcastSteps`):**
whenever sender `s` delivers distinct values to `r₁` and `r₂`, `equivocateDistinguisher s r₁ r₂`
distinguishes `allToAllStepsWith` from **every** `broadcastSteps` schedule with advantage `1`. -/
theorem advantage_allToAllStepsWith_equivocate_eq_one {m : ℕ} {spec : MultiOracleSpec}
    {Msg : Type} [AddCommMonoid Msg] [DecidableEq Msg] {State : Fin m → Type}
    {Out₁ Out₂ : Fin m → Type} (send : (i : Fin m) → State i → Fin m → Msg)
    (payload : (i : Fin m) → State i → Msg)
    (finish₁ : (i : Fin m) → State i → (Fin m → Msg) → Out₁ i)
    (finish₂ : (i : Fin m) → State i → (Fin m → Msg) → Out₂ i)
    (W₁ W₂ : MultiOracleWorld spec) (st : (i : Fin m) → State i) (s r₁ r₂ : Fin m) (κ : ℕ)
    (hne : send s (st s) r₁ ≠ send s (st s) r₂) :
    Game.advantage
      (((allToAllStepsWith m send finish₁).evalWith W₁ st).bind
        (fun r => ProbComp.eval (equivocateDistinguisher (spec := spec) s r₁ r₂ κ r)))
      (((broadcastSteps m payload finish₂).evalWith W₂ st).bind
        (fun r => ProbComp.eval (equivocateDistinguisher (spec := spec) s r₁ r₂ κ r))) = 1 := by
  have h1 :
      (((allToAllStepsWith m send finish₁).evalWith W₁ st).bind
        (fun r => ProbComp.eval (equivocateDistinguisher (spec := spec) s r₁ r₂ κ r))) =
        PMF.pure false := by
    rw [evalWith_allToAllStepsWith, PMF.pure_bind]
    dsimp only [equivocateDistinguisher]
    rw [ProbComp.eval_pure, receivedAt_receivedScheduleOfInbox,
      receivedAt_receivedScheduleOfInbox]
    simp only [Option.some.injEq, decide_eq_false hne]
  have h2 :
      (((broadcastSteps m payload finish₂).evalWith W₂ st).bind
        (fun r => ProbComp.eval (equivocateDistinguisher (spec := spec) s r₁ r₂ κ r))) =
        PMF.pure true := by
    rw [evalWith_broadcastSteps, PMF.pure_bind]
    dsimp only [equivocateDistinguisher]
    rw [ProbComp.eval_pure, receivedAt_receivedScheduleOfInbox,
      receivedAt_receivedScheduleOfInbox]
    simp only [decide_true]
  exact advantage_of_pure_bool Bool.false_ne_true h1 h2

/-- **Sharp arbitrary-`m` equivocation separation (`allToAllStepsWith` vs every `broadcastSteps`):**
whenever sender `s` equivocates (`send κ s (st κ s) r₁ ≠ send κ s (st κ s) r₂`), `0`-sample
`equivocateDistinguisher s r₁ r₂` refutes `Game.IndistinguishableWithin` at any `ε κ res < 1`
against every `broadcastSteps` schedule and payload. -/
theorem not_broadcastSteps_indistinguishableWithin_of_equivocate {Resource : Type*} {m : ℕ}
    {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
    {State : ℕ → Fin m → Type} {Out₁ Out₂ : ℕ → Fin m → Type}
    (cost : ℕ → ℕ) (send : ∀ κ (i : Fin m), State κ i → Fin m → Msg)
    (payload : ∀ κ (i : Fin m), State κ i → Msg)
    (finish₁ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₁ κ i)
    (finish₂ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₂ κ i)
    (W₁ W₂ : ℕ → MultiOracleWorld spec) (st : ∀ κ (i : Fin m), State κ i)
    (κ : ℕ) (res : Resource) (s r₁ r₂ : Fin m)
    (hne : send κ s (st κ s) r₁ ≠ send κ s (st κ s) r₂)
    (ε : ℕ → Resource → ℝ≥0) (hε : ε κ res < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, ((i : Fin m) → (allToAllSchedule m (spec := spec) Msg).Received i) →
          ProbComp Bool) κ' =>
        ((allToAllStepsWith m (send κ') (finish₁ κ')).evalWith (W₁ κ') (st κ')).bind
          (fun r => ProbComp.eval (D κ' r)))
      (fun D κ' =>
        ((broadcastSteps m (payload κ') (finish₂ κ')).evalWith (W₂ κ') (st κ')).bind
          (fun r => ProbComp.eval (D κ' r)))
      (fun _ _ D => ∀ κ' v, OracleComp.IsCostBounded cost (D κ' v) 0) ε := by
  classical
  exact Game.IndistinguishableWithin.not_of_lt κ res
    (equivocateDistinguisher (spec := spec) s r₁ r₂)
    (fun κ' v => isCostBounded_equivocateDistinguisher cost s r₁ r₂ κ' v)
    (by
      rw [advantage_allToAllStepsWith_equivocate_eq_one (send κ) (payload κ) (finish₁ κ)
        (finish₂ κ) (W₁ κ) (W₂ κ) (st κ) s r₁ r₂ κ hne]
      exact hε)

private theorem eval_coalitionDiffDistinguisher {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    [AddCommMonoid Msg] [DecidableEq Msg] {State Out : Fin m → Type}
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (I : Finset (Fin m)) (s r : Fin m) (hr : r ∈ I) (expected : Msg) (κ : ℕ) :
    (((allToAllStepsWith m send finish).evalWith W st).map I.restrict).bind
        (fun r' =>
          ProbComp.eval (coalitionDiffDistinguisher (spec := spec) I s r hr expected κ r')) =
      PMF.pure (decide (send s (st s) r = expected)) := by
  rw [evalWith_allToAllStepsWith, PMF.pure_map, PMF.pure_bind]
  dsimp only [coalitionDiffDistinguisher, Finset.restrict_def]
  rw [ProbComp.eval_pure, receivedAt_receivedScheduleOfInbox]
  simp only [Option.some.injEq]

/-- **Exact `= 1` advantage witness for coalition inbox separation (`r ∈ I`):** matching
`allToAllStepsWith_restrict_evalWith_eq_of_eq_on` on the complement, distinct messages at `r ∈ I`
give `coalitionDiffDistinguisher` exact advantage `1`. -/
theorem advantage_allToAll_coalition_diff_eq_one {m : ℕ} {spec : MultiOracleSpec}
    {Msg : Type} [AddCommMonoid Msg] [DecidableEq Msg] {State : Fin m → Type}
    {Out₁ Out₂ : Fin m → Type} (send₁ send₂ : (i : Fin m) → State i → Fin m → Msg)
    (finish₁ : (i : Fin m) → State i → (Fin m → Msg) → Out₁ i)
    (finish₂ : (i : Fin m) → State i → (Fin m → Msg) → Out₂ i)
    (W₁ W₂ : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (I : Finset (Fin m)) (s r : Fin m) (hr : r ∈ I) (κ : ℕ)
    (hne : send₁ s (st s) r ≠ send₂ s (st s) r) :
    Game.advantage
      ((((allToAllStepsWith m send₁ finish₁).evalWith W₁ st).map I.restrict).bind
        (fun r' => ProbComp.eval
          (coalitionDiffDistinguisher (spec := spec) I s r hr (send₁ s (st s) r) κ r')))
      ((((allToAllStepsWith m send₂ finish₂).evalWith W₂ st).map I.restrict).bind
        (fun r' => ProbComp.eval
          (coalitionDiffDistinguisher (spec := spec) I s r hr (send₁ s (st s) r) κ r'))) = 1 :=
  advantage_of_pure_bool Bool.false_ne_true.symm
    (by
      rw [eval_coalitionDiffDistinguisher]
      simp only [decide_true])
    (by
      rw [eval_coalitionDiffDistinguisher]
      simp only [decide_eq_false hne.symm])

/-- **Sharp coalition distinct-inbox separation (`r ∈ I`):** matching
`allToAllStepsWith_restrict_indistinguishableWithin` on the complement, whenever any `r ∈ I`
receives distinct messages (`send₁ κ s (st κ s) r ≠ send₂ κ s (st κ s) r`), `0`-sample
`coalitionDiffDistinguisher` refutes any bound `ε κ res < 1` for `0`-cost distinguishers. -/
theorem not_allToAll_coalition_indistinguishableWithin_of_diff {Resource : Type*} {m : ℕ}
    {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
    {State : ℕ → Fin m → Type} {Out₁ Out₂ : ℕ → Fin m → Type}
    (cost : ℕ → ℕ) (send₁ send₂ : ∀ κ (i : Fin m), State κ i → Fin m → Msg)
    (finish₁ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₁ κ i)
    (finish₂ : ∀ κ (i : Fin m), State κ i → (Fin m → Msg) → Out₂ κ i)
    (W₁ W₂ : ℕ → MultiOracleWorld spec) (st : ∀ κ (i : Fin m), State κ i)
    (I : Finset (Fin m)) (κ : ℕ) (res : Resource) (s r : Fin m) (hr : r ∈ I)
    (hne : send₁ κ s (st κ s) r ≠ send₂ κ s (st κ s) r)
    (ε : ℕ → Resource → ℝ≥0) (hε : ε κ res < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, ((i : I) → (allToAllSchedule m (spec := spec) Msg).Received i) →
          ProbComp Bool) κ' =>
        (((allToAllStepsWith m (send₁ κ') (finish₁ κ')).evalWith (W₁ κ') (st κ')).map
          I.restrict).bind (fun r' => ProbComp.eval (D κ' r')))
      (fun D κ' =>
        (((allToAllStepsWith m (send₂ κ') (finish₂ κ')).evalWith (W₂ κ') (st κ')).map
          I.restrict).bind (fun r' => ProbComp.eval (D κ' r')))
      (fun _ _ D => ∀ κ' v, OracleComp.IsCostBounded cost (D κ' v) 0) ε := by
  classical
  exact Game.IndistinguishableWithin.not_of_lt κ res
    (coalitionDiffDistinguisher (spec := spec) I s r hr (send₁ κ s (st κ s) r))
    (fun κ' v => isCostBounded_coalitionDiffDistinguisher cost I s r hr _ κ' v)
    (by
      rw [advantage_allToAll_coalition_diff_eq_one (send₁ κ) (send₂ κ) (finish₁ κ) (finish₂ κ)
        (W₁ κ) (W₂ κ) (st κ) I s r hr κ hne]
      exact hε)

/-- **Minimal `m = 2` concrete separation witness (`Msg := ℕ`):** `send s _ r := r.val`
separates `allToAllStepsWith 2` from **every** `broadcastSteps 2 payload finish` at every `ε < 1`
under unrestricted distinguishers. -/
theorem m2_equivocate_not_broadcastSteps (payload : ∀ _ (_ : Fin 2), Unit → ℕ)
    (finish : ∀ _ (_ : Fin 2), Unit → (Fin 2 → ℕ) → Unit)
    (κ : ℕ) (ε : ℕ → Unit → ℝ≥0) (hε : ε κ () < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ∀ _ : ℕ, ((i : Fin 2) → (allToAllSchedule 2 (spec := noOracleSpec) ℕ).Received i) →
          ProbComp Bool) κ' =>
        ((allToAllStepsWith 2 (spec := noOracleSpec) (fun _ _ r => r.val)
          (fun _ _ _ => ())).evalWith noOracleWorld (fun _ => ())).bind
          (fun r => ProbComp.eval (D κ' r)))
      (fun D κ' =>
        ((broadcastSteps 2 (spec := noOracleSpec) (payload κ') (finish κ')).evalWith noOracleWorld
          (fun _ => ())).bind
          (fun r => ProbComp.eval (D κ' r)))
      (fun _ (_ : Unit) _ => True) ε :=
  Game.IndistinguishableWithin.not_of_lt κ () (equivocateDistinguisher 0 0 1) trivial
    (by
      rw [advantage_allToAllStepsWith_equivocate_eq_one
        (send := fun _ _ r => r.val) (payload := payload κ)
        (finish₁ := fun _ _ _ => ()) (finish₂ := finish κ)
        noOracleWorld noOracleWorld (fun _ => ()) 0 0 1 κ (by decide)]
      exact hε)

end Cslib.Crypto.Protocols.MPC
