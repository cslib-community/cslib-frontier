/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Hybrid
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Exact Simulation and UC Execution Equivalence for `authGMWWordProtocol`

Proves that the association-list word-state definitions in `AuthGMWWordState.Hybrid`
(`authGMWSubFamilyWord`, `authGMWHybridWord`, `authGMWWordProtocol`) are unconditionally
execution-equivalent to `authGMWSubFamily`, `authGMWHybrid`, and `authGMWProtocol` for every party
count `n : ℕ` (including `n = 0` and `n = 1`), adversary, static corruption set, environment,
security parameter, and auxiliary word (#1212).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.map_netHandleWord`: exact monadic simulation of
  `authGMWNetHandle` by `netHandleWord` along `HybridState.toHybridState c` on every state
  (including off-image decoded states).
* `Cslib.Crypto.Protocols.UC.eval_exec_composeHetFamily_authGMWHybridWord_eq`: exact UC execution
  equivalence replacing `authGMWHybrid n cap` by `authGMWHybridWord n cap` over any subroutine
  family `σ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWSubFamilyWord_eq`: exact UC execution equivalence for
  every subroutine session `j : Fin (pairCount n + 1)`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWWordProtocol_eq`: exact UC execution equivalence
  between `authGMWWordProtocol n cap` and `authGMWProtocol n cap` for every `n : ℕ`.

## Scope and guarantees

All equivalences hold in this library's fixed-`n`, static-corruption, pull-based UC model
(`Execution.lean`, `HetMultiSession.lean`). No UC realization of `fAuthGMW n cap` and no
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

namespace AuthGMWWordState

/-! ### Association-list update and predicate simulation lemmas -/

private theorem lookup_cons_upd {α β : Type} [DecidableEq α] (k : α) (v : β) (l : List (α × β)) :
    (fun x => ((k, v) :: l).lookup x) = Function.update (fun x => l.lookup x) k (some v) := by
  funext x
  simp [List.lookup_cons_eq_ite, Function.update_apply]

private theorem lookup_isSome_cons_upd {α β : Type} [DecidableEq α] (k : α) (v : β)
    (l : List (α × β)) :
    (fun x => (((k, v) :: l).lookup x).isSome) =
      Function.update (fun x => (l.lookup x).isSome) k true := by
  funext x
  by_cases hx : x = k <;> simp [List.lookup_cons_eq_ite, hx]

private theorem lookup_getD_cons_upd {α : Type} [DecidableEq α] (k : α) (v : Bool)
    (l : List (α × Bool)) :
    (fun x => (((k, v) :: l).lookup x).getD false) =
      Function.update (fun x => (l.lookup x).getD false) k v := by
  funext x
  by_cases hx : x = k <;> simp [List.lookup_cons_eq_ite, hx]

private theorem contains_cons_upd {α : Type} [DecidableEq α] (k : α) (l : List α) :
    (fun x => (k :: l).contains x) = Function.update (fun x => l.contains x) k true := by
  funext x
  by_cases hx : x = k <;> simp [hx]

private theorem wireCmdAt_cons_upd {n c w : ℕ} {op : AuthGMWWireOp n} (hop : op.inBounds c = true)
    (p : PartyState n) (iv : List (ℕ × Bool)) :
    PartyState.wireCmdAt c
      { p with wire := { p.wire with wireCmd := (w, op) :: p.wire.wireCmd, inputVal := iv } } =
      Function.update (p.wireCmdAt c) w (some op) := by
  funext w'
  dsimp only [PartyState.wireCmdAt]
  by_cases hw : w' = w
  · subst hw; simp [List.lookup_cons_self, hop]
  · simp only [List.lookup_cons_eq_ite, hw, ↓reduceIte, Function.update_of_ne hw]
    rfl

private theorem toHybridState_updParty {n c : ℕ} (st : HybridState n) (i : Fin n)
    (p : PartyState n) :
    (st.updParty i p).toHybridState c = (st.toHybridState c).updParty i (p.toPartyState c) := by
  refine AuthGMWHybridState.ext (funext fun j => ?_) rfl
  by_cases hj : j = i <;>
    simp [HybridState.toHybridState, HybridState.updParty, AuthGMWHybridState.updParty, hj]

private theorem toHybridState_updShare {n c : ℕ} (st : HybridState n) (i : Fin n) (w : ℕ)
    (sh : Bool) :
    (st.updShare i w sh).toHybridState c = authGMWUpdShare (st.toHybridState c) i w sh := by
  dsimp only [HybridState.updShare, HybridState.updWire, authGMWUpdShare]
  rw [toHybridState_updParty]
  congr 1
  apply AuthGMWPartyState.ext <;>
    first | rfl | exact lookup_isSome_cons_upd _ _ _ | exact lookup_getD_cons_upd _ _ _

private theorem toHybridState_updSyncCh {n c : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) :
    (st.updSyncCh sk b).toHybridState c = authGMWUpdSyncCh (st.toHybridState c) sk b :=
  AuthGMWHybridState.ext rfl (AuthGMWPubState.ext (lookup_cons_upd sk b _) rfl)

private theorem toHybridState_updSyncResp {n c : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) :
    (st.updSyncResp sk b).toHybridState c = authGMWUpdSyncResp (st.toHybridState c) sk b :=
  AuthGMWHybridState.ext rfl (AuthGMWPubState.ext rfl (lookup_cons_upd sk b _))

private theorem toHybridState_setReadyAll {n c : ℕ} (C : Finset (Fin n)) (w : ℕ)
    (st : HybridState n) :
    (st.setReadyAll C w).toHybridState c =
      { st.toHybridState c with party := fun i =>
          if i ∈ C then (st.toHybridState c).party i
          else { (st.toHybridState c).party i with
            ready := Function.update ((st.toHybridState c).party i).ready w true } } := by
  refine AuthGMWHybridState.ext (funext fun i => ?_) rfl
  dsimp only [HybridState.toHybridState, HybridState.setReadyAll]
  split_ifs
  · rfl
  · apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _

private theorem toHybridState_setAbortAll {n c : ℕ} (C : Finset (Fin n)) (st : HybridState n) :
    (st.setAbortAll C).toHybridState c =
      { st.toHybridState c with party := fun i =>
          if i ∈ C then (st.toHybridState c).party i
          else { (st.toHybridState c).party i with aborted := true } } := by
  refine AuthGMWHybridState.ext (funext fun i => ?_) rfl
  dsimp only [HybridState.toHybridState, HybridState.setAbortAll]
  split_ifs <;> rfl

private theorem depsReady_eq {n c : ℕ} (p : PartyState n) (op : AuthGMWWireOp n) :
    depsReady p.wire.ready op = op.deps.all (p.toPartyState c).ready := by
  rcases op with _ | (_ | _ | _ | _) <;>
    simp [depsReady, AuthGMWWireOp.deps, PartyState.toPartyState]

private theorem syncSlotReady_eq {n c : ℕ} (p : PartyState n) (w : ℕ) (k : AuthGMWSyncKind) :
    syncSlotReady c p w k = authGMWSyncSlotReady (p.toPartyState c) w k := by
  cases k with
  | share => rfl
  | locAnd | cross | sacMask _ =>
    dsimp only [syncSlotReady, authGMWSyncSlotReady, PartyState.toPartyState]
    rcases p.wireCmdAt c w with _ | (_ | (_ | _ | _ | _)) <;> simp [wireOpAsAnd]

private theorem syncLocalBit_eq {n c : ℕ} (p : PartyState n) (w : ℕ) (v : Fin n)
    (k : AuthGMWSyncKind) :
    syncLocalBit p w v k = authGMWSyncLocalBit (p.toPartyState c) w v k := by
  cases k <;> rfl

private theorem stepInput_toPartyState {n : ℕ} (c : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (p : PartyState n) :
    Prod.map id (PartyState.toPartyState c) (p.stepInput c i x) =
      (p.toPartyState c).onInput c i x := by
  cases x with
  | commitInput w owner b =>
    dsimp only [PartyState.stepInput, AuthGMWPartyState.onInput]
    change Prod.map id (PartyState.toPartyState c) _ =
      if w < c ∧ (p.wireCmdAt c w).isNone then _ else _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs
    · refine Prod.ext rfl ?_
      apply AuthGMWPartyState.ext <;>
        first | rfl | exact wireCmdAt_cons_upd rfl p _ | exact lookup_cons_upd _ _ _
    · refine Prod.ext rfl ?_
      apply AuthGMWPartyState.ext <;>
        first | rfl | exact wireCmdAt_cons_upd rfl p _
    · rfl
  | gate w g =>
    dsimp only [PartyState.stepInput, AuthGMWPartyState.onInput]
    change Prod.map id (PartyState.toPartyState c) _ =
      if w < c ∧ g.inBounds c ∧ (p.wireCmdAt c w).isNone then _ else _
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    split_ifs with h
    · refine Prod.ext rfl ?_
      apply AuthGMWPartyState.ext <;>
        first | rfl | exact wireCmdAt_cons_upd (op := .gate g) h.2.1 p _
    · rfl
  | openTo w r =>
    dsimp only [PartyState.stepInput, AuthGMWPartyState.onInput]
    simp only [decide_eq_true_eq]
    split_ifs
    · refine Prod.ext rfl ?_
      apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _
    · rfl
  | queryWire _ | queryOpen _ =>
    dsimp only [PartyState.stepInput, AuthGMWPartyState.onInput, PartyState.toPartyState]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl

/-! ### Monadic simulation helpers and `map_netHandleWord` -/

private theorem map_ite_eq {m : Type → Type} [Functor m] {α β : Type} (f : α → β)
    {P : Prop} [Decidable P] {t e : m α} {t' e' : m β}
    (ht : f <$> t = t') (he : f <$> e = e') :
    f <$> (if P then t else e) = if P then t' else e' := by
  split_ifs <;> assumption

private theorem map_pure_upd {n c : ℕ} (st : HybridState n) (i : Fin n)
    {p' : PartyState n} {q : AuthGMWPartyState n} (hp : p'.toPartyState c = q) :
    Prod.map id (HybridState.toHybridState c) <$>
        (pure (AuthGMWNetR.ack, st.updParty i p') :
          ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)) =
      pure (.ack, (st.toHybridState c).updParty i q) := by
  rw [map_pure]
  dsimp only [Prod.map_apply, id_eq]
  rw [toHybridState_updParty, hp]

private theorem map_bind_opt {n c : ℕ} {α : Type}
    {m₁ m₂ : ProbOracleComp (AuthGMWSubSpec n) (Option α)}
    {k₁ : Option α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    {k₂ : Option α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n)}
    (hm : m₁ = m₂)
    (h0 : Prod.map id (HybridState.toHybridState c) <$> k₁ none = k₂ none)
    (h1 : ∀ a, Prod.map id (HybridState.toHybridState c) <$> k₁ (some a) = k₂ (some a)) :
    Prod.map id (HybridState.toHybridState c) <$> (m₁ >>= k₁) = m₂ >>= k₂ := by
  rw [hm, map_bind]
  exact bind_congr fun o => by cases o; exacts [h0, h1 _]

private theorem map_seq_updSac {n c : ℕ} {β : Type} (st : HybridState n) (i : Fin n)
    {a₁ a₂ : ProbOracleComp (AuthGMWSubSpec n) β} (ha : a₁ = a₂)
    {sc : SacState} {q : AuthGMWPartyState n}
    (hp : ({ st.party i with sac := sc } : PartyState n).toPartyState c = q) :
    Prod.map id (HybridState.toHybridState c) <$>
        (a₁ >>= fun _ => pure (AuthGMWNetR.ack, st.updSac i sc)) =
      (a₂ >>= fun _ => pure (.ack, (st.toHybridState c).updParty i q)) := by
  rw [ha, map_bind]
  exact bind_congr fun _ => map_pure_upd st i hp

private theorem map_and_guard {n c : ℕ} (cmd : Option (AuthGMWWireOp n)) (st : HybridState n)
    (f : ℕ → ℕ → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n))
    (g : ℕ → ℕ → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n))
    (h : ∀ w₁ w₂, Prod.map id (HybridState.toHybridState c) <$> f w₁ w₂ = g w₁ w₂) :
    Prod.map id (HybridState.toHybridState c) <$>
        (match wireOpAsAnd cmd with | some (w₁, w₂) => f w₁ w₂ | none => pure (.ack, st)) =
      (match cmd with
        | some (.gate (.and w₁ w₂)) => g w₁ w₂
        | _ => pure (.ack, st.toHybridState c)) := by
  rcases cmd with _ | (_ | (_ | _ | _ | ⟨w₁, w₂⟩))
  all_goals first | exact map_pure _ _ | exact h w₁ w₂

private theorem map_and_guard_any {n c : ℕ} (cmd : Option (AuthGMWWireOp n)) (st : HybridState n)
    (f : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n))
    (g : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n))
    (h : Prod.map id (HybridState.toHybridState c) <$> f = g) :
    Prod.map id (HybridState.toHybridState c) <$>
        (match wireOpAsAnd cmd with | some _ => f | none => pure (.ack, st)) =
      (match cmd with
        | some (.gate (.and _ _)) => g
        | _ => pure (.ack, st.toHybridState c)) := by
  rcases cmd with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
  all_goals first | exact map_pure _ _ | exact h

private theorem toPartyState_startLin {n c : ℕ} (p : PartyState n) (w : ℕ) (sh : Bool) :
    ({ p with wire := { p.wire with
        started := w :: p.wire.started
        share := (w, sh) :: p.wire.share } } : PartyState n).toPartyState c =
      { p.toPartyState c with
        started := Function.update (p.toPartyState c).started w true
        shareCommitted := Function.update (p.toPartyState c).shareCommitted w true
        share := Function.update (p.toPartyState c).share w sh } := by
  apply AuthGMWPartyState.ext <;>
    first
    | rfl
    | exact contains_cons_upd _ _
    | exact lookup_isSome_cons_upd _ _ _
    | exact lookup_getD_cons_upd _ _ _

private theorem map_netStartWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (op : AuthGMWWireOp n) (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netStartWire κ c C i w op st =
      authGMWNetHandle κ c C (.startWire i w op) (st.toHybridState c) := by
  dsimp only [netStartWire, authGMWNetHandle, authGMWHandleStartWire]
  refine map_ite_eq _ (map_pure _ _) ?_
  rw [depsReady_eq (c := c) (st.party i) op]
  refine map_ite_eq _ ?_ (map_pure _ _)
  cases op with
  | input owner =>
    dsimp only [wireOpAsInput]
    refine map_ite_eq _ ?_ (map_pure _ _)
    have hp : ({ st.party i with wire := { (st.party i).wire with
        started := w :: (st.party i).wire.started } } : PartyState n).toPartyState c =
        { (st.party i).toPartyState c with
          started := Function.update ((st.party i).toPartyState c).started w true } := by
      apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _
    by_cases hio : i = owner
    · simp only [dite_eq_left hio, map_bind]
      exact bind_congr fun _ => map_pure_upd st i hp
    · simp only [dite_eq_right hio, map_bind]
      exact bind_congr fun _ => map_pure_upd st i hp
  | gate g =>
    cases g with
    | const _ | not _ | xor _ _ =>
      dsimp only [wireOpAsInput, wireOpAsAnd, localShareWord, mpGMWLocalShare, mpGMWGateOpen]
      simp only [map_bind]
      exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
        congrArg (_ >>= ·) (funext fun _ =>
          map_pure_upd st i (toPartyState_startLin (st.party i) w _))))
    | and _ _ =>
      dsimp only [wireOpAsInput, wireOpAsAnd]
      simp only [map_bind]
      exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
        map_pure_upd st i (by
          apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _ |
            exact lookup_getD_cons_upd _ _ _)))

private theorem map_netFinishInput {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netFinishInput κ c C i w st =
      authGMWNetHandle κ c C (.finishInputShare i w) (st.toHybridState c) := by
  dsimp only [netFinishInput, authGMWNetHandle, authGMWHandleFinishInput]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  have hwc : ((st.toHybridState c).party i).wireCmd w = (st.party i).wireCmdAt c w := rfl
  rw [hwc]
  cases (st.party i).wireCmdAt c w with
  | none => dsimp only [wireOpAsInput]; exact map_pure _ _
  | some op =>
    cases op with
    | gate _ => dsimp only [wireOpAsInput]; exact map_pure _ _
    | input owner =>
      dsimp only [wireOpAsInput]
      by_cases hio : i = owner
      · simp only [dite_eq_left hio, map_bind]
        refine bind_congr fun acc => ?_
        cases acc with
        | none => exact map_pure _ _
        | some _ =>
          simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updShare]
          rfl
      · simp only [dite_eq_right hio, map_bind]
        refine bind_congr fun rm => ?_
        cases authGMWExtractMulShare rm with
        | none => exact map_pure _ _
        | some _ =>
          simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updShare]

private theorem map_netFinishAnd {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netFinishAnd κ c C i w st =
      authGMWNetHandle κ c C (.finishAndShare i w) (st.toHybridState c) := by
  dsimp only [netFinishAnd, authGMWNetHandle, authGMWHandleFinishAnd]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard_any ((st.party i).wireCmdAt c w) st _ _ ?_
  simp only [map_bind]
  refine congrArg (_ >>= ·) (funext fun _ => map_ite_eq _ ?_ (map_pure _ _))
  simp only [map_bind]
  refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
    congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
      map_pure_upd st i ?_))))
  apply AuthGMWPartyState.ext <;>
    first | rfl | exact lookup_isSome_cons_upd _ _ _ | exact lookup_getD_cons_upd _ _ _ |
      (funext k; dsimp only [HybridState.toHybridState, PartyState.toPartyState]
       by_cases hk : k.1 = w <;> simp [List.lookup_cons_eq_ite, hk])

private theorem map_netSacStart {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacStart κ c C i w t st =
      authGMWNetHandle κ c C (.sacStart i w t) (st.toHybridState c) := by
  dsimp only [netSacStart, authGMWNetHandle, authGMWHandleSacStartProd]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ => ?_
  simp only [map_bind]
  exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
    congrArg (_ >>= ·) (funext fun _ => map_pure_upd st i (by
      apply AuthGMWPartyState.ext <;>
        first | rfl | exact lookup_isSome_cons_upd _ _ _ | exact lookup_getD_cons_upd _ _ _))))

private theorem map_netSacFinishProd {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacFinishProd κ c C i w t st =
      authGMWNetHandle κ c C (.sacFinishProd i w t) (st.toHybridState c) := by
  dsimp only [netSacFinishProd, authGMWNetHandle, authGMWHandleSacStartProd]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ =>
    map_bind_opt rfl (map_pure _ _) fun _ => map_seq_updSac st i rfl ?_
  apply AuthGMWPartyState.ext <;>
    first | rfl | exact lookup_isSome_cons_upd _ _ _ | exact lookup_getD_cons_upd _ _ _

private theorem map_netSacCommitCoin {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacCommitCoin κ c C i w t st =
      authGMWNetHandle κ c C (.sacCommitCoin i w t) (st.toHybridState c) := by
  dsimp only [netSacCommitCoin, authGMWNetHandle, authGMWHandleSacCoin]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard_any ((st.party i).wireCmdAt c w) st _ _ ?_
  simp only [map_bind]
  refine congrArg (_ >>= ·) (funext fun _ => map_ite_eq _ ?_ (map_pure _ _))
  simp only [map_bind]
  exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
    map_pure_upd st i (by
      apply AuthGMWPartyState.ext <;>
        first | rfl | exact lookup_isSome_cons_upd _ _ _ | exact lookup_getD_cons_upd _ _ _)))

private theorem map_netSacOpenCoin {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacOpenCoin κ c C i w t st =
      authGMWNetHandle κ c C (.sacOpenCoin i w t) (st.toHybridState c) := by
  dsimp only [netSacOpenCoin, authGMWNetHandle, authGMWHandleSacCoin]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  simp only [map_bind]
  refine congrArg (_ >>= ·) (funext fun _ => map_ite_eq _ ?_ (map_pure _ _))
  simp only [map_bind]
  exact congrArg (_ >>= ·) (funext fun _ => map_pure_upd st i (by
    apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _))

private theorem map_netSacOpenDV {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    (Prod.map id (HybridState.toHybridState c) <$> netSacOpenD κ c C i w t st =
      authGMWNetHandle κ c C (.sacOpenD i w t) (st.toHybridState c)) ∧
    (Prod.map id (HybridState.toHybridState c) <$> netSacOpenV κ c C i w t st =
      authGMWNetHandle κ c C (.sacOpenV i w t) (st.toHybridState c)) := by
  dsimp only [netSacOpenD, netSacOpenV, authGMWNetHandle, authGMWHandleSacOpenVerify]
  constructor
  all_goals
    refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
    refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ =>
      map_bind_opt rfl (map_pure _ _) fun _ => map_seq_updSac st i rfl ?_
    apply AuthGMWPartyState.ext <;>
      first | rfl | exact lookup_isSome_cons_upd _ _ _ | exact lookup_getD_cons_upd _ _ _

private theorem map_netSacVerify {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netSacVerify κ c C i w t st =
      authGMWNetHandle κ c C (.sacVerify i w t) (st.toHybridState c) := by
  dsimp only [netSacVerify, authGMWNetHandle, authGMWHandleSacOpenVerify]
  refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
  refine map_and_guard ((st.party i).wireCmdAt c w) st _ _ fun _ _ => ?_
  simp only [map_bind]
  refine congrArg (_ >>= ·) (funext fun o => ?_)
  cases o with
  | none => exact map_pure _ _
  | some _ =>
    refine map_ite_eq _ (map_pure_upd st i ?_) (map_pure _ _)
    apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _

private theorem map_netSyncCommitCh {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (b : Bool) (st : HybridState n) :
    (Prod.map id (HybridState.toHybridState c) <$> netSyncCommitMask κ c C sk st =
      authGMWHandleSync κ c C (.syncCommitMask sk) (st.toHybridState c)) ∧
    (Prod.map id (HybridState.toHybridState c) <$> netSyncChallenge κ c C sk b st =
      authGMWHandleSync κ c C (.syncChallenge sk b) (st.toHybridState c)) := by
  constructor
  · dsimp only [netSyncCommitMask, authGMWHandleSync]
    by_cases hne : sk.sender ≠ sk.verifier
    · simp only [dite_eq_left hne, syncSlotReady_eq]
      refine map_ite_eq _ ?_ (map_pure _ _)
      simp only [map_bind]
      exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
        congrArg (_ >>= ·) (funext fun _ => map_pure_upd st sk.sender (by
          apply AuthGMWPartyState.ext <;>
            first | rfl | exact lookup_isSome_cons_upd _ _ _ | exact lookup_getD_cons_upd _ _ _))))
    · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]
  · dsimp only [netSyncChallenge, authGMWHandleSync]
    by_cases hne : sk.verifier ≠ sk.sender
    · simp only [dite_eq_left hne]
      refine map_ite_eq _ (map_ite_eq _ ?_ ?_) (map_pure _ _)
      · simp only [map_pure, Prod.map_apply, id_eq, toHybridState_updSyncCh]
      · simp only [map_bind]
        refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
          congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
            map_ite_eq _ ?_ (map_pure _ _)))))
        simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updSyncCh]
    · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netSyncRespVer {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sk : AuthGMWSyncKey n)
    (b : Bool) (st : HybridState n) :
    (Prod.map id (HybridState.toHybridState c) <$> netSyncRespond κ c C sk b st =
      authGMWHandleSync κ c C (.syncRespond sk b) (st.toHybridState c)) ∧
    (Prod.map id (HybridState.toHybridState c) <$> netSyncVerify κ c C sk st =
      authGMWHandleSync κ c C (.syncVerify sk) (st.toHybridState c)) := by
  have hch : (st.toHybridState c).pub.syncChallenge sk = st.pub.syncChallenge.lookup sk := rfl
  have hrs : (st.toHybridState c).pub.syncResponse sk = st.pub.syncResponse.lookup sk := rfl
  constructor
  · dsimp only [netSyncRespond, authGMWHandleSync]
    by_cases hne : sk.sender ≠ sk.verifier
    · simp only [dite_eq_left hne]
      refine map_ite_eq _ ?_ (map_pure _ _)
      rw [hch]
      cases st.pub.syncChallenge.lookup sk with
      | none => exact map_pure _ _
      | some _ =>
        dsimp only
        refine map_ite_eq _ ?_ ?_
        · simp only [map_pure, Prod.map_apply, id_eq, toHybridState_updSyncResp]
        · simp only [syncSlotReady_eq, syncLocalBit_eq (c := c)]
          refine map_ite_eq _ ?_ (map_pure _ _)
          simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updSyncResp]
          rfl
    · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]
  · dsimp only [netSyncVerify, authGMWHandleSync]
    by_cases hne : sk.verifier ≠ sk.sender
    · simp only [dite_eq_left hne]
      refine map_ite_eq _ ?_ (map_pure _ _)
      rw [hch, hrs]
      cases st.pub.syncChallenge.lookup sk <;> cases st.pub.syncResponse.lookup sk <;>
        dsimp only <;> try exact map_pure _ _
      simp only [map_bind]
      refine bind_congr fun _ => bind_congr fun _ =>
        map_ite_eq _ (map_pure_upd st sk.verifier ?_) (map_pure _ _)
      apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _
    · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem checkPeerWire_eq {n : ℕ} (κ c : ℕ) (i j : Fin n) (hne : i ≠ j)
    (p : PartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    checkPeerWire κ i j hne p w op = authGMWCheckPeerWire κ i j hne (p.toPartyState c) w op := by
  dsimp only [checkPeerWire, authGMWCheckPeerWire]
  rcases op with _ | (_ | _ | _ | _) <;> rfl

private theorem partyCanFinalize_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (p : PartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    partyCanFinalize κ c C i p w op =
      authGMWPartyCanFinalize κ c C i (p.toPartyState c) w op := by
  have hsac : (if (wireOpAsAnd (some op)).isSome then allSacVerified κ p w else true) =
      (match op with
        | .gate (.and _ _) => authGMWAllSacVerified κ (p.toPartyState c) w
        | _ => true) := by
    rcases op with _ | (_ | _ | _ | _) <;> rfl
  dsimp only [partyCanFinalize, authGMWPartyCanFinalize]
  simp only [hsac, checkPeerWire_eq κ c]
  rfl

private theorem map_netOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ) (r : Fin n)
    (st : HybridState n) :
    (Prod.map id (HybridState.toHybridState c) <$> netStartOpen κ c C i w r st =
      authGMWNetHandle κ c C (.startOpen i w r) (st.toHybridState c)) ∧
    (Prod.map id (HybridState.toHybridState c) <$> netSendOpen κ c C i w r st =
      authGMWNetHandle κ c C (.sendOpen i w r) (st.toHybridState c)) ∧
    (Prod.map id (HybridState.toHybridState c) <$> netFinalizeOpen κ c C w r st =
      authGMWNetHandle κ c C (.finalizeOpen w r) (st.toHybridState c)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [netStartOpen, authGMWNetHandle]
    refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
    have hp : ({ st.party i with openSt := { (st.party i).openSt with
        openStarted := (w, r) :: (st.party i).openSt.openStarted } } :
          PartyState n).toPartyState c =
        { (st.party i).toPartyState c with
          openStarted := Function.update ((st.party i).toPartyState c).openStarted (w, r) true } :=
      by apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _
    by_cases hir : i = r
    · simp only [dite_eq_left hir, map_bind]
      exact bind_congr fun _ => map_pure_upd st i hp
    · simp only [dite_eq_right hir, map_bind]
      exact bind_congr fun _ => map_pure_upd st i hp
  · dsimp only [netSendOpen, authGMWNetHandle]
    by_cases hne : i ≠ r
    · simp only [dite_eq_left hne]
      refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
      simp only [map_bind]
      refine congrArg (_ >>= ·) (funext fun rm => ?_)
      cases authGMWExtractMulShare rm with
      | none => exact map_pure _ _
      | some _ =>
        simp only [map_bind]
        exact congrArg (_ >>= ·) (funext fun _ => map_pure_upd st i (by
          apply AuthGMWPartyState.ext <;> first | rfl | exact contains_cons_upd _ _))
    · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]
  · dsimp only [netFinalizeOpen, authGMWNetHandle]
    refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
    simp only [map_bind]
    refine congrArg (_ >>= ·) (funext fun acc => ?_)
    cases acc with
    | none => exact map_pure _ _
    | some _ =>
      exact map_pure_upd st r (by
        apply AuthGMWPartyState.ext <;> first | rfl | exact lookup_cons_upd _ _ _)

/-- `netHandleWord` exactly simulates `authGMWNetHandle` along `HybridState.toHybridState c` for
every state `st` (including off-image decoded states). -/
theorem map_netHandleWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : HybridState n) :
    Prod.map id (HybridState.toHybridState c) <$> netHandleWord κ c C q st =
      authGMWNetHandle κ c C q (st.toHybridState c) := by
  cases q with
  | initZero i =>
    dsimp only [netHandleWord, netInitZero, authGMWNetHandle]
    refine map_ite_eq _ (map_pure _ _) (map_ite_eq _ ?_ (map_pure _ _))
    simp only [map_bind]
    exact congrArg (_ >>= ·) (funext fun _ => map_pure_upd st i rfl)
  | startWire i w op => exact map_netStartWire κ c C i w op st
  | finishInputShare i w => exact map_netFinishInput κ c C i w st
  | finishAndShare i w => exact map_netFinishAnd κ c C i w st
  | sacStart i w t => exact map_netSacStart κ c C i w t st
  | sacFinishProd i w t => exact map_netSacFinishProd κ c C i w t st
  | sacCommitCoin i w t => exact map_netSacCommitCoin κ c C i w t st
  | sacOpenCoin i w t => exact map_netSacOpenCoin κ c C i w t st
  | sacOpenD i w t => exact (map_netSacOpenDV κ c C i w t st).1
  | sacOpenV i w t => exact (map_netSacOpenDV κ c C i w t st).2
  | sacVerify i w t => exact map_netSacVerify κ c C i w t st
  | syncCommitMask sk => exact (map_netSyncCommitCh κ c C sk false st).1
  | syncChallenge sk b => exact (map_netSyncCommitCh κ c C sk b st).2
  | syncRespond sk b => exact (map_netSyncRespVer κ c C sk b st).1
  | syncVerify sk => exact (map_netSyncRespVer κ c C sk false st).2
  | finalizeWire w op =>
    dsimp only [netHandleWord, netFinalizeWire, authGMWNetHandle]
    simp only [partyCanFinalize_eq, map_bind, map_pure, Prod.map_apply, id_eq]
    refine congrArg (_ >>= ·) (funext fun ok => ?_)
    cases ok <;> simp [toHybridState_setReadyAll]
  | startOpen i w r => exact (map_netOpen κ c C i w r st).1
  | sendOpen s w r => exact (map_netOpen κ c C s w r st).2.1
  | finalizeOpen w r => exact (map_netOpen κ c C r w r st).2.2
  | abort =>
    simp only [netHandleWord, authGMWNetHandle, map_pure, Prod.map_apply, id_eq,
      toHybridState_setAbortAll]

end AuthGMWWordState

/-! ### Exact UC execution equivalence -/

private theorem pkgWrap_authGMWHybridWord_handle_map {n : ℕ} (cap : ℕ → ℕ)
    {NQ NR : Fin (pairCount n + 1) → Type} (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × AuthGMWInput n) ⊕ HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) NQ)
    (s : AuthGMWWordState.HybridState n) :
    let inj := fun (j : Fin (pairCount n + 1)) (r : NR j) =>
      (⟨j, r⟩ : (m : Fin (pairCount n + 1)) × NR m)
    ((pkgMultiHybridWrap (NQ := NQ) inj (authGMWHybrid n cap κ C)).handle q).run
        (s.toHybridState (cap κ)) =
      Prod.map id (AuthGMWWordState.HybridState.toHybridState (cap κ)) <$>
        ((pkgMultiHybridWrap (NQ := NQ) inj (authGMWHybridWord n cap κ C)).handle q).run s := by
  intro inj
  rcases q with ⟨i, x⟩ | (nq | ⟨j, sq⟩)
  · dsimp only [pkgMultiHybridWrap, authGMWHybrid, authGMWHybridWord, StateT.run]
    split_ifs
    · rfl
    · have hst := AuthGMWWordState.stepInput_toPartyState (cap κ) i x (s.party i)
      let res := (s.party i).stepInput (cap κ) i x
      change pure ((s.toHybridState (cap κ) |>.party i |>.onInput (cap κ) i x).1,
          (s.toHybridState (cap κ)).updParty i
            ((s.toHybridState (cap κ) |>.party i |>.onInput (cap κ) i x).2)) =
        pure (res.1, (s.updParty i res.2).toHybridState (cap κ))
      refine congrArg pure (Prod.ext (congrArg Prod.fst hst).symm ?_)
      rw [AuthGMWWordState.toHybridState_updParty]
      exact congrArg ((s.toHybridState (cap κ)).updParty i) (congrArg Prod.snd hst).symm
  · dsimp only [pkgMultiHybridWrap, authGMWHybrid, authGMWHybridWord, Functor.map, StateT.map,
      StateT.run]
    change liftHetMultiParty (authGMWNetHandle κ (cap κ) C nq (s.toHybridState (cap κ)) >>=
        fun p => pure (Sum.inl p.1, p.2)) =
      Prod.map id (AuthGMWWordState.HybridState.toHybridState (cap κ)) <$>
        liftHetMultiParty (AuthGMWWordState.netHandleWord κ (cap κ) C nq s >>=
          fun p => pure (Sum.inl p.1, p.2))
    rw [← AuthGMWWordState.map_netHandleWord κ (cap κ) C nq s, bind_map_left,
      liftHetMultiParty_bind, liftHetMultiParty_bind, map_bind]
    exact bind_congr fun _ => rfl
  · let qq := (fun r => (Sum.inr (inj j r) : AuthGMWNetR ⊕ _)) <$> ProbOracleComp.query
      (spec := hetSessionSpec n (AuthGMWSubIn n) (AuthGMWSubOut n) NQ NR) ⟨j, Sum.inr sq⟩
    change (StateT.lift qq).run (s.toHybridState (cap κ)) =
      Prod.map id (AuthGMWWordState.HybridState.toHybridState (cap κ)) <$> (StateT.lift qq).run s
    simp only [qq, StateT.run_lift, bind_pure_comp, ← LawfulFunctor.comp_map]
    rfl

/-- Exact UC execution equivalence when replacing `authGMWHybrid n cap` by `authGMWHybridWord n cap`
over any heterogeneous subroutine family `σ`, for every `n : ℕ` (including `n = 0` and `n = 1`). -/
theorem eval_exec_composeHetFamily_authGMWHybridWord_eq (n : ℕ) (cap : ℕ → ℕ)
    {NQ NR : Fin (pairCount n + 1) → Type} {AdvQ AdvR : Type}
    (σ : (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j) (NQ j) (NR j))
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n)
        fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
      (AuthGMWNetR ⊕ ((j : Fin (pairCount n + 1)) × RoutedNetR (AuthGMWSubOut n j) (NR j)))
      AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (authGMWHybridWord n cap) σ) A C Z κ z).eval =
      (exec (composeHetFamily (authGMWHybrid n cap) σ) A C Z κ z).eval := by
  let R := hetSessionRouter C fun j => σ j κ C
  let rep : AuthGMWWordState.HybridState n × R.State → AuthGMWHybridState n × R.State :=
    fun s => (s.1.toHybridState (cap κ), s.2)
  refine eval_exec_eq_of_protocol_represent
    (composeHetFamily (authGMWHybridWord n cap) σ)
    (composeHetFamily (authGMWHybrid n cap) σ) A C Z κ z rep ?_ fun q ⟨sA, sP⟩ => ?_
  · simp only [composeHetFamily, pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap,
      authGMWHybridWord, authGMWHybrid, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_bind, PMF.pure_map]
    rfl
  · let inj := (hetReplyPkg (pairCount n + 1) (AuthGMWSubOut n) NR).inj
    let W₁ := pkgMultiHybridWrap (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
      inj (authGMWHybridWord n cap κ C)
    let W₂ := pkgMultiHybridWrap (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
      inj (authGMWHybrid n cap κ C)
    have h1 := Machine.closeEval_comp_handle W₁ R q sA sP
    have h2 := Machine.closeEval_comp_handle W₂ R q (sA.toHybridState (cap κ)) sP
    have hmap := pkgWrap_authGMWHybridWord_handle_map
      (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (NQ j))
      (NR := fun j => RoutedNetR (AuthGMWSubOut n j) (NR j)) cap κ C q sA
    have hrun := (congrArg (fun p => Machine.closeEval (R.runFrom p sP)) hmap).trans
      ((congrArg Machine.closeEval (Machine.runFrom_map R _ _ sP)).trans
        (Machine.closeEval_map _ _))
    refine (congrArg (PMF.map (Prod.map id rep)) h1).trans ((PMF.map_comp _ _ _).trans ?_)
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (congrArg (PMF.map (Equiv.prodAssoc _ W₂.State R.State)) hrun.symm)
    refine Eq.trans ?_ (PMF.map_comp
      (Prod.map (Prod.map id (AuthGMWWordState.HybridState.toHybridState (cap κ))) id)
      (Machine.closeEval (R.runFrom ((W₁.handle q).run sA) sP))
      (Equiv.prodAssoc _ (AuthGMWHybridState n) R.State)).symm
    exact congrArg (fun f => PMF.map f (Machine.closeEval (R.runFrom ((W₁.handle q).run sA) sP)))
      (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private def pairRestrictHandler {n : ℕ} {In Out NQ NR : Type} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    (q : (Fin n × In) ⊕ RoutedNetQ n In NQ) →
      ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))
        (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) q)
  | .inl (i, x) =>
    (pairIndex p0 p1 hne i).elim (pure none) fun role => queryParty role x
  | .inr (.inl (i, x)) =>
    (pairIndex p0 p1 hne i).elim (pure (.inl none)) fun role => queryAdv (.inl (role, x))
  | .inr (.inr q) => queryAdv (.inr q)

private theorem pairIndex_mem_pairCorrupt {n : ℕ} {p0 p1 : Fin n} (hne : p0 ≠ p1)
    (C : Finset (Fin n)) {i : Fin n} {role : Fin 2} (hr : pairIndex p0 p1 hne i = some role) :
    role ∈ pairCorrupt p0 p1 hne C ↔ i ∈ C := by
  dsimp only [pairIndex] at hr
  split_ifs at hr with h0 h1
  · cases Option.some.inj hr; simp [h0]
  · cases Option.some.inj hr; simp [h1]

private theorem handle_corruptRouter_embedPair_eq {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (eq : (Fin n × In) ⊕ RoutedNetQ n In NQ) (s : (π κ (pairCorrupt p0 p1 hne C)).State) :
    ((corruptRouter C (π.embedPair p0 p1 hne κ C)).handle eq).run s =
      (corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).runFrom
        (pairRestrictHandler p0 p1 hne eq) s := by
  rcases eq with ⟨i, x⟩ | (⟨i, x⟩ | nq)
  · cases hr : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C <;>
        simp [pairRestrictHandler, corruptRouter, Protocol.embedPair, hi, hr]
    | some role =>
      have hm := pairIndex_mem_pairCorrupt hne C hr
      by_cases hi : i ∈ C <;>
        simp [pairRestrictHandler, queryParty, corruptRouter, Protocol.embedPair, hi, hr, hm]
  · cases hr : pairIndex p0 p1 hne i with
    | none =>
      by_cases hi : i ∈ C <;>
        simp [pairRestrictHandler, corruptRouter, routeNet, Protocol.embedPair, hi, hr]
    | some role =>
      have hm := pairIndex_mem_pairCorrupt hne C hr
      by_cases hi : i ∈ C <;>
        simp [pairRestrictHandler, queryAdv, corruptRouter, routeNet, Protocol.embedPair,
          hi, hr, hm]
  · simp [pairRestrictHandler, queryAdv, corruptRouter, routeNet, Protocol.embedPair]

private theorem runFrom_corruptRouter_embedPair_eq {n : ℕ} {In Out NQ NR α : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) α)
    (s : (π κ (pairCorrupt p0 p1 hne C)).State) :
    (corruptRouter C (π.embedPair p0 p1 hne κ C)).runFrom prog s =
      (corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))).runFrom
        (ProbOracleComp.simulate (pairRestrictHandler p0 p1 hne) prog) s := by
  let M₁ := corruptRouter C (π.embedPair p0 p1 hne κ C)
  let M₂ := corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))
  induction prog generalizing s with
  | pure a =>
    let s₁ : M₁.State := s
    let s₂ : M₂.State := s
    change M₁.runFrom (pure a) s₁ =
      M₂.runFrom (ProbOracleComp.simulate (pairRestrictHandler p0 p1 hne) (pure a)) s₂
    rw [ProbOracleComp.simulate_pure, Machine.runFrom_pure, Machine.runFrom_pure]
    rfl
  | liftBind q cont ih =>
    let s₁ : M₁.State := s
    let s₂ : M₂.State := s
    cases q with
    | inl k =>
      change M₁.runFrom (OracleComp.query (.inl k) >>= cont) s₁ =
        M₂.runFrom (ProbOracleComp.simulate (pairRestrictHandler p0 p1 hne)
          (OracleComp.query (.inl k) >>= cont)) s₂
      rw [ProbOracleComp.simulate_bind, Machine.runFrom_bind, Machine.runFrom_bind]
      simp only [ProbOracleComp.simulate, OracleComp.substitute_query, OracleComp.sumHandler]
      have hL := (congrArg (· >>= fun p => M₁.runFrom (cont p.1) p.2)
        (runFrom_query_sample M₁ k s₁)).trans (bind_map_left _ _ _)
      have hR := (congrArg (· >>= fun p => M₂.runFrom
          (ProbOracleComp.simulate (pairRestrictHandler p0 p1 hne) (cont p.1)) p.2)
        (runFrom_query_sample M₂ k s₂)).trans (bind_map_left _ _ _)
      exact hL.trans ((bind_congr fun x => ih x s).trans hR.symm)
    | inr eq =>
      change M₁.runFrom (ProbOracleComp.query eq >>= cont) s₁ =
        M₂.runFrom (ProbOracleComp.simulate (pairRestrictHandler p0 p1 hne)
          (ProbOracleComp.query eq >>= cont)) s₂
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query]
      dsimp only [M₁, M₂, s₁, s₂]
      rw [handle_corruptRouter_embedPair_eq]
      exact bind_congr fun ⟨r, s'⟩ => ih r s'

private theorem exec_embedPair_dummy_eq {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (κ : ℕ) (z : List Bool) :
    exec (π.embedPair p0 p1 hne) (dummyAdversary n _ _) C Z κ z =
      exec π (dummyAdversary 2 _ _) (pairCorrupt p0 p1 hne C)
        (fun κ' z' => ProbOracleComp.simulate (pairRestrictHandler p0 p1 hne) (Z κ' z')) κ z := by
  rw [exec_dummyAdversary, exec_dummyAdversary]
  dsimp only [Machine.run, Machine.link]
  exact congrArg Machine.closeProgram (bind_congr fun s =>
    congrArg (Prod.fst <$> ·) (runFrom_corruptRouter_embedPair_eq p0 p1 hne π κ C (Z κ z) s))

/-- Exact UC execution equivalence between `authGMWSubFamilyWord n cap j` and
`authGMWSubFamily n cap j` for every session `j : Fin (pairCount n + 1)` and every `n : ℕ`. -/
theorem eval_exec_authGMWSubFamilyWord_eq (n : ℕ) (cap : ℕ → ℕ) (j : Fin (pairCount n + 1))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
      (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (AuthGMWSubIn n j) (AuthGMWSubOut n j) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWSubFamilyWord n cap j) A C Z κ z).eval =
      (exec (authGMWSubFamily n cap j) A C Z κ z).eval := by
  refine Fin.cases ?_ (fun e => ?_) j A Z
  · intro A Z
    exact eval_exec_fMultiHComWord_eq n (authGMWMultiCap n cap) A C Z κ z
  · intro A Z
    rw [exec_eq_exec_dummy (authGMWSubFamilyWord n cap e.succ),
      exec_eq_exec_dummy (authGMWSubFamily n cap e.succ)]
    let Z' : Environment n HComMulInput HComMulOutput
        (RoutedNetQ n HComMulInput HComMulBackdoor)
        (RoutedNetR HComMulOutput HComMulBackR) := absorbAdversary C A Z
    change (exec ((fHComMulWord (authGMWPairCap cap)).toProtocol.embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)) (dummyAdversary n _ _) C Z' κ z).eval =
      (exec ((fHComMul (authGMWPairCap cap)).toProtocol.embedPair
        (pair0 e) (pair1 e) (pair0_ne_pair1 e)) (dummyAdversary n _ _) C Z' κ z).eval
    rw [exec_embedPair_dummy_eq, exec_embedPair_dummy_eq]
    exact eval_exec_fHComMulWord_eq (authGMWPairCap cap) _ _ _ κ z

/-- Exact UC execution equivalence between `authGMWWordProtocol n cap` and `authGMWProtocol n cap`
for every party count `n : ℕ` (including `n = 0` and `n = 1`), adversary, static corruption set,
environment, security parameter, and auxiliary word. -/
theorem eval_exec_authGMWWordProtocol_eq (n : ℕ) (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMWWordProtocol n cap) A C Z κ z).eval =
      (exec (authGMWProtocol n cap) A C Z κ z).eval := by
  rw [authGMWWordProtocol, eval_exec_composeHetFamily_authGMWHybridWord_eq, authGMWProtocol,
    exec_eq_exec_dummy (composeHetFamily _ (authGMWSubFamilyWord n cap)),
    exec_eq_exec_dummy (composeHetFamily _ (authGMWSubFamily n cap)),
    exec_composeHetFamily_dummy, exec_composeHetFamily_dummy]
  let real := fun j => corruptRouter C (authGMWSubFamilyWord n cap j κ C)
  let ideal := fun j => corruptRouter C (authGMWSubFamily n cap j κ C)
  let D := absorbHetMultiHybrid C (authGMWHybrid n cap) (absorbAdversary C A Z) κ z
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp ?_)
  change SSP.advantage D (SSP.parFinDep real) (SSP.parFinDep ideal) ≤ 0
  refine (SSP.advantage_parFinDep_le_sum real ideal D).trans_eq (Finset.sum_eq_zero fun j _ => ?_)
  let Dj := SSP.hybridDistinguisherDep real ideal D j
  refine Game.advantage_eq_zero_iff.mpr ?_
  have hj := eval_exec_authGMWSubFamilyWord_eq n cap j (dummyAdversary n _ _) C
    (fun _ _ => Dj) κ z
  simpa only [exec_dummyAdversary] using hj

/- Boundary `n = 0`: `eval_exec_authGMWWordProtocol_eq` holds with empty party set. -/
private example {AdvQ AdvR : Type}
    (A : ExecAdversary 0 (AuthGMWInput 0) AuthGMWOutput
      (AuthGMWCompNetQ 0) (AuthGMWCompNetR 0) AdvQ AdvR)
    (Z : Environment 0 (AuthGMWInput 0) AuthGMWOutput AdvQ AdvR) :
    (exec (authGMWWordProtocol 0 fun _ => 0) A ∅ Z 0 []).eval =
      (exec (authGMWProtocol 0 fun _ => 0) A ∅ Z 0 []).eval :=
  eval_exec_authGMWWordProtocol_eq 0 _ A ∅ Z 0 []

end Cslib.Crypto.Protocols.UC

end
