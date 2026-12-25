/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Exact UC Execution Equivalence for `authGMWSimWord`

Proves that `authGMWSimWord n cap` (`AuthGMWSimWordState.Core`) induces the exact same UC execution
distribution as `authGMWSim n cap` (`AuthGMWMultiParty.AuthGMWSim`, #1212) against both
`fAuthGMW n cap` and `fAuthGMWWord n cap`, for every party count `n : ℕ` (including `n = 0` and
`n = 1`), capacity schedule `cap`, static corruption set `C`, environment `Z`, security parameter
`κ`, and auxiliary input `z`.

## Proof strategy

The combined ideal execution state `(sW, sF) : AuthGMWSimWordState n × AuthGMWState n` maintains
the invariant `PairWF sW.hm ∧ sF.cap = cap κ`: `PairWF sW.hm` preserves prepaid framing credits so
`simPairBackdoorWord` simulates `AuthGMWSim.simPairBackdoor` in law, and `sF.cap = cap κ` ensures
`wireVote i br = true` on `.startWire i w op` forces `op.inBounds (cap κ) = true`. Every activation
commutes with `(sW, sF) ↦ (sW.toSimState (cap κ), sF)` on invariant states, so
`ProbOracleComp.runWith_map_fst_of_invariant` yields `eval_exec_authGMWSimWord_eq`, and composing
with `eval_exec_fAuthGMWWord_eq` yields `eval_exec_fAuthGMWWord_authGMWSimWord_eq`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWSimWord_eq`: exact UC execution equivalence between
  `(fAuthGMW n cap, authGMWSimWord n cap)` and `(fAuthGMW n cap, authGMWSim n cap)` for every `n`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fAuthGMWWord_authGMWSimWord_eq`: exact UC execution
  equivalence between `(fAuthGMWWord n cap, authGMWSimWord n cap)` and
  `(fAuthGMW n cap, authGMWSim n cap)` for every `n`.

## Scope and guarantees

All results hold in this library's fixed-`n`, static-corruption, pull-based UC execution model
(`Execution.lean`, `HetMultiSession.lean`). No uniform strict-PPT certificate and no equivalence
with interactive Turing machine UC [Canetti2020] is claimed here.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open AuthGMWSim (IdealNetSpec edgeParty edgeCorrupt roleShare pivot? isPivot isPad1MulId
  wireVote openVote qIdealParty qIdealBack forCorrupt)
open AuthGMWWordState (HybridState PartyState wireOpAsInput wireOpAsAnd localShareWord
  syncSlotReady syncLocalBit allSyncVerified allSacVerified allOpenStarted)

namespace AuthGMWSimWordState

/-! ### Initial state, control-flow combinators, and `HybridState` commutation -/

/-- `AuthGMWSimWordState.init` projects to `AuthGMWSim.initState`. -/
theorem toSimState_init (n κ c : ℕ) (C : Finset (Fin n)) :
    (init n κ c C).toSimState c = AuthGMWSim.initState n κ c C :=
  AuthGMWSimState.ext rfl rfl
    (funext fun e => HComMulWordState.toHComMulState_init _ (edgeCorrupt C e)) rfl rfl rfl

/-- `AuthGMWSimWordState.init` satisfies `PairWF`. -/
theorem pairWF_init (n κ c : ℕ) (C : Finset (Fin n)) : PairWF (init n κ c C).hm :=
  fun e => HComMulWordState.wf_init _ (edgeCorrupt C e)

private theorem apply_ite_eq {P : Prop} [Decidable P] {α β : Type} (f : α → β)
    {a b : α} {a' b' : β} (ht : f a = a') (he : f b = b') :
    f (if P then a else b) = if P then a' else b' := by split_ifs <;> assumption

private theorem map_ite_eq {m : Type → Type} [Functor m] {α β : Type} (f : α → β)
    {P : Prop} [Decidable P] {t e : m α} {t' e' : m β} (ht : f <$> t = t') (he : f <$> e = e') :
    f <$> (if P then t else e) = if P then t' else e' := by split_ifs <;> assumption

private theorem match_wireOpAsAnd_eq {n : ℕ} {α β : Type} (g : α → β)
    (cmd : Option (AuthGMWWireOp n)) {d : α} {f : ℕ → ℕ → α} {d' : β} {f' : ℕ → ℕ → β}
    (hd : g d = d') (hf : ∀ w₁ w₂, g (f w₁ w₂) = f' w₁ w₂) :
    g (match wireOpAsAnd cmd with | some (w₁, w₂) => f w₁ w₂ | none => d) =
      match cmd with | some (.gate (.and w₁ w₂)) => f' w₁ w₂ | _ => d' := by
  rcases cmd with _ | (_ | (_ | _ | _ | ⟨w₁, w₂⟩)) <;> simp [wireOpAsAnd, hd, hf]

private theorem match_wireOpAsAnd_any_eq {n : ℕ} {α β : Type} (g : α → β)
    (cmd : Option (AuthGMWWireOp n)) {d : α} {f : α} {d' : β} {f' : β}
    (hd : g d = d') (hf : g f = f') :
    g (match wireOpAsAnd cmd with | some _ => f | none => d) =
      match cmd with | some (.gate (.and _ _)) => f' | _ => d' := by
  rcases cmd with _ | (_ | (_ | _ | _ | ⟨_, _⟩)) <;> simp [wireOpAsAnd, hd, hf]

private theorem sim_map_pure {n c : ℕ} (s : AuthGMWSimWordState n) :
    toSimState c <$> (pure s : ProbOracleComp (IdealNetSpec n) _) = pure (s.toSimState c) :=
  map_pure _ _

private theorem net_map_pure {n c : ℕ} (r : AuthGMWNetR) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> (pure (r, s) : ProbOracleComp (IdealNetSpec n) _) =
      pure (r, s.toSimState c) :=
  map_pure _ _

private theorem map_ack_lift {n c : ℕ}
    {pW : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    {pA : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n)} (h : toSimState c <$> pW = pA) :
    Prod.map id (toSimState c) <$> ((fun s' => (AuthGMWNetR.ack, s')) <$> pW) =
      (fun s' => (AuthGMWNetR.ack, s')) <$> pA := by
  rw [← h, Functor.map_map, Functor.map_map]; rfl

private theorem map_ack_ite {n c : ℕ} {P : Prop} [Decidable P] (s : AuthGMWSimWordState n)
    {pW : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    {pA : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n)} (h : toSimState c <$> pW = pA) :
    Prod.map id (toSimState c) <$>
        (if P then pure (AuthGMWNetR.ack, s) else (fun s' => (AuthGMWNetR.ack, s')) <$> pW) =
      if P then pure (AuthGMWNetR.ack, s.toSimState c)
      else (fun s' => (AuthGMWNetR.ack, s')) <$> pA :=
  map_ite_eq _ (net_map_pure .ack s) (map_ack_lift h)

private theorem map_pure_ite {n c : ℕ} {P : Prop} [Decidable P] (s : AuthGMWSimWordState n)
    {sW : AuthGMWSimWordState n} {pA : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n)}
    (h : pure (sW.toSimState c) = pA) :
    Prod.map id (toSimState c) <$>
        (pure (AuthGMWNetR.ack, if P then s else sW) : ProbOracleComp (IdealNetSpec n) _) =
      if P then pure (AuthGMWNetR.ack, s.toSimState c)
      else (fun s' => (AuthGMWNetR.ack, s')) <$> pA :=
  (net_map_pure .ack _).trans (apply_ite_eq (fun x : AuthGMWSimWordState n =>
    (pure (AuthGMWNetR.ack, x.toSimState c) : ProbOracleComp (IdealNetSpec n) _)) rfl
    (by rw [← h, map_pure]))

private theorem toHybridState_updParty_eq {n c : ℕ} (st : HybridState n) (i : Fin n)
    {p : PartyState n} {q : AuthGMWPartyState n} (hp : p.toPartyState c = q) :
    (st.updParty i p).toHybridState c = (st.toHybridState c).updParty i q := by
  refine AuthGMWHybridState.ext (funext fun j => ?_) rfl
  by_cases hj : j = i
  · subst hj; simpa [HybridState.toHybridState, HybridState.updParty, AuthGMWHybridState.updParty]
  · simp [HybridState.toHybridState, HybridState.updParty, AuthGMWHybridState.updParty, hj]

private theorem toHybridState_updShare {n c : ℕ} (st : HybridState n) (i : Fin n) (w : ℕ)
    (sh : Bool) :
    (st.updShare i w sh).toHybridState c = authGMWUpdShare (st.toHybridState c) i w sh :=
  toHybridState_updParty_eq st i (by
    apply AuthGMWPartyState.ext <;> first
      | rfl
      | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
      | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)

private theorem toHybridState_pub_updates {n c : ℕ} (st : HybridState n) (sk : AuthGMWSyncKey n)
    (b : Bool) (i : Fin n) (w : ℕ) (r : Fin n) :
    (st.updSyncCh sk b).toHybridState c = authGMWUpdSyncCh (st.toHybridState c) sk b ∧
    (st.updSyncResp sk b).toHybridState c = authGMWUpdSyncResp (st.toHybridState c) sk b ∧
    (st.updOpenReady i w r).toHybridState c = authGMWUpdOpenReady (st.toHybridState c) i w r :=
  ⟨AuthGMWHybridState.ext rfl
      (AuthGMWPubState.ext (ForMathlib.List.lookup_cons_eq_functionUpdate sk b _) rfl rfl),
   AuthGMWHybridState.ext rfl
      (AuthGMWPubState.ext rfl (ForMathlib.List.lookup_cons_eq_functionUpdate sk b _) rfl),
   AuthGMWHybridState.ext rfl
      (AuthGMWPubState.ext rfl rfl (ForMathlib.List.contains_cons_eq_functionUpdate _ _))⟩

private theorem toHybridState_setReady_abort {n c : ℕ} (C : Finset (Fin n)) (w : ℕ)
    (st : HybridState n) :
    (st.setReadyAll C w).toHybridState c = AuthGMWSim.setReadyAll C w (st.toHybridState c) ∧
    (st.setAbortAll C).toHybridState c = authGMWSetAbort C (st.toHybridState c) := by
  refine ⟨AuthGMWHybridState.ext (funext fun i => ?_) rfl, ?_⟩
  · dsimp only [HybridState.toHybridState, HybridState.setReadyAll, AuthGMWSim.setReadyAll]
    split_ifs
    · rfl
    · apply AuthGMWPartyState.ext <;>
        (first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)
  · dsimp only [HybridState.setAbortAll, authGMWSetAbort]; split_ifs
    · refine AuthGMWHybridState.ext (funext fun i => ?_) rfl
      dsimp only [HybridState.toHybridState]; split_ifs <;> rfl
    · rfl

private theorem wireCmdAt_cons_upd {n c w : ℕ} {op : AuthGMWWireOp n} (hop : op.inBounds c = true)
    (p : PartyState n) (st' : List ℕ) (sh' la' : List (ℕ × Bool)) :
    PartyState.wireCmdAt c { p with wire := { p.wire with
      wireCmd := (w, op) :: p.wire.wireCmd, started := st', share := sh', locAnd := la' } } =
      Function.update (p.wireCmdAt c) w (some op) := by
  funext w'; dsimp only [PartyState.wireCmdAt]
  by_cases hw : w' = w
  · subst hw; simp [List.lookup_cons_self, hop]
  · simp only [List.lookup_cons_eq_ite, hw, ↓reduceIte, Function.update_of_ne hw]; rfl

private theorem syncSlot_local_eq {n c : ℕ} (p : PartyState n) (w : ℕ) (v : Fin n)
    (k : AuthGMWSyncKind) :
    syncSlotReady c p w k = authGMWSyncSlotReady (p.toPartyState c) w k ∧
    syncLocalBit p w v k = authGMWSyncLocalBit (p.toPartyState c) w v k :=
  ⟨by cases k with
      | share => rfl
      | locAnd | cross | sacMask _ =>
        dsimp only [syncSlotReady, authGMWSyncSlotReady, PartyState.toPartyState]
        rcases p.wireCmdAt c w with _ | (_ | (_ | _ | _ | _)) <;> simp [wireOpAsAnd],
   by cases k <;> rfl⟩

/-! ### Shadow `MultiHComWordState` and `HComMulWordState` commutation -/

private theorem mhReplyWord_eq {n : ℕ} (mh : MultiHComWordState) (i : Fin n)
    (x : MultiHComInput n) :
    mhReplyWord mh i x = AuthGMWSim.mhReply (mh.toMultiHComState n) i x :=
  congrArg Prod.fst (mh.stepInput_toMultiHComState i x)

private theorem toMultiHComState_mhCommitWord {n : ℕ} (mh : MultiHComWordState) (i : Fin n)
    (id : ℕ) (b : Bool) :
    (mhCommitWord mh i id b).toMultiHComState n =
      AuthGMWSim.mhCommit (mh.toMultiHComState n) i id b :=
  congrArg Prod.snd (mh.stepInput_toMultiHComState i (.commit id b))

private theorem toMultiHComState_mhSetOpenedWord {n : ℕ} (mh : MultiHComWordState) (i : Fin n)
    (ids : List ℕ) (v : Bool) :
    (mhSetOpenedWord mh i ids v).toMultiHComState n =
      AuthGMWSim.mhSetOpened (mh.toMultiHComState n) i ids v := by
  refine MultiHComState.ext (Function.eq_update_iff.mpr ⟨?_, fun j hj => ?_⟩) <;>
    refine MultiHComBank.ext rfl rfl rfl (funext fun ids' => ?_) rfl rfl
  · simp [mhSetOpenedWord, MultiHComWordState.toMultiHComState, List.lookup_cons_eq_ite,
      Function.update_apply]
  · simp [mhSetOpenedWord, MultiHComWordState.toMultiHComState, List.lookup_cons_eq_ite,
      Fin.val_inj, hj]

private theorem toMultiHComState_mhCommitCrossAllWord {n : ℕ} (κ w : ℕ) (i : Fin n)
    (cross : Fin n → Bool) (mh : MultiHComWordState) :
    (mhCommitCrossAllWord κ w i cross mh).toMultiHComState n =
      AuthGMWSim.mhCommitCrossAll κ w i cross (mh.toMultiHComState n) := by
  have haux : ∀ (l : List (Fin n)) (acc : MultiHComWordState),
      (l.foldl (fun a j =>
          if i ≠ j then mhCommitWord a i (mpGMWMultiSlot n κ w (.cross j)) (cross j) else a)
        acc).toMultiHComState n =
      l.foldl (fun a j =>
          if i ≠ j then AuthGMWSim.mhCommit a i (mpGMWMultiSlot n κ w (.cross j)) (cross j) else a)
        (acc.toMultiHComState n) := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons j rest ih =>
      intro acc; simp only [List.foldl_cons]; split_ifs
      · rw [ih, toMultiHComState_mhCommitWord]
      · exact ih acc
  exact haux (List.finRange n) mh

private theorem toHComMulState_hmStepWord (role : Fin 2) (x : HComMulInput)
    (s : HComMulWordState) :
    (hmStepWord role x s).toHComMulState = AuthGMWSim.hmStep role x s.toHComMulState :=
  congrArg Prod.snd (HComMulWordState.stepInput_toHComMulState role x s)

private theorem toHComMulState_hmSetOpenedWord (s : HComMulWordState) (role : Fin 2)
    (ids : List ℕ) (v : Bool) :
    (hmSetOpenedWord s role ids v).toHComMulState =
      AuthGMWSim.hmSetOpened s.toHComMulState role ids v := by
  dsimp only [hmSetOpenedWord, AuthGMWSim.hmSetOpened, HComMulWordState.toHComMulState]
  congr 1; rw [HComAndWordState.toHComAndState_setBankOpened]

private theorem toHComMulState_hmSimProveAndWord (role : Fin 2) (idA idB idD : ℕ)
    (s : HComMulWordState) :
    (hmSimProveAndWord role idA idB idD s).toHComMulState =
      AuthGMWSim.hmSimProveAnd role idA idB idD s.toHComMulState := by
  have hidle : ∀ st : AndSlotState, andSlotIsIdle st = decide (st = .idle) := fun st => by
    cases st <;> simp [andSlotIsIdle]
  have hAndEq : ∀ {X Y : HComAndState}, X.hcom = Y.hcom → X.andSlots = Y.andSlots → X = Y := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl rfl; rfl
  rcases (by omega : role = 0 ∨ role = 1) with rfl | rfl
  all_goals
    dsimp only [hmSimProveAndWord, AuthGMWSim.hmSimProveAnd]
    simp only [HComMulWordState.toHComMulState, HComAndWordState.toHComAndState_andSlots, hidle,
      decide_eq_true_eq, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    split_ifs
    · dsimp only [HComAndState.setAnd]; congr 1
      refine hAndEq (by simp only [HComAndWordState.toHComAndState_hcom]) (funext fun k =>
        funext fun d => ?_)
      rw [HComAndWordState.toHComAndState_andSlots]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> by_cases hd : d = idD <;>
        simp [Function.update, HComAndWordState.toHComAndState_andSlots,
          List.lookup_cons_eq_ite, hd]
    · rfl

private theorem pairReplyWord_eq {n : ℕ} (hm : PairMapWord n) {i j : Fin n} (hne : i ≠ j)
    (x : HComMulInput) :
    pairReplyWord hm i j x = AuthGMWSim.pairReply (toPairMap hm) i j hne x := by
  dsimp only [pairReplyWord, findPair?, AuthGMWSim.pairReply, toPairMap]; rw [dite_eq_left hne]
  exact congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState (pairRoleOf i j) x _)

private theorem pairMulShareWord_eq {n : ℕ} (hm : PairMapWord n) {i j : Fin n} (hne : i ≠ j)
    (mId : ℕ) :
    pairMulShareWord hm i j mId = AuthGMWSim.pairMulShare (toPairMap hm) i j hne mId := by
  dsimp only [pairMulShareWord, findPair?, AuthGMWSim.pairMulShare, toPairMap]
  rw [dite_eq_left hne]; rfl

private theorem toPairMap_update {n : ℕ} (hm : PairMapWord n) (e : Fin (pairCount n))
    (st : HComMulWordState) :
    toPairMap (Function.update hm e st) = Function.update (toPairMap hm) e st.toHComMulState :=
  Function.comp_update HComMulWordState.toHComMulState hm e st

private theorem toPairMap_updPairWord {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    {gW : Fin 2 → HComMulWordState → HComMulWordState} {gA : Fin 2 → HComMulState → HComMulState}
    (hg : ∀ role s, (gW role s).toHComMulState = gA role s.toHComMulState) (hm : PairMapWord n) :
    toPairMap (updPairWord i j gW hm) = AuthGMWSim.updPair i j hne gA (toPairMap hm) := by
  dsimp only [updPairWord, findPair?, AuthGMWSim.updPair]
  rw [dite_eq_left hne, toPairMap_update, hg]; rfl

private theorem toPairMap_applyPairPeersWord {n : ℕ} (i : Fin n)
    {gW : Fin 2 → Fin n → HComMulWordState → HComMulWordState}
    {gA : Fin 2 → Fin n → HComMulState → HComMulState}
    (hg : ∀ role peer s, (gW role peer s).toHComMulState = gA role peer s.toHComMulState)
    (hm : PairMapWord n) :
    toPairMap (applyPairPeersWord i gW hm) = AuthGMWSim.applyPairPeers i gA (toPairMap hm) := by
  funext e; dsimp only [toPairMap, applyPairPeersWord, AuthGMWSim.applyPairPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => rfl
  | some role => exact hg role _ (hm e)

/-! ### Pure collectors, readiness predicates, and corrupt-error commutation -/

private theorem foldl_peers_eq {n : ℕ} {α : Type} (i : Fin n) (fW : α → Fin n → α)
    (fA : α → (j : Fin n) → i ≠ j → α) (hf : ∀ a j (h : i ≠ j), fW a j = fA a j h) (init : α) :
    (List.finRange n).foldl (fun a j => if i ≠ j then fW a j else a) init =
      (List.finRange n).foldl (fun a j => if h : i ≠ j then fA a j h else a) init := by
  have haux : ∀ (l : List (Fin n)) (acc : α),
      l.foldl (fun a j => if i ≠ j then fW a j else a) acc =
        l.foldl (fun a j => if h : i ≠ j then fA a j h else a) acc := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons j rest ih =>
      intro acc; simp only [List.foldl_cons]
      by_cases h : i ≠ j
      · rw [ite_eq_left h, dite_eq_left h, hf acc j h]; exact ih _
      · rw [ite_eq_right h, dite_eq_right h]; exact ih _
  exact haux (List.finRange n) init

private theorem foldOptXorPeersWord_eq {n : ℕ} (i : Fin n) (fW : Fin n → Option Bool)
    (fA : (j : Fin n) → i ≠ j → Option Bool) (hf : ∀ j (h : i ≠ j), fW j = fA j h) :
    foldOptXorPeersWord i fW = AuthGMWSim.foldOptXorPeers i fA :=
  foldl_peers_eq i _ _ (fun acc j h => by rw [hf j h]; cases acc <;> cases fA j h <;> rfl) _

private theorem allPeersWord_eq {n : ℕ} (i : Fin n) (pW : Fin n → Bool)
    (pA : (j : Fin n) → i ≠ j → Bool) (hp : ∀ j (h : i ≠ j), pW j = pA j h) :
    allPeersWord i pW = AuthGMWSim.allPeers i pA :=
  foldl_peers_eq i _ _ (fun _ j h => by rw [hp j h]) true

private theorem collectPeerMHOpenWord_eq {n : ℕ} (mh : MultiHComWordState) (i : Fin n)
    (ids : List ℕ) :
    collectPeerMHOpenWord mh i ids = AuthGMWSim.collectPeerMHOpen (mh.toMultiHComState n) i ids :=
  foldOptXorPeersWord_eq i _ _ fun j _ => by rw [mhReplyWord_eq]

private theorem collectPeerMulWord_eq {n : ℕ} (hm : PairMapWord n) (i : Fin n) (mId : ℕ) :
    collectPeerMulWord hm i mId = AuthGMWSim.collectPeerMul (toPairMap hm) i mId :=
  foldOptXorPeersWord_eq i _ _ fun j h => by rw [pairReplyWord_eq hm h]

private theorem collectPeerMulPairXor_cross_eq {n : ℕ} (hm : PairMapWord n) (i : Fin n)
    (m1 m2 : ℕ) :
    collectPeerMulPairXorWord hm i m1 m2 = AuthGMWSim.collectPeerMulPairXor (toPairMap hm) i m1 m2 ∧
    collectPeerCrossWord hm i m1 m2 = AuthGMWSim.collectPeerCross (toPairMap hm) i m1 m2 :=
  ⟨foldOptXorPeersWord_eq i _ _ fun j h => by
      rw [pairReplyWord_eq hm h, pairReplyWord_eq hm h]
      cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m1)) <;>
        cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m2)) <;>
        rfl,
   foldl_peers_eq i _ _ (fun _ j h => by
      rw [pairReplyWord_eq hm h, pairReplyWord_eq hm h]
      cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m1)) <;>
        cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m2)) <;>
        rfl) (true, fun _ => false)⟩

private theorem collectPeerOpenWord_eq {n : ℕ} (κ w : ℕ) (hm : PairMapWord n) (r : Fin n) :
    collectPeerOpenWord κ w hm r = AuthGMWSim.collectPeerOpen κ w (toPairMap hm) r :=
  foldOptXorPeersWord_eq r _ _ fun j h => by
    dsimp only; rw [pairReplyWord_eq hm h, pairReplyWord_eq hm h]
    cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) r j h _) <;>
      cases authGMWExtractPairOpened _ (AuthGMWSim.pairReply (toPairMap hm) r j h _) <;> rfl

private theorem sacCoinOkWord_eq {n c : ℕ} (κ w t : ℕ) (i : Fin n) (p : PartyState n)
    (mh : MultiHComWordState) :
    sacCommitCoinOkWord κ w t i p mh =
      AuthGMWSim.sacCommitCoinOk κ w t i (p.toPartyState c) (mh.toMultiHComState n) ∧
    sacOpenCoinOkWord κ w t i mh = AuthGMWSim.sacOpenCoinOk κ w t i (mh.toMultiHComState n) :=
  ⟨allPeersWord_eq i _ _ fun j _ => by simp only [mhReplyWord_eq]; rfl,
   allPeersWord_eq i _ _ fun j _ => by dsimp only; rw [mhReplyWord_eq]⟩

private theorem canFinalizeWord_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (st : HybridState n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) :
    canFinalizeWord κ c C st mh hm w op =
      AuthGMWSim.canFinalizePure κ c C (st.toHybridState c) (mh.toMultiHComState n)
        (toPairMap hm) w op := by
  have hsac : ∀ p : PartyState n,
      (if (wireOpAsAnd (some op)).isSome then allSacVerified κ p w else true) =
        (match op with
          | .gate (.and _ _) => authGMWAllSacVerified κ (p.toPartyState c) w
          | _ => true) := fun _ => by rcases op with _ | (_ | _ | _ | _) <;> rfl
  have hchk : ∀ {i j : Fin n} (hne : i ≠ j) (p : PartyState n), checkPeerWireWord κ i j p mh hm w op
      = AuthGMWSim.checkPeerWirePure κ i j hne (p.toPartyState c) (mh.toMultiHComState n)
        (toPairMap hm) w op := fun hne p => by
    dsimp only [checkPeerWireWord, AuthGMWSim.checkPeerWirePure]
    rcases op with _ | (_ | _ | _ | _) <;>
      simp only [wireOpAsInput, wireOpAsAnd, mhReplyWord_eq, pairReplyWord_eq hm hne] <;> rfl
  have hp : ∀ i (p : PartyState n), partyCanFinalizeWord κ c C i p mh hm w op =
      AuthGMWSim.partyCanFinalizePure κ c C i (p.toPartyState c) (mh.toMultiHComState n)
        (toPairMap hm) w op := fun i p => by
    dsimp only [partyCanFinalizeWord, AuthGMWSim.partyCanFinalizePure]
    rw [hsac p, allPeersWord_eq i _ _ fun j h => hchk h p]; rfl
  dsimp only [canFinalizeWord, AuthGMWSim.canFinalizePure]; simp only [hp]; rfl

private theorem syncReadyWord_eq {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.verifier ≠ sk.sender) (ch z : Bool) (mh : MultiHComWordState) (hm : PairMapWord n) :
    syncChalReadyWord κ sk mh hm =
      AuthGMWSim.syncChalReady κ sk hne (mh.toMultiHComState n) (toPairMap hm) ∧
    syncVerReadyWord κ sk ch z mh hm =
      AuthGMWSim.syncVerReady κ sk hne ch z (mh.toMultiHComState n) (toPairMap hm) :=
  ⟨by simp only [syncChalReadyWord, AuthGMWSim.syncChalReady, mhReplyWord_eq,
      pairReplyWord_eq hm hne],
   by simp only [syncVerReadyWord, AuthGMWSim.syncVerReady, mhReplyWord_eq,
      pairReplyWord_eq hm hne]⟩

private theorem pivotSacVValWord_eq {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w w₁ w₂ t : ℕ) (e d : Bool) :
    pivotSacVValWord κ C h₀ mh hm w w₁ w₂ t e d =
      AuthGMWSim.pivotSacVVal κ C h₀ (mh.toMultiHComState n) (toPairMap hm) w w₁ w₂ t e d := by
  have hcr : ∀ (x y : Fin n → Bool) m1 m2 k, corruptExpectedCrossWord C x y hm m1 m2 k =
      AuthGMWSim.corruptExpectedCross C x y (toPairMap hm) m1 m2 k := fun x y m1 m2 k => by
    funext j; dsimp only [corruptExpectedCrossWord, AuthGMWSim.corruptExpectedCross]
    by_cases h : k ≠ j
    · rw [ite_eq_left h, dite_eq_left h, pairMulShareWord_eq hm h, pairMulShareWord_eq hm h]
    · rw [ite_eq_right h, dite_eq_right h]
  simp only [pivotSacVValWord, AuthGMWSim.pivotSacVVal, sacDeltaCWord, sacDeltaZWord,
    AuthGMWSim.sacDeltaC, AuthGMWSim.sacDeltaZ, corruptMulDeltaWord, AuthGMWSim.corruptMulDelta,
    hcr]; rfl

private theorem corruptWireVoteWord_eq {n : ℕ} (κ : ℕ) (h₀ j : Fin n) (mh : MultiHComWordState)
    (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) :
    corruptWireVoteWord κ h₀ j mh hm w op =
      AuthGMWSim.corruptWireVote κ h₀ j (mh.toMultiHComState n) (toPairMap hm) w op := by
  cases op with
  | gate _ => rfl
  | input owner =>
    dsimp only [corruptWireVoteWord, AuthGMWSim.corruptWireVote, extractCorruptInputWord,
      AuthGMWSim.extractCorruptInput]
    by_cases hne : owner ≠ h₀
    · simp only [dite_eq_left hne, pairMulShareWord_eq hm hne]; rfl
    · simp only [dite_eq_right hne, pairMulShareWord, findPair?]; rfl

/-! ### Simulated pairwise `HComMulWordState` backdoor: law equivalence and `PairWF` -/

private theorem wf_hmSetOpenedWord {s : HComMulWordState} (hwf : s.WF) (role : Fin 2)
    (ids : List ℕ) (v : Bool) : (hmSetOpenedWord s role ids v).WF := by
  intro mId sp j h1 h2; refine hwf mId sp j h1 ?_
  rcases (by omega : role = 0 ∨ role = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simpa [hmSetOpenedWord, HComAndWordState.setBankOpened, HCom2WordState.setBankOpened,
      HCom2WordState.setBank, HCom2WordState.bank] using h2

private theorem pairWF_updPairWord {n : ℕ} {hm : PairMapWord n} (hwf : PairWF hm) (i j : Fin n)
    {g : Fin 2 → HComMulWordState → HComMulWordState}
    (hg : ∀ role s, s.WF → (g role s).WF) : PairWF (updPairWord i j g hm) := by
  intro e; dsimp only [updPairWord]
  cases hfp : findPair? i j with
  | none => exact hwf e
  | some e₀ =>
    dsimp only; by_cases he : e = e₀
    · subst he; rw [Function.update_self]; exact hg _ _ (hwf e)
    · rw [Function.update_of_ne he]; exact hwf e

private theorem pairWF_applyPairPeersWord {n : ℕ} {hm : PairMapWord n} (hwf : PairWF hm)
    (i : Fin n) {g : Fin 2 → Fin n → HComMulWordState → HComMulWordState}
    (hg : ∀ role peer s, s.WF → (g role peer s).WF) : PairWF (applyPairPeersWord i g hm) := by
  intro e; dsimp only [applyPairPeersWord]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact hwf e
  | some role => exact hg role _ _ (hwf e)

private theorem wf_simPairRoutedWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor) {s : HComMulWordState} (hwf : s.WF)
    {res : RoutedNetR HComMulOutput HComMulBackR × HComMulWordState}
    (hres : res ∈ (simPairRoutedWord κ C e subQ s).eval.support) : res.2.WF := by
  have hcm : ∀ coin mId cs, (simPairComputeMulWith κ C e coin mId cs s).WF := fun coin mId cs => by
    dsimp only [simPairComputeMulWith]
    repeat' (first | exact hwf | split)
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [simPairRoutedWord] at hres
    split_ifs at hres
    · cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none =>
        rw [hpi] at hres
        dsimp only at hres
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        exact hres ▸ hwf
      | some role =>
        rw [hpi] at hres
        dsimp only at hres
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
        exact hres ▸ HComMulWordState.wf_stepInput s hwf role x
    · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      exact hres ▸ hwf
  · dsimp only [simPairRoutedWord] at hres
    rw [ProbComp.eval_bind] at hres
    obtain ⟨r, hr, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hres
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
    subst heq
    cases bq with
    | computeMul mId cs =>
      dsimp only [simPairBackdoorWord] at hr
      split_ifs at hr
      · rw [ProbComp.eval_bind] at hr
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv
        exact hv ▸ hcm v mId cs
      · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        exact hr ▸ hcm false mId cs
    | _ =>
      dsimp only [simPairBackdoorWord] at hr
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      exact hr ▸ HComMulWordState.wf_stepBackdoorWith s hwf false _

private theorem eval_simPairBackdoorWord_computeMul_eq {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (mId : ℕ) (cs : Bool) (s : HComMulWordState) :
    (simPairBackdoorWord κ C e (.computeMul mId cs) s).eval =
      unifBool.eval.bind fun v => PMF.pure (.ack, simPairComputeMulWith κ C e v mId cs s) := by
  dsimp only [simPairBackdoorWord]
  by_cases h : (!s.corrupt0 && !s.corrupt1 && !(isPivot C (pair0 e) && isPad1MulId κ mId)) = true
  · simp only [h, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  · have hf : (!s.corrupt0 && !s.corrupt1 && !(isPivot C (pair0 e) && isPad1MulId κ mId)) = false :=
      Bool.eq_false_iff.mpr h
    have hirrel : ∀ v, simPairComputeMulWith κ C e v mId cs s =
        simPairComputeMulWith κ C e false mId cs s := fun v => by
      dsimp only [simPairComputeMulWith]
      rcases hc : (!s.corrupt0 && !s.corrupt1) <;>
        rcases hp : (isPivot C (pair0 e) && isPad1MulId κ mId) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, hirrel, PMF.bind_const]

private theorem eval_simPairBackdoorWord_computeMul {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (mId : ℕ) (cs : Bool) (s : HComMulWordState) :
    (simPairBackdoorWord κ C e (.computeMul mId cs) s).eval.map
        (Prod.map id HComMulWordState.toHComMulState) =
      (AuthGMWSim.simPairBackdoor κ C e (.computeMul mId cs) s.toHComMulState).eval := by
  rw [eval_simPairBackdoorWord_computeMul_eq, PMF.map_bind]
  dsimp only [simPairComputeMulWith, AuthGMWSim.simPairBackdoor]
  rw [HComMulWordState.toHComMulState_cap, HComMulWordState.toHComMulState_canComputeMul]
  have hr0 : (s.toHComMulState.mulSlots mId).req 0 = s.req0.lookup mId := rfl
  have hr1 : (s.toHComMulState.mulSlots mId).req 1 = s.req1.lookup mId := rfl
  have hsh : (s.toHComMulState.mulSlots mId).shares = s.flags.shares.lookup mId := rfl
  simp only [hr0, hr1, hsh, HComMulWordState.toHComMulState_bank_bits, HCom2WordState.bank,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  by_cases hcap : mId < s.cap
  · by_cases hok : ((s.flags.shares.lookup mId).isNone && s.canComputeMul mId) = true
    · simp only [hcap, decide_true, Bool.true_and, hok, ↓reduceIte]
      cases s.req0.lookup mId <;> cases s.req1.lookup mId <;>
        try solve | simp [ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
      rename_i sp0 sp1
      by_cases hsp : sp0 = sp1
      · subst hsp; simp only [↓reduceIte]
        cases s.hcomAnd.hcom.bank0.bits.lookup sp0.idA <;>
          cases s.hcomAnd.hcom.bank1.bits.lookup sp0.idB <;>
          try solve | simp [ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
        rename_i a b
        by_cases hempty : s.corruptSet = ∅
        · have hc := (HComMulWordState.corruptSet_eq_empty_iff s).mp hempty
          have he' : s.toHComMulState.corrupt = ∅ := hempty
          by_cases hpad : (isPivot C (pair0 e) && isPad1MulId κ mId) = true
          · simp only [he', hc, hpad, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply,
              id_eq, HComMulWordState.toHComMulState_addShares, PMF.bind_const]; rfl
          · simp only [he', hc, hpad, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
              ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq,
              HComMulWordState.toHComMulState_addShares]; rfl
        · have hc : (!s.corrupt0 && !s.corrupt1) = false :=
            Bool.eq_false_iff.mpr (mt (HComMulWordState.corruptSet_eq_empty_iff s).mpr hempty)
          have he' : s.toHComMulState.corrupt ≠ ∅ := hempty
          have hcm : (if s.corrupt0 = true then (cs, cs ^^ (a && b))
              else (cs ^^ (a && b), cs)) = s.toHComMulState.corruptMulShares a b cs := by
            simp only [HComMulState.corruptMulShares, HComMulWordState.toHComMulState,
              HComMulWordState.mem_corruptSet_zero]
          simp only [he', hc, Bool.false_eq_true, ↓reduceIte, hcm, ProbComp.eval_pure, PMF.pure_map,
            Prod.map_apply, id_eq, HComMulWordState.toHComMulState_addShares, PMF.bind_const]; rfl
      · simp [hsp, ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
    · simp only [hcap, decide_true, Bool.true_and, hok, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]; rfl
  · simp only [hcap, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]; rfl

private theorem eval_simPairRoutedWord_toHComMulState {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (s : HComMulWordState) (hwf : s.WF) :
    (simPairRoutedWord κ C e subQ s).eval.map (Prod.map id HComMulWordState.toHComMulState) =
      (AuthGMWSim.simPairRouted κ C e subQ s.toHComMulState).eval := by
  have hbk : ∀ bq, (simPairBackdoorWord κ C e bq s).eval.map
      (Prod.map id HComMulWordState.toHComMulState) =
      (AuthGMWSim.simPairBackdoor κ C e bq s.toHComMulState).eval := fun bq => by
    cases bq with
    | computeMul mId cs => exact eval_simPairBackdoorWord_computeMul κ C e mId cs s
    | hcomAnd q => exact HComMulWordState.eval_stepBackdoor_toHComMulState (.hcomAnd q) s hwf
    | queryMul mId => exact HComMulWordState.eval_stepBackdoor_toHComMulState (.queryMul mId) s hwf
    | commitMulOut mId j =>
      exact HComMulWordState.eval_stepBackdoor_toHComMulState (.commitMulOut mId j) s hwf
    | deliverMul mId j =>
      exact HComMulWordState.eval_stepBackdoor_toHComMulState (.deliverMul mId j) s hwf
    | abortMul mId j =>
      exact HComMulWordState.eval_stepBackdoor_toHComMulState (.abortMul mId j) s hwf
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [simPairRoutedWord, AuthGMWSim.simPairRouted]; split_ifs
    · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none => simp [ProbComp.eval_pure, PMF.pure_map]
      | some role =>
        simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
        have h := HComMulWordState.stepInput_toHComMulState role x s
        exact congrArg PMF.pure (Prod.ext (congrArg Sum.inl (Prod.ext_iff.mp h).1)
          (Prod.ext_iff.mp h).2)
    · simp [ProbComp.eval_pure, PMF.pure_map]
  · dsimp only [simPairRoutedWord, AuthGMWSim.simPairRouted]
    rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, ← hbk bq, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => by simp [ProbComp.eval_pure, PMF.pure_map])

/-! ### `PairWF` preservation across outer-network handlers -/

private theorem allOut_ack_lift {n : ℕ}
    {p : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (h : AllOut (fun s' : AuthGMWSimWordState n => PairWF s'.hm) p) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      ((fun s' => (AuthGMWNetR.ack, s')) <$> p) := by
  intro y hy; supp_cases hy; exact h _ ‹_›

private theorem allOut_ack_ite {n : ℕ} {P : Prop} [Decidable P] {s : AuthGMWSimWordState n}
    {p : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)} (hwf : PairWF s.hm)
    (h : AllOut (fun s' : AuthGMWSimWordState n => PairWF s'.hm) p) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (if P then pure (.ack, s) else (fun s' => (.ack, s')) <$> p) := by
  split_ifs
  · intro y hy; exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ hwf
  · exact allOut_ack_lift h

private theorem allOut_pure_ite {n : ℕ} {P : Prop} [Decidable P] {s s' : AuthGMWSimWordState n}
    (hwf : PairWF s.hm) (hf : PairWF s'.hm) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (pure (.ack, if P then s else s') : ProbOracleComp (IdealNetSpec n) _) := by
  intro y hy; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; split_ifs <;> assumption

private theorem pairWF_wire_bodies {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w : ℕ)
    (op : AuthGMWWireOp n) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    PairWF (simInitZeroWord C i s).hm ∧ PairWF (simStartWireBodyWord κ i w op s).hm ∧
    PairWF (simFinishInputWord κ c i w s).hm ∧ PairWF (simFinishAndWord κ c i w s).hm := by
  have hst : ∀ (role : Fin 2) (x : HComMulInput) (h : HComMulWordState), h.WF →
      (hmStepWord role x h).WF := fun role x h hh => HComMulWordState.wf_stepInput h hh role x
  have hpa : ∀ {h : HComMulWordState} (role : Fin 2) a b d, h.WF →
      (hmSimProveAndWord role a b d h).WF := fun _ _ _ _ hh => by
    dsimp only [hmSimProveAndWord]; split_ifs <;> exact hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [simInitZeroWord]; split_ifs <;>
      (first | exact hwf | exact pairWF_applyPairPeersWord hwf i fun role _ => hst role _)
  · dsimp only [simStartWireBodyWord]
    cases wireOpAsInput (some op) with
    | some owner =>
      dsimp only; split_ifs
      · exact pairWF_applyPairPeersWord hwf i fun role _ => hst role _
      · exact pairWF_updPairWord hwf i owner fun role => hst role _
      · exact hwf
    | none =>
      cases wireOpAsAnd (some op) with
      | some _ =>
        exact pairWF_applyPairPeersWord hwf i fun role _ _ hh =>
          hst role _ _ (hst role _ _ (hpa role _ _ _ (hst role _ _ hh)))
      | none => exact pairWF_applyPairPeersWord hwf i fun role _ => hst role _
  · dsimp only [simFinishInputWord]
    repeat'
      first
      | exact hwf
      | exact pairWF_applyPairPeersWord hwf i fun role _ => hst role _
      | exact pairWF_updPairWord (pairWF_applyPairPeersWord hwf i fun role _ => hst role _) i _
          fun role _ hh => wf_hmSetOpenedWord hh role _ _
      | split
  · dsimp only [simFinishAndWord]
    repeat'
      first
      | exact hwf
      | exact pairWF_applyPairPeersWord (pairWF_applyPairPeersWord hwf i fun role _ _ hh =>
          wf_hmSetOpenedWord (hst role _ _ hh) role _ _) i fun role _ => hst role _
      | split

private theorem allOut_simNetWord_pairWF_sac {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w t : ℕ) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun s' => PairWF s'.hm) (simSacStartWord κ c C i w t s) ∧
    PairWF (simSacFinishProdWord κ c i w t s).hm ∧
    AllOut (fun s' => PairWF s'.hm) (simSacCommitCoinWord κ c C i w t s) ∧
    AllOut (fun s' => PairWF s'.hm) (simSacOpenCoinWord κ c C i w t s) ∧
    AllOut (fun s' => PairWF s'.hm) (simSacOpenDWord κ c C i w t s) ∧
    PairWF (simSacOpenVWord κ c C i w t s).hm ∧ PairWF (simSacVerifyWord κ c C i w t s).hm := by
  have hst : ∀ (role : Fin 2) (x : HComMulInput) (h : HComMulWordState), h.WF →
      (hmStepWord role x h).WF := fun role x h hh => HComMulWordState.wf_stepInput h hh role x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    dsimp only [simSacStartWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      first
      | exact hwf
      | exact pairWF_applyPairPeersWord hwf i fun role _ _ hh =>
          hst role _ _ (hst role _ _ (hst role _ _ hh))
  · dsimp only [simSacFinishProdWord]
    repeat' (first | exact hwf | split)
  · intro y hy
    dsimp only [simSacCommitCoinWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      exact hwf
  · intro y hy
    dsimp only [simSacOpenCoinWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      exact hwf
  · intro y hy
    dsimp only [simSacOpenDWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      exact hwf
  · dsimp only [simSacOpenVWord]
    repeat' (first | exact hwf | split)
  · dsimp only [simSacVerifyWord]
    repeat' (first | exact hwf | split)

private theorem allOut_simNetWord_pairWF_sync {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (simSyncCommitMaskWord κ c C sk s) ∧
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (simSyncChallengeWord κ c C sk b s) ∧
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (simSyncRespondWord κ c C sk b s) ∧ PairWF (simSyncVerifyWord κ c C sk s).hm := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    dsimp only [simSyncCommitMaskWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      first
      | exact hwf
      | exact pairWF_updPairWord hwf sk.sender sk.verifier fun role h hh =>
          HComMulWordState.wf_stepInput h hh role _
  · intro y hy
    dsimp only [simSyncChallengeWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      exact hwf
  · intro y hy
    dsimp only [simSyncRespondWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      first
      | exact hwf
      | exact pairWF_updPairWord hwf sk.sender sk.verifier fun role _ hh =>
          wf_hmSetOpenedWord hh role _ _
  · dsimp only [simSyncVerifyWord]
    repeat' (first | exact hwf | split)

private theorem allOut_simNetWord_pairWF_open {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (op : AuthGMWWireOp n) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun s' => PairWF s'.hm) (simFinalizeWireWord κ c C w op s) ∧
    AllOut (fun s' => PairWF s'.hm) (simStartOpenWord κ c C i w r s) ∧
    AllOut (fun s' => PairWF s'.hm) (simSendOpenWord κ c C i w r s) ∧
    AllOut (fun s' => PairWF s'.hm) (simFinalizeOpenWord κ c C w r s) ∧
    AllOut (fun s' => PairWF s'.hm) (simAbortWord C s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    dsimp only [simFinalizeWireWord] at hy
    split at hy <;> (try split at hy) <;> (supp_cases hy; exact hwf)
  · intro y hy
    dsimp only [simStartOpenWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy <;> (try dsimp only [hmStepWord]) <;> first
        | exact hwf
        | exact pairWF_applyPairPeersWord hwf i fun role _ h hh =>
            HComMulWordState.wf_stepInput h hh role _
        | exact pairWF_updPairWord hwf i r fun role h hh =>
            HComMulWordState.wf_stepInput h hh role _
  · intro y hy
    dsimp only [simSendOpenWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      first
      | exact hwf
      | exact pairWF_updPairWord hwf i r fun role _ hh => wf_hmSetOpenedWord hh role _ _
  · intro y hy
    dsimp only [simFinalizeOpenWord] at hy
    split at hy <;> (try split at hy) <;> (try split at hy) <;> (supp_cases hy; exact hwf)
  · intro y hy
    dsimp only [simAbortWord] at hy
    split at hy <;> (try split at hy) <;> (supp_cases hy; exact hwf)

private theorem allOut_simNetWord_pairWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (simNetWord κ c C q s) := by
  cases q with
  | initZero i =>
    intro y hy
    exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸
      (pairWF_wire_bodies κ c C i 0 (.input i) hwf).1
  | startWire i w op =>
    refine allOut_ack_lift fun y hy => ?_
    dsimp only [simStartWireWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      (try split_ifs) <;> first
        | exact hwf
        | exact (pairWF_wire_bodies κ c C i w op hwf).2.1
  | finishInputShare i w =>
    exact allOut_pure_ite hwf (pairWF_wire_bodies κ c C i w (.input i) hwf).2.2.1
  | finishAndShare i w =>
    exact allOut_pure_ite hwf (pairWF_wire_bodies κ c C i w (.input i) hwf).2.2.2
  | sacStart i w t => exact allOut_ack_ite hwf (allOut_simNetWord_pairWF_sac κ c C i w t hwf).1
  | sacFinishProd i w t =>
    exact allOut_pure_ite hwf (allOut_simNetWord_pairWF_sac κ c C i w t hwf).2.1
  | sacCommitCoin i w t =>
    exact allOut_ack_ite hwf (allOut_simNetWord_pairWF_sac κ c C i w t hwf).2.2.1
  | sacOpenCoin i w t =>
    exact allOut_ack_ite hwf (allOut_simNetWord_pairWF_sac κ c C i w t hwf).2.2.2.1
  | sacOpenD i w t =>
    exact allOut_ack_ite hwf (allOut_simNetWord_pairWF_sac κ c C i w t hwf).2.2.2.2.1
  | sacOpenV i w t =>
    exact allOut_pure_ite hwf (allOut_simNetWord_pairWF_sac κ c C i w t hwf).2.2.2.2.2.1
  | sacVerify i w t =>
    exact allOut_pure_ite hwf (allOut_simNetWord_pairWF_sac κ c C i w t hwf).2.2.2.2.2.2
  | syncCommitMask sk => exact (allOut_simNetWord_pairWF_sync κ c C sk false hwf).1
  | syncChallenge sk b => exact (allOut_simNetWord_pairWF_sync κ c C sk b hwf).2.1
  | syncRespond sk b => exact (allOut_simNetWord_pairWF_sync κ c C sk b hwf).2.2.1
  | syncVerify sk =>
    intro y hy
    exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸
      (allOut_simNetWord_pairWF_sync κ c C sk false hwf).2.2.2
  | finalizeWire w op =>
    by_cases hn : 0 < n
    · exact allOut_ack_lift (allOut_simNetWord_pairWF_open κ c C ⟨0, hn⟩ ⟨0, hn⟩ w op hwf).1
    · refine allOut_ack_lift fun y hy => ?_
      dsimp only [simFinalizeWireWord] at hy
      split at hy <;> (try split at hy) <;> (supp_cases hy; exact hwf)
  | startOpen i w r =>
    exact allOut_ack_lift (allOut_simNetWord_pairWF_open κ c C i r w (.input i) hwf).2.1
  | sendOpen sender w r =>
    exact allOut_ack_lift (allOut_simNetWord_pairWF_open κ c C sender r w (.input sender) hwf).2.2.1
  | finalizeOpen w r =>
    exact allOut_ack_lift (allOut_simNetWord_pairWF_open κ c C r r w (.input r) hwf).2.2.2.1
  | abort =>
    refine allOut_ack_lift fun y hy => ?_
    dsimp only [simAbortWord] at hy
    split at hy <;> (try split at hy) <;> (supp_cases hy; exact hwf)

/-! ### Outer-network branch-by-branch simulation along `toSimState c` -/

private theorem toSimState_simInitZeroWord {n c : ℕ} (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (s : AuthGMWSimWordState n) :
    pure (.ack, (simInitZeroWord C i s).toSimState c) =
      AuthGMWSim.simNet κ c C (.initZero i) (s.toSimState c) := by
  dsimp only [simInitZeroWord, AuthGMWSim.simNet]
  refine apply_ite_eq (fun x : AuthGMWSimWordState n =>
    (pure (AuthGMWNetR.ack, x.toSimState c) : ProbOracleComp (IdealNetSpec n) _)) rfl ?_
  refine apply_ite_eq (fun x : AuthGMWSimWordState n =>
    (pure (AuthGMWNetR.ack, x.toSimState c) : ProbOracleComp (IdealNetSpec n) _)) ?_ rfl
  exact congrArg pure (Prod.ext rfl (AuthGMWSimState.ext (toHybridState_updParty_eq s.st i rfl) rfl
    (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
    rfl rfl rfl))

private theorem toSimState_simStartWireBodyWord {n c : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ)
    {op : AuthGMWWireOp n} (hop : op.inBounds c = true) (s : AuthGMWSimWordState n) :
    (simStartWireBodyWord κ i w op s).toSimState c =
      AuthGMWSim.simStartWireBody κ i w op (s.toSimState c) := by
  dsimp only [simStartWireBodyWord, AuthGMWSim.simStartWireBody]
  cases op with
  | input owner =>
    dsimp only [wireOpAsInput]; refine apply_ite_eq (toSimState c) ?_ rfl
    by_cases hio : i = owner
    · simp only [ite_eq_left hio, dite_eq_left hio]
      exact AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;> first
          | rfl
          | exact wireCmdAt_cons_upd hop _ _ _ _
          | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)) rfl
        (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
        rfl rfl rfl
    · simp only [ite_eq_right hio, dite_eq_right hio]
      exact AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;> first
          | rfl
          | exact wireCmdAt_cons_upd hop _ _ _ _
          | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)) rfl
        (toPairMap_updPairWord hio (fun role => toHComMulState_hmStepWord role _) _) rfl rfl rfl
  | gate g => cases g with
    | and w₁ w₂ =>
      dsimp only [wireOpAsInput, wireOpAsAnd]
      refine AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;> first
          | rfl
          | exact wireCmdAt_cons_upd hop _ _ _ _
          | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _
          | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _))
        (toMultiHComState_mhCommitWord _ _ _ _) ?_ rfl rfl rfl
      dsimp only [toSimState]; refine toPairMap_applyPairPeersWord i (fun role _ h => ?_) _
      rw [toHComMulState_hmStepWord, toHComMulState_hmStepWord,
        toHComMulState_hmSimProveAndWord, toHComMulState_hmStepWord]; rfl
    | const b | not w₁ | xor w₁ w₂ =>
      dsimp only [wireOpAsInput, wireOpAsAnd, localShareWord, mpGMWLocalShare, mpGMWGateOpen]
      refine AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;> first
          | rfl
          | exact wireCmdAt_cons_upd hop _ _ _ _
          | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _
          | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
          | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _))
        ((toMultiHComState_mhSetOpenedWord _ _ _ _).trans (congrArg
          (fun m => AuthGMWSim.mhSetOpened m _ _ _) (toMultiHComState_mhCommitWord _ _ _ _)))
        (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
        rfl rfl rfl

private theorem toSimState_simFinishInputWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimWordState n) :
    (simFinishInputWord κ c i w s).toSimState c =
      AuthGMWSim.simFinishInput κ c i w (s.toSimState c) := by
  dsimp only [simFinishInputWord, AuthGMWSim.simFinishInput]
  refine apply_ite_eq (toSimState c) ?_ rfl
  change _ = match (s.st.party i).wireCmdAt c w with | some (.input owner) => _ | _ => _
  rcases (s.st.party i).wireCmdAt c w with _ | (owner | _)
  · rfl
  · dsimp only [wireOpAsInput]
    by_cases hio : i = owner
    · simp only [ite_eq_left hio, dite_eq_left hio, collectPeerMulWord_eq]; dsimp only [toSimState]
      cases AuthGMWSim.collectPeerMul (toPairMap s.hm) i (mpGMWMulId κ w .input) with
      | none => rfl
      | some maskXor =>
        exact AuthGMWSimState.ext (toHybridState_updShare s.st i w maskXor)
          (toMultiHComState_mhCommitWord _ _ _ _)
          (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
          rfl rfl rfl
    · simp only [ite_eq_right hio, dite_eq_right hio, pairReplyWord_eq s.hm hio]
      dsimp only [toSimState]
      cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap s.hm) i owner hio
          (.queryMul (mpGMWMulId κ w .input))) with
      | none => rfl
      | some r =>
        refine AuthGMWSimState.ext (toHybridState_updShare s.st i w r)
          (toMultiHComState_mhCommitWord _ _ _ _) ?_ rfl rfl rfl
        dsimp only [toSimState]
        exact (toPairMap_updPairWord hio
          (gA := fun role h => AuthGMWSim.hmSetOpened h role (mpGMWPairLinIn κ w) false)
          (fun role h => toHComMulState_hmSetOpenedWord h role (mpGMWPairLinIn κ w) false) _).trans
          (congrArg (AuthGMWSim.updPair i owner hio _)
            (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _))
  · rfl

private theorem toSimState_simFinishAndWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimWordState n) :
    (simFinishAndWord κ c i w s).toSimState c =
      AuthGMWSim.simFinishAnd κ c i w (s.toSimState c) := by
  dsimp only [simFinishAndWord, AuthGMWSim.simFinishAnd]
  refine apply_ite_eq (toSimState c) (match_wireOpAsAnd_any_eq (toSimState c) _ rfl ?_) rfl
  rw [(collectPeerMulPairXor_cross_eq s.hm i _ _).2]; refine apply_ite_eq (toSimState c) ?_ rfl
  refine AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
    apply AuthGMWPartyState.ext <;> first
      | rfl
      | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
      | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _
      | (funext ⟨w', j⟩; dsimp only [PartyState.toPartyState]
         by_cases hk : w' = w
         · subst hk; simp; rfl
         · simp [List.lookup_cons_eq_ite, hk]; rfl)))
    (by dsimp only [toSimState]
        rw [toMultiHComState_mhSetOpenedWord, toMultiHComState_mhCommitWord,
          toMultiHComState_mhCommitCrossAllWord]; rfl)
    (by dsimp only [toSimState]
        refine (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _)
          _).trans ?_
        exact congrArg (AuthGMWSim.applyPairPeers i _)
          (toPairMap_applyPairPeersWord i (fun role _ h => by
            rw [toHComMulState_hmSetOpenedWord, toHComMulState_hmStepWord]) _)) rfl rfl rfl

private theorem toSimState_simSacStartBodyWord {n c : ℕ} (κ : ℕ) (i : Fin n) (w w₂ t : ℕ)
    (a : Bool) (s : AuthGMWSimWordState n) :
    (simSacStartBodyWord κ i w w₂ t a s).toSimState c =
      AuthGMWSim.simSacStartBody κ i w w₂ t a (s.toSimState c) := by
  dsimp only [simSacStartBodyWord, AuthGMWSim.simSacStartBody]
  refine AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
    apply AuthGMWPartyState.ext <;> first
      | rfl
      | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
      | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _))
    (toMultiHComState_mhCommitWord _ _ _ _) ?_ rfl rfl rfl
  dsimp only [toSimState]; refine toPairMap_applyPairPeersWord i (fun role _ h => ?_) _
  rw [toHComMulState_hmStepWord, toHComMulState_hmStepWord, toHComMulState_hmStepWord]

private theorem map_simSacStart_finish_commit {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSacStartWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacStart i w t) (s.toSimState c) ∧
    pure ((simSacFinishProdWord κ c i w t s).toSimState c) =
      AuthGMWSim.simSac κ c C (.sacFinishProd i w t) (s.toSimState c) ∧
    toSimState c <$> simSacCommitCoinWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacCommitCoin i w t) (s.toSimState c) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [simSacStartWord, AuthGMWSim.simSac]
    refine map_ite_eq _ (match_wireOpAsAnd_eq _ _ (sim_map_pure s) fun _ w₂ => ?_) (sim_map_pure s)
    exact map_ite_eq _ (by simp only [map_pure, toSimState_simSacStartBodyWord])
      (by simp only [map_bind, map_pure, toSimState_simSacStartBodyWord])
  · dsimp only [simSacFinishProdWord, AuthGMWSim.simSac]
    let p : AuthGMWSimWordState n → ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n) :=
      fun x => pure (x.toSimState c)
    refine apply_ite_eq p (match_wireOpAsAnd_eq p _ rfl fun _ w₂ => ?_) rfl
    rw [(collectPeerMulPairXor_cross_eq s.hm i _ _).1]; dsimp only [p, toSimState]
    cases AuthGMWSim.collectPeerMulPairXor (toPairMap s.hm) i
        (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
    | none => rfl
    | some crossXor =>
      exact congrArg pure (AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;> first
          | rfl
          | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
          | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _))
        (toMultiHComState_mhCommitWord _ _ _ _) rfl rfl rfl rfl)
  · dsimp only [simSacCommitCoinWord, AuthGMWSim.simSac]
    refine map_ite_eq _ (match_wireOpAsAnd_any_eq _ _ (sim_map_pure s) ?_) (sim_map_pure s)
    rw [(sacCoinOkWord_eq (c := c) κ w t i _ _).1]; refine map_ite_eq _ ?_ (sim_map_pure s)
    have hmk : ∀ eBit, ({ s with
        st := s.st.updSac i
          { (s.st.party i).sac with coin := ((w, t), eBit) :: (s.st.party i).sac.coin }
        mh := mhCommitWord s.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit } :
          AuthGMWSimWordState n).toSimState c =
        { s.toSimState c with
          st := (s.toSimState c).st.updParty i { (s.toSimState c).st.party i with
            sacCoinCommitted :=
              Function.update ((s.toSimState c).st.party i).sacCoinCommitted (w, t) true
            sacCoinBit := Function.update ((s.toSimState c).st.party i).sacCoinBit (w, t) eBit }
          mh := AuthGMWSim.mhCommit (s.toSimState c).mh i
            (mpGMWMultiSlot n κ w (.sacCoin t)) eBit } := fun eBit =>
      AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;> first
          | rfl
          | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
          | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _))
        (toMultiHComState_mhCommitWord _ _ _ _) rfl rfl rfl rfl
    exact map_ite_eq _ ((sim_map_pure _).trans (congrArg pure (hmk false)))
      (by simp only [map_bind, map_pure, hmk])

private theorem map_simSacOpenCoinWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSacOpenCoinWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacOpenCoin i w t) (s.toSimState c) := by
  dsimp only [simSacOpenCoinWord, AuthGMWSim.simSac]
  rw [(sacCoinOkWord_eq (c := c) κ w t i (s.st.party i) _).2]
  by_cases hg : (decide (w < c) && decide (t < κ + 1) && !(s.st.party i).openSt.aborted &&
      ((s.st.party i).sac.coin.lookup (w, t)).isSome &&
      !(s.st.party i).sac.coinOpened.contains (w, t) &&
      AuthGMWSim.sacOpenCoinOk κ w t i (s.mh.toMultiHComState n)) = true
  · have hcoin : ((s.st.party i).sac.coin.lookup (w, t)).isSome = true := by
      simp only [Bool.and_eq_true] at hg; exact hg.1.1.2
    have hg' : (decide (w < c) && decide (t < κ + 1) && !((s.toSimState c).st.party i).aborted &&
        ((s.toSimState c).st.party i).sacCoinCommitted (w, t) &&
        !((s.toSimState c).st.party i).sacCoinOpened (w, t) &&
        AuthGMWSim.sacOpenCoinOk κ w t i (s.toSimState c).mh) = true := hg
    rw [ite_eq_left hg, ite_eq_left hg']
    refine map_ite_eq _ ?_ ?_
    · simp only [map_bind, map_pure]
      refine bind_congr fun eBit => congrArg pure (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i (by
          apply AuthGMWPartyState.ext <;> first
            | rfl
            | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _
            | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _
            | (funext k
               dsimp only [toSimState, HybridState.toHybridState, PartyState.toPartyState]
               by_cases hk : k = (w, t)
               · subst hk; simp [hcoin]
               · simp [List.lookup_cons_eq_ite, hk])))
        (toMultiHComState_mhSetOpenedWord _ _ _ _) rfl rfl rfl rfl)
    · exact (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i (by
          apply AuthGMWPartyState.ext <;>
            (first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)))
        (toMultiHComState_mhSetOpenedWord _ _ _ _) rfl rfl rfl rfl))
  · have hg' : ¬(decide (w < c) && decide (t < κ + 1) && !((s.toSimState c).st.party i).aborted &&
        ((s.toSimState c).st.party i).sacCoinCommitted (w, t) &&
        !((s.toSimState c).st.party i).sacCoinOpened (w, t) &&
        AuthGMWSim.sacOpenCoinOk κ w t i (s.toSimState c).mh) = true := hg
    rw [ite_eq_right hg, ite_eq_right hg']; exact sim_map_pure s

private theorem map_simSacOpenDWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSacOpenDWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacOpenD i w t) (s.toSimState c) := by
  dsimp only [simSacOpenDWord, AuthGMWSim.simSac]
  refine map_ite_eq _ (match_wireOpAsAnd_eq _ _ (sim_map_pure s) fun w₁ _ => ?_) (sim_map_pure s)
  rw [collectPeerMHOpenWord_eq]
  change _ = match AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
      (mpGMWSacCoinIds n κ w t) with | some peerE => _ | none => _
  cases AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i (mpGMWSacCoinIds n κ w t) with
  | none => dsimp only; exact sim_map_pure s
  | some peerE =>
    dsimp only
    have hst : (s.st.updSac i { (s.st.party i).sac with
        dOpen := ((w, t), ((s.st.party i).sac.coin.lookup (w, t)).getD false ^^ peerE) ::
          (s.st.party i).sac.dOpen }).toHybridState c =
        (s.toSimState c).st.updParty i { (s.toSimState c).st.party i with
          sacDOpened := Function.update ((s.toSimState c).st.party i).sacDOpened (w, t) true
          sacCoinVal := Function.update ((s.toSimState c).st.party i).sacCoinVal (w, t)
            (((s.toSimState c).st.party i).sacCoinBit (w, t) ^^ peerE) } :=
      toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;> first
          | rfl
          | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
          | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)
    refine map_ite_eq _ ?_ ((sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext hst
        (toMultiHComState_mhSetOpenedWord _ _ _ _) rfl rfl rfl rfl)))
    simp only [map_bind, map_pure]
    exact bind_congr fun d0 => congrArg pure (AuthGMWSimState.ext hst
      (toMultiHComState_mhSetOpenedWord _ _ _ _) rfl
      (ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _) rfl rfl)

private theorem map_simSacOpenV_verify {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    pure ((simSacOpenVWord κ c C i w t s).toSimState c) =
      AuthGMWSim.simSac κ c C (.sacOpenV i w t) (s.toSimState c) ∧
    pure ((simSacVerifyWord κ c C i w t s).toSimState c) =
      AuthGMWSim.simSac κ c C (.sacVerify i w t) (s.toSimState c) := by
  let p : AuthGMWSimWordState n → ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n) :=
    fun x => pure (x.toSimState c)
  refine ⟨?_, ?_⟩
  · dsimp only [simSacOpenVWord, AuthGMWSim.simSac]
    refine apply_ite_eq p (match_wireOpAsAnd_eq p _ rfl fun w₁ w₂ => ?_) rfl
    rw [collectPeerMHOpenWord_eq]
    change p _ = match AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
        (mpGMWSacDIds n κ w w₁ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)) with
      | some peerD => _ | none => _
    cases AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
        (mpGMWSacDIds n κ w w₁ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)) with
    | none => rfl
    | some peerD =>
      dsimp only
      have hvUpd : ∀ d, (s.st.updSac i { (s.st.party i).sac with
          vOpen := ((w, t), d) :: (s.st.party i).sac.vOpen }).toHybridState c =
          (s.toSimState c).st.updParty i { (s.toSimState c).st.party i with
            sacVOpened := Function.update ((s.toSimState c).st.party i).sacVOpened (w, t) true
            sacDVal := Function.update ((s.toSimState c).st.party i).sacDVal (w, t) d } := fun d =>
        toHybridState_updParty_eq s.st i (by
          apply AuthGMWPartyState.ext <;> first
            | rfl
            | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
            | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)
      refine apply_ite_eq p ?_ (congrArg pure (AuthGMWSimState.ext (hvUpd _)
          (toMultiHComState_mhSetOpenedWord _ _ _ _) rfl rfl rfl rfl))
      exact congrArg pure (AuthGMWSimState.ext (hvUpd _)
        (by dsimp only [toSimState]
            rw [toMultiHComState_mhSetOpenedWord, pivotSacVValWord_eq]; rfl)
        rfl rfl (by dsimp only [toSimState]; rw [pivotSacVValWord_eq]
                    exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _) rfl)
  · dsimp only [simSacVerifyWord, AuthGMWSim.simSac]
    refine apply_ite_eq p (match_wireOpAsAnd_eq p _ rfl fun _ w₂ => ?_) rfl
    rw [collectPeerMHOpenWord_eq]
    change p _ = match AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
        (mpGMWSacVIds n κ w w₂ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)
          (((s.st.party i).sac.vOpen.lookup (w, t)).getD false)) with
      | some peerV => _ | none => _
    cases AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
        (mpGMWSacVIds n κ w w₂ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)
          (((s.st.party i).sac.vOpen.lookup (w, t)).getD false)) with
    | none => rfl
    | some peerV =>
      dsimp only; refine apply_ite_eq p ?_ rfl
      exact congrArg pure (AuthGMWSimState.ext (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;>
          (first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)))
        rfl rfl rfl rfl rfl)

private theorem toSimState_simSyncBodies {n c : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.sender ≠ sk.verifier) (r ch z : Bool) (s : AuthGMWSimWordState n) :
    (simSyncCommitBodyWord κ sk r s).toSimState c =
      AuthGMWSim.simSyncCommitBody κ sk hne r (s.toSimState c) ∧
    (simSyncRespondBodyWord κ sk ch z s).toSimState c =
      AuthGMWSim.simSyncRespondBody κ sk hne ch z (s.toSimState c) :=
  ⟨AuthGMWSimState.ext (toHybridState_updParty_eq s.st sk.sender (by
      apply AuthGMWPartyState.ext <;> first
        | rfl
        | exact ForMathlib.List.lookup_isSome_cons_eq_functionUpdate _ _ _
        | exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _))
      (toMultiHComState_mhCommitWord _ _ _ _)
      (toPairMap_updPairWord hne (fun role => toHComMulState_hmStepWord role _) _) rfl rfl rfl,
   by dsimp only [simSyncRespondBodyWord, AuthGMWSim.simSyncRespondBody]
      refine AuthGMWSimState.ext (toHybridState_pub_updates s.st sk z sk.sender 0 sk.sender).2.1
        (toMultiHComState_mhSetOpenedWord _ _ _ _) ?_ rfl rfl rfl
      dsimp only [toSimState]
      exact toPairMap_updPairWord hne (fun role h => toHComMulState_hmSetOpenedWord h role _ _) _⟩

private theorem map_simSyncCommit_challenge {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> simSyncCommitMaskWord κ c C sk s =
      AuthGMWSim.simSync κ c C (.syncCommitMask sk) (s.toSimState c) ∧
    Prod.map id (toSimState c) <$> simSyncChallengeWord κ c C sk b s =
      AuthGMWSim.simSync κ c C (.syncChallenge sk b) (s.toSimState c) := by
  refine ⟨?_, ?_⟩
  · dsimp only [simSyncCommitMaskWord, AuthGMWSim.simSync]
    by_cases hne : sk.sender ≠ sk.verifier
    · simp only [ite_eq_left hne, dite_eq_left hne, (syncSlot_local_eq _ _ sk.verifier _).1]
      refine map_ite_eq _ (map_ite_eq _ ?_ ?_) (net_map_pure _ _)
      · simp only [map_pure, Prod.map_apply, id_eq,
          (toSimState_simSyncBodies κ sk hne false false false s).1]
      · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
        exact bind_congr fun r => congrArg pure (Prod.ext rfl
          (toSimState_simSyncBodies κ sk hne r false false s).1)
    · simp only [ite_eq_right hne, dite_eq_right hne]; exact net_map_pure _ _
  · dsimp only [simSyncChallengeWord, AuthGMWSim.simSync]
    by_cases hne : sk.verifier ≠ sk.sender
    · simp only [ite_eq_left hne, dite_eq_left hne, (syncReadyWord_eq κ sk hne false false _ _).1]
      refine map_ite_eq _ (map_ite_eq _ ?_ (map_ite_eq _ ?_ (net_map_pure _ _))) (net_map_pure _ _)
      · exact (net_map_pure _ _).trans (congrArg pure (Prod.ext rfl (AuthGMWSimState.ext
          (toHybridState_pub_updates s.st sk b sk.sender 0 sk.sender).1 rfl rfl rfl rfl rfl)))
      · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
        exact bind_congr fun ch => congrArg pure (Prod.ext rfl (AuthGMWSimState.ext
          (toHybridState_pub_updates s.st sk ch sk.sender 0 sk.sender).1 rfl rfl rfl rfl rfl))
    · simp only [ite_eq_right hne, dite_eq_right hne]; exact net_map_pure _ _

private theorem map_simSyncRespond_verify {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> simSyncRespondWord κ c C sk b s =
      AuthGMWSim.simSync κ c C (.syncRespond sk b) (s.toSimState c) ∧
    pure (.ack, (simSyncVerifyWord κ c C sk s).toSimState c) =
      AuthGMWSim.simSync κ c C (.syncVerify sk) (s.toSimState c) := by
  refine ⟨?_, ?_⟩
  · dsimp only [simSyncRespondWord, AuthGMWSim.simSync]
    by_cases hne : sk.sender ≠ sk.verifier
    · simp only [ite_eq_left hne, dite_eq_left hne]
      have hch : (s.toSimState c).st.pub.syncChallenge sk = s.st.pub.syncChallenge.lookup sk := rfl
      refine map_ite_eq _ ?_ (net_map_pure _ _); rw [hch]
      cases s.st.pub.syncChallenge.lookup sk with
      | none => dsimp only; exact net_map_pure _ _
      | some ch =>
        dsimp only; refine map_ite_eq _ ?_ ?_
        · exact (net_map_pure _ _).trans (congrArg pure (Prod.ext rfl (AuthGMWSimState.ext
            (toHybridState_pub_updates s.st sk b sk.sender 0 sk.sender).2.1 rfl rfl rfl rfl rfl)))
        · simp only [(syncSlot_local_eq _ _ sk.verifier _).1,
            (syncSlot_local_eq (c := c) _ _ sk.verifier _).2]
          refine map_ite_eq _ (map_ite_eq _ ?_ ?_) (net_map_pure _ _)
          · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
            exact bind_congr fun z => congrArg pure (Prod.ext rfl
              (toSimState_simSyncBodies κ sk hne false ch z s).2)
          · exact (net_map_pure _ _).trans (congrArg pure (Prod.ext rfl
              (toSimState_simSyncBodies κ sk hne false ch _ s).2))
    · simp only [ite_eq_right hne, dite_eq_right hne]; exact net_map_pure _ _
  · dsimp only [simSyncVerifyWord, AuthGMWSim.simSync]
    by_cases hne : sk.verifier ≠ sk.sender
    · simp only [ite_eq_left hne, dite_eq_left hne]
      let p : AuthGMWSimWordState n →
          ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimState n) :=
        fun x => pure (.ack, x.toSimState c)
      refine apply_ite_eq p ?_ rfl
      change p (match s.st.pub.syncChallenge.lookup sk, s.st.pub.syncResponse.lookup sk with
          | some ch, some z => _ | _, _ => _) =
        match s.st.pub.syncChallenge.lookup sk, s.st.pub.syncResponse.lookup sk with
          | some ch, some z => _ | _, _ => _
      cases s.st.pub.syncChallenge.lookup sk <;> cases s.st.pub.syncResponse.lookup sk <;> try rfl
      rename_i ch z; dsimp only; rw [(syncReadyWord_eq κ sk hne ch z _ _).2]
      refine apply_ite_eq p ?_ rfl
      exact congrArg pure (Prod.ext rfl (AuthGMWSimState.ext (toHybridState_updParty_eq s.st _ (by
        apply AuthGMWPartyState.ext <;>
          (first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)))
        rfl rfl rfl rfl rfl))
    · simp only [ite_eq_right hne, dite_eq_right hne]

private theorem toSimState_simSendOpenBodyWord {n c : ℕ} (κ : ℕ) (sender r : Fin n)
    (hne : sender ≠ r) (w : ℕ) (d : Bool) (s : AuthGMWSimWordState n) :
    (simSendOpenBodyWord κ sender r w d s).toSimState c =
      AuthGMWSim.simSendOpenBody κ sender r hne w d (s.toSimState c) := by
  dsimp only [simSendOpenBodyWord, AuthGMWSim.simSendOpenBody, HybridState.updOpen]
  refine AuthGMWSimState.ext (toHybridState_updParty_eq s.st sender (by
    apply AuthGMWPartyState.ext <;>
      (first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)))
    rfl ?_ rfl rfl rfl
  dsimp only [toSimState]
  exact toPairMap_updPairWord hne (fun role h => toHComMulState_hmSetOpenedWord h role _ _) _

private theorem map_simStartOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simStartOpenWord κ c C i w r s =
      AuthGMWSim.simOpen κ c C (.startOpen i w r) (s.toSimState c) := by
  dsimp only [simStartOpenWord, AuthGMWSim.simOpen]
  refine map_ite_eq _ (map_ite_eq _ ?_ (sim_map_pure s)) (map_ite_eq _ ?_ (sim_map_pure s))
  · exact (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext
      (toHybridState_pub_updates s.st ⟨i, i, .share, 0, 0⟩ false i w r).2.2 rfl rfl rfl rfl rfl))
  · rw [map_bind]
    refine bind_congr fun br => map_ite_eq _ ?_ (sim_map_pure s)
    refine (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext ?_ rfl ?_ rfl rfl rfl))
    · dsimp only [HybridState.updOpen, toSimState]
      refine (toHybridState_pub_updates _ ⟨i, i, .share, 0, 0⟩ false i w r).2.2.trans ?_
      exact congrArg (fun x => authGMWUpdOpenReady x i w r) (toHybridState_updParty_eq s.st i (by
        apply AuthGMWPartyState.ext <;>
          (first | rfl | exact ForMathlib.List.contains_cons_eq_functionUpdate _ _)))
    · by_cases hir : i = r
      · simp only [ite_eq_left hir, dite_eq_left hir]
        exact toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _
      · simp only [ite_eq_right hir, dite_eq_right hir]
        exact toPairMap_updPairWord hir (fun role => toHComMulState_hmStepWord role _) _

private theorem map_simSendOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSendOpenWord κ c C i w r s =
      AuthGMWSim.simOpen κ c C (.sendOpen i w r) (s.toSimState c) := by
  dsimp only [simSendOpenWord, AuthGMWSim.simOpen]
  by_cases hne : i ≠ r
  · simp only [ite_eq_left hne, dite_eq_left hne]
    refine map_ite_eq _ (sim_map_pure s) (map_ite_eq _ ?_ (sim_map_pure s))
    rw [pairReplyWord_eq s.hm hne]
    change _ = match authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap s.hm) i r hne _) with
      | some pad => _ | none => _
    cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap s.hm) i r hne _) with
    | none =>
      dsimp only
      exact sim_map_pure s
    | some pad =>
      dsimp only
      refine map_ite_eq _ (map_ite_eq _ ?_ ?_) ?_
      · simp only [map_bind]
        refine bind_congr fun _ => bind_congr fun _ => bind_congr fun out => ?_
        rw [map_pure, toSimState_simSendOpenBodyWord κ i r hne,
          pairMulShareWord_eq s.hm hne.symm]
        rfl
      · simp only [map_bind, map_pure]
        refine bind_congr fun d => congrArg pure ?_
        have hb := toSimState_simSendOpenBodyWord (c := c) κ i r hne w d s
        have hst := congrArg AuthGMWSimState.st hb
        have hhm := congrArg AuthGMWSimState.hm hb
        exact AuthGMWSimState.ext hst rfl hhm rfl rfl
          (ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)
      · exact (sim_map_pure _).trans
          (congrArg pure (toSimState_simSendOpenBodyWord κ i r hne _ _ s))
  · simp only [ite_eq_right hne, dite_eq_right hne]
    exact sim_map_pure s

private theorem map_simFinalizeOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simFinalizeOpenWord κ c C w r s =
      AuthGMWSim.simOpen κ c C (.finalizeOpen w r) (s.toSimState c) := by
  dsimp only [simFinalizeOpenWord, AuthGMWSim.simOpen]
  refine map_ite_eq _ (sim_map_pure s) (map_ite_eq _ ?_ (sim_map_pure s))
  rw [collectPeerOpenWord_eq]
  change _ = match AuthGMWSim.collectPeerOpen κ w (toPairMap s.hm) r with
    | some _ => _ | none => _
  cases AuthGMWSim.collectPeerOpen κ w (toPairMap s.hm) r with
  | none =>
    dsimp only
    exact sim_map_pure s
  | some _ =>
    dsimp only [HybridState.updOpen]
    simp only [map_bind, map_pure]
    exact bind_congr fun _ => bind_congr fun _ => congrArg pure (AuthGMWSimState.ext
      (toHybridState_updParty_eq s.st r (by
        apply AuthGMWPartyState.ext <;>
          (first | rfl | exact ForMathlib.List.lookup_cons_eq_functionUpdate _ _ _)))
      rfl rfl rfl rfl rfl)

private theorem map_simNetWord_startWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) {op : AuthGMWWireOp n} (hop : op.inBounds c = true) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> simNetWord κ c C (.startWire i w op) s =
      AuthGMWSim.simNet κ c C (.startWire i w op) (s.toSimState c) := by
  dsimp only [simNetWord, simStartWireWord, AuthGMWSim.simNet]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, map_pure, Prod.map_apply, id_eq]
  · simp only [hi, ↓reduceIte, AuthGMWWireOp.depsReady_eq _ (fun _ => rfl)]
    refine (congrArg (Prod.map id (toSimState c) <$> ·)
      (apply_ite ((fun s' => (AuthGMWNetR.ack, s')) <$> ·) _ _ _)).trans ?_
    refine map_ite_eq _ ?_ (by simp only [map_pure, Prod.map_apply, id_eq])
    simp only [map_bind, map_pure]
    exact bind_congr fun br => congrArg pure (Prod.ext rfl
      (apply_ite_eq (toSimState c) (toSimState_simStartWireBodyWord κ i w hop s) rfl))

private theorem map_simNetWord_of_inBounds {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (s : AuthGMWSimWordState n)
    (hib : ∀ i w op, q = .startWire i w op → op.inBounds c = true) :
    Prod.map id (toSimState c) <$> simNetWord κ c C q s =
      AuthGMWSim.simNet κ c C q (s.toSimState c) := by
  cases q with
  | initZero i => exact (net_map_pure .ack _).trans (toSimState_simInitZeroWord κ C i s)
  | startWire i w op => exact map_simNetWord_startWire κ c C i w (hib i w op rfl) s
  | finishInputShare i w =>
    dsimp only [simNetWord, AuthGMWSim.simNet]; rw [net_map_pure]
    exact congrArg (fun x => (pure (AuthGMWNetR.ack, x) : ProbOracleComp (IdealNetSpec n) _))
      (apply_ite_eq (toSimState c) rfl (toSimState_simFinishInputWord κ c i w s))
  | finishAndShare i w =>
    dsimp only [simNetWord, AuthGMWSim.simNet]; rw [net_map_pure]
    exact congrArg (fun x => (pure (AuthGMWNetR.ack, x) : ProbOracleComp (IdealNetSpec n) _))
      (apply_ite_eq (toSimState c) rfl (toSimState_simFinishAndWord κ c i w s))
  | sacStart i w t => exact map_ack_ite s (map_simSacStart_finish_commit κ c C i w t s).1
  | sacFinishProd i w t => exact map_pure_ite s (map_simSacStart_finish_commit κ c C i w t s).2.1
  | sacCommitCoin i w t => exact map_ack_ite s (map_simSacStart_finish_commit κ c C i w t s).2.2
  | sacOpenCoin i w t => exact map_ack_ite s (map_simSacOpenCoinWord κ c C i w t s)
  | sacOpenD i w t => exact map_ack_ite s (map_simSacOpenDWord κ c C i w t s)
  | sacOpenV i w t => exact map_pure_ite s (map_simSacOpenV_verify κ c C i w t s).1
  | sacVerify i w t => exact map_pure_ite s (map_simSacOpenV_verify κ c C i w t s).2
  | syncCommitMask sk => exact (map_simSyncCommit_challenge κ c C sk false s).1
  | syncChallenge sk b => exact (map_simSyncCommit_challenge κ c C sk b s).2
  | syncRespond sk b => exact (map_simSyncRespond_verify κ c C sk b s).1
  | syncVerify sk =>
    rw [simNetWord, AuthGMWSim.simNet, net_map_pure]
    exact (map_simSyncRespond_verify κ c C sk false s).2
  | finalizeWire w op =>
    dsimp only [simNetWord, simFinalizeWireWord, AuthGMWSim.simNet]
    cases pivot? C with
    | none => simp only [map_pure, Prod.map_apply, id_eq]
    | some h₀ =>
      rw [canFinalizeWord_eq, Functor.map_map]
      refine map_ite_eq _ ?_ (by simp only [map_pure, Prod.map_apply, id_eq])
      simp only [map_bind, map_pure, Prod.map_apply, id_eq, corruptWireVoteWord_eq]
      exact bind_congr fun _ => bind_congr fun _ => congrArg pure (Prod.ext rfl
        (AuthGMWSimState.ext (toHybridState_setReady_abort C w s.st).1 rfl rfl rfl rfl rfl))
  | startOpen i w r => exact map_ack_lift (map_simStartOpenWord κ c C i r w s)
  | sendOpen i w r => exact map_ack_lift (map_simSendOpenWord κ c C i r w s)
  | finalizeOpen w r => exact map_ack_lift (map_simFinalizeOpenWord κ c C r w s)
  | abort =>
    dsimp only [simNetWord, simAbortWord, AuthGMWSim.simNet]; rw [Functor.map_map]
    refine map_ite_eq _ (map_ite_eq _ (by simp only [map_pure, Prod.map_apply, id_eq]) ?_)
      (by simp only [map_pure, Prod.map_apply, id_eq])
    simp only [map_bind, map_pure, Prod.map_apply, id_eq]
    exact bind_congr fun _ => congrArg pure (Prod.ext rfl
      (AuthGMWSimState.ext (toHybridState_setReady_abort C 0 s.st).2 rfl rfl rfl rfl rfl))

/-! ### Execution-machine step simulation and exact UC equivalence -/

private theorem simRun_simNetWord_map {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (s : AuthGMWSimWordState n) {sF : AuthGMWState n}
    (hcap : sF.cap = cap κ) :
    (AuthGMWSim.simRun cap C (simNetWord κ (cap κ) C q s) sF).map
        (fun y => ((.inr (.inl y.1.1) : AuthGMWRealR n), (y.1.2.toSimState (cap κ), y.2))) =
      (AuthGMWSim.simRun cap C (AuthGMWSim.simNet κ (cap κ) C q (s.toSimState (cap κ))) sF).map
        (fun y => ((.inr (.inl y.1.1) : AuthGMWRealR n), (y.1.2, y.2))) := by
  by_cases hbad : ∃ i w op, q = .startWire i w op ∧ op.inBounds (cap κ) = false
  · obtain ⟨i, w, op, rfl, hnb⟩ := hbad
    dsimp only [simNetWord, simStartWireWord, AuthGMWSim.simNet]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, AuthGMWSim.simRun_map, AuthGMWSim.simRun_pure, PMF.pure_map]
    · simp only [hi, ↓reduceIte, AuthGMWWireOp.depsReady_eq _ (fun _ => rfl)]
      by_cases hok : (decide (w < cap κ) && !(s.st.party i).openSt.aborted &&
          !(s.st.party i).wire.started.contains w &&
          op.deps.all (s.st.party i).wire.ready.contains) = true
      · have hok' : (decide (w < cap κ) && !((s.toSimState (cap κ)).st.party i).aborted &&
            !((s.toSimState (cap κ)).st.party i).started w &&
            op.deps.all ((s.toSimState (cap κ)).st.party i).ready) = true := hok
        have hnv : wireVote i (sF.onBackdoor (.queryWire w op)).1 = false := by
          dsimp only [AuthGMWState.onBackdoor]; split_ifs <;> simp [wireVote, hcap, hnb]
        rw [ite_eq_left hok, ite_eq_left hok']
        simp only [AuthGMWSim.simRun_map, AuthGMWSim.simRun_bind, AuthGMWSim.simRun_back,
          PMF.pure_bind, hnv, Bool.false_eq_true, ↓reduceIte, AuthGMWSim.simRun_pure, PMF.pure_map]
      · have hok' : ¬(decide (w < cap κ) && !((s.toSimState (cap κ)).st.party i).aborted &&
            !((s.toSimState (cap κ)).st.party i).started w &&
            op.deps.all ((s.toSimState (cap κ)).st.party i).ready) = true := hok
        rw [ite_eq_right hok, ite_eq_right hok']
        simp only [AuthGMWSim.simRun_map, AuthGMWSim.simRun_pure, PMF.pure_map]
  · have hib : ∀ i w op, q = .startWire i w op → op.inBounds (cap κ) = true := fun i w op hq =>
      Bool.eq_true_of_not_eq_false fun hnb => hbad ⟨i, w, op, hq, hnb⟩
    rw [← map_simNetWord_of_inBounds κ (cap κ) C q s hib, AuthGMWSim.simRun_map, PMF.map_comp]; rfl

private theorem simRun_preserves_cap {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) {α : Type}
    (prog : ProbOracleComp (IdealNetSpec n) α) {sF : AuthGMWState n} {c : ℕ}
    (hcap : sF.cap = c) {a : α} {sF' : AuthGMWState n}
    (h : (a, sF') ∈ (AuthGMWSim.simRun cap C prog sF).support) : sF'.cap = c :=
  ProbOracleComp.runWith_invariant (idealNetOracle (fAuthGMW n cap) C) (fun s => s.cap = c)
    (fun q s hs _ s' hmem => by
      rcases q with ⟨i, x⟩ | bq
      · rw [idealNetOracle_inl] at hmem; by_cases hi : i ∈ C
        · simp only [hi, ↓reduceIte, fAuthGMW, StateT.run, ProbComp.eval_pure, PMF.pure_map] at hmem
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸
            (AuthGMWState.onInput_frame i x s).1.trans hs
        · simp only [hi, ↓reduceIte] at hmem
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hs
      · rw [idealNetOracle_inr] at hmem
        simp only [fAuthGMW, StateT.run, ProbComp.eval_pure, PMF.pure_map] at hmem
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸
          (AuthGMWState.onBackdoor_fields bq s).1.trans hs)
    prog sF hcap a sF' h

private abbrev SimWordMachine (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  execMachine (fAuthGMW n cap).toProtocol (authGMWSimWord n cap) κ C

private abbrev SimMachine (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C

private def simWordInv (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (st : (SimWordMachine n cap κ C).State) : Prop :=
  PairWF (st.1 : AuthGMWSimWordState n).hm ∧ (st.2 : AuthGMWState n).cap = cap κ

private def simWordRep (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (st : (SimWordMachine n cap κ C).State) : (SimMachine n cap κ C).State :=
  ((st.1 : AuthGMWSimWordState n).toSimState (cap κ), (st.2 : AuthGMWState n))

private def StepSim {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWRealQ n)
    (st : (SimWordMachine n cap κ C).State) : Prop :=
  (∀ a st', (a, st') ∈ (Machine.closeEval (((SimWordMachine n cap κ C).handle q).run st)).support →
    simWordInv n cap κ C st') ∧
  (Machine.closeEval (((SimWordMachine n cap κ C).handle q).run st)).map
      (fun y => (y.1, simWordRep n cap κ C y.2)) =
    Machine.closeEval (((SimMachine n cap κ C).handle q).run (simWordRep n cap κ C st))

private theorem execMachine_step_sub_mh {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
    (st : (SimWordMachine n cap κ C).State) (hst : simWordInv n cap κ C st) :
    StepSim cap κ C (.inr (.inr (.sub 0 subQ))) st := by
  have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle
      (.inr (.inr (.sub 0 subQ)))).run st) =
      let res := routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor subQ
        (st.1 : AuthGMWSimWordState n).mh
      PMF.pure (.inr (.inr ⟨0, res.1⟩),
        (({ (st.1 : AuthGMWSimWordState n) with mh := res.2 }, st.2) :
          (SimWordMachine n cap κ C).State)) :=
    (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
      (.inr (.sub 0 subQ)) st.1 st.2).trans <|
    (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ st.2)).trans (PMF.pure_map _ _)
  have hR : Machine.closeEval (((SimMachine n cap κ C).handle
      (.inr (.inr (.sub 0 subQ)))).run (simWordRep n cap κ C st)) =
      let res := routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ
        ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)).mh
      PMF.pure (.inr (.inr ⟨0, res.1⟩),
        (({ (st.1 : AuthGMWSimWordState n).toSimState (cap κ) with mh := res.2 }, st.2) :
          (SimMachine n cap κ C).State)) :=
    AuthGMWSim.closeEval_ideal_subNet_mh cap κ C subQ
      ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2
  dsimp only [StepSim]; rw [hL, hR]
  refine ⟨fun _ _ h => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2 ▸ hst, ?_⟩
  have hrouted : Prod.map id (MultiHComWordState.toMultiHComState n)
      (routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor subQ
        (st.1 : AuthGMWSimWordState n).mh) =
      routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ
        ((st.1 : AuthGMWSimWordState n).mh.toMultiHComState n) := by
    rcases subQ with ⟨i, x⟩ | bq
    · simp only [routedPure_inl]; split_ifs
      · have h := (st.1 : AuthGMWSimWordState n).mh.stepInput_toMultiHComState i x
        exact Prod.ext (congrArg Sum.inl (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
      · rfl
    · simp only [routedPure_inr]
      have h := (st.1 : AuthGMWSimWordState n).mh.stepBackdoor_toMultiHComState bq
      exact Prod.ext (congrArg Sum.inr (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  exact (PMF.pure_map _ _).trans (congrArg PMF.pure (Prod.ext
    (congrArg (fun r => (Sum.inr (Sum.inr ⟨0, r⟩) : AuthGMWRealR n)) (Prod.ext_iff.mp hrouted).1)
    (Prod.ext (AuthGMWSimState.ext rfl (Prod.ext_iff.mp hrouted).2 rfl rfl rfl rfl) rfl)))

private theorem execMachine_step_sub_pair {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (st : (SimWordMachine n cap κ C).State) (hst : simWordInv n cap κ C st) :
    StepSim cap κ C (.inr (.inr (.sub e.succ subQ))) st := by
  let s : AuthGMWSimWordState n := st.1; let sF : AuthGMWState n := st.2
  have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle
      (.inr (.inr (.sub e.succ subQ)))).run st) =
      (simPairRoutedWord κ C e subQ (s.hm e)).eval.map fun res =>
        (.inr (.inr ⟨e.succ, res.1⟩),
          (({ s with hm := Function.update s.hm e res.2 }, sF) :
            (SimWordMachine n cap κ C).State)) := by
    refine (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
      (.inr (.sub e.succ subQ)) s sF).trans ?_
    change PMF.map (fun x : (AuthGMWRealR n × AuthGMWSimWordState n) × AuthGMWState n =>
        (x.1.1, x.1.2, x.2))
      (AuthGMWSim.simRun cap C
        (ProbOracleComp.sample (simPairRoutedWord κ C e subQ (s.hm e)) >>= fun res =>
          pure (.inr (.inr ⟨e.succ, res.1⟩), { s with hm := Function.update s.hm e res.2 })) sF) = _
    rw [AuthGMWSim.simRun_bind, AuthGMWSim.simRun_sample, PMF.bind_map, PMF.map_bind]
    simp only [Function.comp_apply, AuthGMWSim.simRun_pure, PMF.pure_map]; rfl
  let g : RoutedNetR HComMulOutput HComMulBackR × HComMulState →
      AuthGMWRealR n × (SimMachine n cap κ C).State := fun res =>
    (.inr (.inr ⟨e.succ, res.1⟩),
      (({ s.toSimState (cap κ) with hm := Function.update (s.toSimState (cap κ)).hm e res.2 },
        sF) : (SimMachine n cap κ C).State))
  have hR : Machine.closeEval (((SimMachine n cap κ C).handle
      (.inr (.inr (.sub e.succ subQ)))).run (simWordRep n cap κ C st)) =
      (AuthGMWSim.simPairRouted κ C e subQ ((s.toSimState (cap κ)).hm e)).eval.map g :=
    AuthGMWSim.closeEval_ideal_subNet_pair cap κ C e subQ (s.toSimState (cap κ)) sF
  dsimp only [StepSim]; rw [hL, hR]
  refine ⟨fun _ _ h => ?_, ?_⟩
  · obtain ⟨res, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    refine ⟨fun e' => ?_, hst.2⟩
    change (Function.update s.hm e res.2 e').WF
    by_cases he : e' = e
    · rw [he, Function.update_self]; exact wf_simPairRoutedWord κ C e subQ (hst.1 e) hmem
    · rw [Function.update_of_ne he]; exact hst.1 e'
  · calc
      PMF.map (fun y : AuthGMWRealR n × (SimWordMachine n cap κ C).State =>
            (y.1, simWordRep n cap κ C y.2))
          (PMF.map _ (simPairRoutedWord κ C e subQ (s.hm e)).eval)
          = PMF.map (g ∘ Prod.map id HComMulWordState.toHComMulState)
              (simPairRoutedWord κ C e subQ (s.hm e)).eval := by
            refine (PMF.map_comp _ _ _).trans (congrArg (fun f => PMF.map f _)
              (funext fun res => Prod.ext rfl (Prod.ext ?_ rfl)))
            exact AuthGMWSimState.ext rfl rfl (toPairMap_update s.hm e res.2) rfl rfl rfl
      _ = PMF.map g ((simPairRoutedWord κ C e subQ (s.hm e)).eval.map
            (Prod.map id HComMulWordState.toHComMulState)) := (PMF.map_comp _ _ _).symm
      _ = PMF.map g (AuthGMWSim.simPairRouted κ C e subQ ((s.toSimState (cap κ)).hm e)).eval :=
            congrArg (PMF.map g) (eval_simPairRoutedWord_toHComMulState κ C e subQ (s.hm e)
              (hst.1 e))

private theorem execMachine_step_party {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : (SimWordMachine n cap κ C).State)
    (hst : simWordInv n cap κ C st) : StepSim cap κ C (.inl (i, x)) st := by
  have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle (.inl (i, x))).run st) =
      if i ∈ C then PMF.pure (none, st)
      else PMF.pure ((AuthGMWState.onInput i x st.2).1,
        ((st.1, (AuthGMWState.onInput i x st.2).2) : (SimWordMachine n cap κ C).State)) := by
    refine (closeEval_execMachine_ideal_inl (fAuthGMW n cap) (authGMWSimWord n cap) κ C i x
      st).trans ?_
    by_cases hi : i ∈ C <;>
      (simp only [hi, ↓reduceIte, fAuthGMW, StateT.run, ProbComp.eval_pure, PMF.pure_map]; rfl)
  have hR : Machine.closeEval (((SimMachine n cap κ C).handle (.inl (i, x))).run
      (simWordRep n cap κ C st)) =
      if i ∈ C then PMF.pure (none, simWordRep n cap κ C st)
      else PMF.pure ((AuthGMWState.onInput i x st.2).1,
        (((st.1 : AuthGMWSimWordState n).toSimState (cap κ),
          (AuthGMWState.onInput i x st.2).2) : (SimMachine n cap κ C).State)) := by
    refine (AuthGMWSim.closeEval_ideal_party cap κ C i x
      ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2).trans ?_
    by_cases hi : i ∈ C <;> (simp only [hi, ↓reduceIte, simWordRep]; rfl)
  dsimp only [StepSim]; rw [hL, hR]; by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq]
    exact ⟨fun _ _ h => h.2 ▸ hst, trivial⟩
  · simp only [hi, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff]
    exact ⟨fun _ _ h => (Prod.mk.inj h).2 ▸ ⟨hst.1, (AuthGMWState.onInput_frame i x st.2).1.trans
      hst.2⟩, rfl⟩

private theorem execMachine_authGMWSimWord_step {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWRealQ n)
    (st : (SimWordMachine n cap κ C).State) (hst : simWordInv n cap κ C st) :
    StepSim cap κ C q st := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨j, subQ⟩))
  · exact execMachine_step_party cap κ C i x st hst
  · have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle (.inr (.inl (i, x)))).run st) =
        PMF.pure (.inl none, st) :=
      (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
        (.inl (i, x)) st.1 st.2).trans <|
      (congrArg (PMF.map _)
        (ProbOracleComp.runWith_pure _ ((.inl none : AuthGMWRealR n), st.1) st.2)).trans
        (PMF.pure_map _ _)
    have hR : Machine.closeEval (((SimMachine n cap κ C).handle (.inr (.inl (i, x)))).run
        (simWordRep n cap κ C st)) = PMF.pure (.inl none, simWordRep n cap κ C st) :=
      AuthGMWSim.closeEval_ideal_routedParty cap κ C i x
        ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2
    dsimp only [StepSim]; rw [hL, hR]
    simp only [PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq]
    exact ⟨fun _ _ h => h.2 ▸ hst, trivial⟩
  · have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle
        (.inr (.inr (.outer nq)))).run st) =
        (AuthGMWSim.simRun cap C (simNetWord κ (cap κ) C nq st.1) st.2).map
          fun ((rep, s'), sF') =>
            (.inr (.inl rep), ((s', sF') : (SimWordMachine n cap κ C).State)) :=
      (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
        (.inr (.outer nq)) st.1 st.2).trans <|
      (congrArg (PMF.map _) (ProbOracleComp.runWith_map _
        (fun res : AuthGMWNetR × AuthGMWSimWordState n =>
          ((.inr (.inl res.1) : AuthGMWRealR n), res.2))
        (simNetWord κ (cap κ) C nq st.1) st.2)).trans (PMF.map_comp _ _ _)
    have hR : Machine.closeEval (((SimMachine n cap κ C).handle
        (.inr (.inr (.outer nq)))).run (simWordRep n cap κ C st)) =
        (AuthGMWSim.simRun cap C
          (AuthGMWSim.simNet κ (cap κ) C nq ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)))
          st.2).map fun ((rep, s'), sF') =>
            (.inr (.inl rep), ((s', sF') : (SimMachine n cap κ C).State)) :=
      AuthGMWSim.closeEval_ideal_net cap κ C nq
        ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2
    dsimp only [StepSim]; rw [hL, hR]; refine ⟨fun _ _ h => ?_, ?_⟩
    · obtain ⟨⟨⟨r, sW'⟩, sF'⟩, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact ⟨allOut_simNetWord_pairWF κ (cap κ) C nq hst.1 (r, sW')
          (ProbOracleComp.mem_support_of_mem _ hmem),
        simRun_preserves_cap cap C _ hst.2 hmem⟩
    · exact (PMF.map_comp _ _ _).trans (simRun_simNetWord_map cap κ C nq st.1 hst.2)
  · exact Fin.cases (fun subQ => execMachine_step_sub_mh cap κ C subQ st hst)
      (fun e subQ => execMachine_step_sub_pair cap κ C e subQ st hst) j subQ

end AuthGMWSimWordState

/-- Exact UC execution equivalence between `authGMWSimWord n cap` and `authGMWSim n cap` against
`fAuthGMW n cap`, for every party count `n : ℕ` (including `n = 0` and `n = 1`), capacity schedule
`cap`, static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input
`z`. -/
theorem eval_exec_authGMWSimWord_eq (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMW n cap).toProtocol (authGMWSimWord n cap) C Z κ z).eval =
      (exec (fAuthGMW n cap).toProtocol (authGMWSim n cap) C Z κ z).eval := by
  let init₁ : (AuthGMWSimWordState.SimWordMachine n cap κ C).State :=
    (AuthGMWSimWordState.init n κ (cap κ) C, ({ cap := cap κ } : AuthGMWState n))
  let init₂ : (AuthGMWSimWordState.SimMachine n cap κ C).State :=
    (AuthGMWSim.initState n κ (cap κ) C, ({ cap := cap κ } : AuthGMWState n))
  have hinit₁ : (AuthGMWSimWordState.SimWordMachine n cap κ C).init.eval = PMF.pure init₁ := by
    simp only [init₁, AuthGMWSimWordState.SimWordMachine, execMachine, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, authGMWSimWord, fAuthGMW, IdealFunctionality.toProtocol,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hinit₂ : (AuthGMWSimWordState.SimMachine n cap κ C).init.eval = PMF.pure init₂ :=
    AuthGMWSim.eval_ideal_init cap κ C
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hinit₁, hinit₂, PMF.pure_bind, PMF.pure_bind, Machine.closeEval_runFrom,
    Machine.closeEval_runFrom]
  refine (ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((AuthGMWSimWordState.SimWordMachine n cap κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((AuthGMWSimWordState.SimMachine n cap κ C).handle q).run st))
    (AuthGMWSimWordState.simWordRep n cap κ C) (AuthGMWSimWordState.simWordInv n cap κ C)
    (fun q st h => (AuthGMWSimWordState.execMachine_authGMWSimWord_step cap κ C q st h).1)
    (fun q st h => (AuthGMWSimWordState.execMachine_authGMWSimWord_step cap κ C q st h).2)
    (Z κ z) init₁ ⟨AuthGMWSimWordState.pairWF_init n κ (cap κ) C, rfl⟩).trans ?_
  rw [show AuthGMWSimWordState.simWordRep n cap κ C init₁ = init₂ from
    Prod.ext (AuthGMWSimWordState.toSimState_init n κ (cap κ) C) rfl]

/-- Exact UC execution equivalence between `(fAuthGMWWord n cap, authGMWSimWord n cap)` and
`(fAuthGMW n cap, authGMWSim n cap)` for every party count `n : ℕ` (including `n = 0` and `n = 1`),
capacity schedule `cap`, static corruption set `C`, environment `Z`, security parameter `κ`, and
auxiliary input `z`. -/
theorem eval_exec_fAuthGMWWord_authGMWSimWord_eq (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord n cap).toProtocol (authGMWSimWord n cap) C Z κ z).eval =
      (exec (fAuthGMW n cap).toProtocol (authGMWSim n cap) C Z κ z).eval :=
  (eval_exec_fAuthGMWWord_eq n cap (authGMWSimWord n cap) C Z κ z).trans
    (eval_exec_authGMWSimWord_eq n cap C Z κ z)

/-! ### Checked boundary witness -/

/- Boundary `n = 0`: both `eval_exec_authGMWSimWord_eq` and
`eval_exec_fAuthGMWWord_authGMWSimWord_eq` hold with empty party set. -/
private example
    (Z : Environment 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWRealQ 0) (AuthGMWRealR 0)) :
    (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSimWord 0 fun _ => 0) ∅ Z 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSim 0 fun _ => 0) ∅ Z 0 []).eval ∧
    (exec (fAuthGMWWord 0 fun _ => 0).toProtocol (authGMWSimWord 0 fun _ => 0) ∅ Z 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSim 0 fun _ => 0) ∅ Z 0 []).eval :=
  ⟨eval_exec_authGMWSimWord_eq 0 _ ∅ Z 0 [],
    eval_exec_fAuthGMWWord_authGMWSimWord_eq 0 _ ∅ Z 0 []⟩

end Cslib.Crypto.Protocols.UC

end
