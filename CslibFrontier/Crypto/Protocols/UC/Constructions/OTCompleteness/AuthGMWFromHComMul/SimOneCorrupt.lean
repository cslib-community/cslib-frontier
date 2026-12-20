/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.HComMulSound
import CslibFrontier.Tactic.UpdateSimp

/-!
# Single-Corrupt-Party Exact Zero-Error Simulation for `authGMW2Protocol`

Proves exact zero-error UC execution equality between `authGMW2Protocol cap` (in the
`fHComMul`-hybrid model against `dummyAdversary`) and `(fAuthGMW 2 cap).toProtocol` (with
`authGMW2Sim cap`) whenever exactly one party is statically corrupted (`h ∉ C` and `1 - h ∈ C`),
covering both `C = {0}` and `C = {1}` in a single unified deterministic bisimulation in this
library's call-bounded, static-corruption, pull-based UC port model (adapting [Canetti2020],
Section 4; budgets count oracle calls and private coin draws only, with unbounded local
computation, and no `Adversary.IsPPT`, `Computational.EmulatesOn`, or polynomial-time ITM UC
implication is claimed, not yet `Realizes` or `Emulates`). Both-honest
(`eval_exec_authGMW2_bothHonest`), both-corrupt (`eval_exec_authGMW2_bothCorrupt`), and honest-run
completeness (`eval_exec_authGMW2HonestEnv`) live in sibling modules; composed `Realizes` is
tracked by #1212.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2_oneCorrupt`: exact distributional equality between
  real and ideal executions whenever `h ∉ C` and `1 - h ∈ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open AuthGMW2OC

/-! ### Private `Sim.lean` adapter helpers -/

private theorem fin2_sub_sub (i : Fin 2) : 1 - (1 - i) = i := by fin_cases i <;> rfl

private theorem fin2_sub_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

private theorem fin2_eq_or_sub (i k : Fin 2) : k = i ∨ k = 1 - i := by
  fin_cases i <;> fin_cases k <;> simp

private theorem bankPubEq_refl (b : HComState) : HComState.PubEq b b :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

private theorem slotZero_ne_share (w : ℕ) : agmwSlotZero ≠ agmwSlotShare w := by
  dsimp only [agmwSlotZero, agmwSlotShare]
  omega

private theorem slotZero_ne_locAnd (w : ℕ) : agmwSlotZero ≠ agmwSlotLocAnd w := by
  dsimp only [agmwSlotZero, agmwSlotLocAnd]
  omega

private theorem slotShare_ne_locAnd (u w : ℕ) : agmwSlotShare u ≠ agmwSlotLocAnd w := by
  dsimp only [agmwSlotShare, agmwSlotLocAnd]
  omega

private theorem slotMulAB_ne_share (u w : ℕ) : agmwSlotMulAB u ≠ agmwSlotShare w := by
  dsimp only [agmwSlotMulAB, agmwSlotShare]
  omega

private theorem slotMulBA_ne_share (u w : ℕ) : agmwSlotMulBA u ≠ agmwSlotShare w := by
  dsimp only [agmwSlotMulBA, agmwSlotShare]
  omega

private theorem slotShare_ne {u w : ℕ} (h : u ≠ w) : agmwSlotShare u ≠ agmwSlotShare w := by
  dsimp only [agmwSlotShare]
  omega

private theorem slotLocAnd_ne {u w : ℕ} (h : u ≠ w) : agmwSlotLocAnd u ≠ agmwSlotLocAnd w := by
  dsimp only [agmwSlotLocAnd]
  omega

private theorem mulAB_ne_mulBA (u w : ℕ) : agmwMulAB u ≠ agmwMulBA w := by
  dsimp only [agmwMulAB, agmwMulBA]
  omega

private theorem mulAB_ne {u w : ℕ} (h : u ≠ w) : agmwMulAB u ≠ agmwMulAB w := by
  dsimp only [agmwMulAB]
  omega

private theorem mulBA_ne {u w : ℕ} (h : u ≠ w) : agmwMulBA u ≠ agmwMulBA w := by
  dsimp only [agmwMulBA]
  omega

private theorem mulPad_ne_mulAB (w₁ : ℕ) (r : Fin 2) (w₂ : ℕ) :
    agmwMulPad w₁ r ≠ agmwMulAB w₂ := by
  have := r.isLt
  dsimp only [agmwMulPad, agmwMulAB]
  omega

private theorem mulPad_ne_mulBA (w₁ : ℕ) (r : Fin 2) (w₂ : ℕ) :
    agmwMulPad w₁ r ≠ agmwMulBA w₂ := by
  have := r.isLt
  dsimp only [agmwMulPad, agmwMulBA]
  omega

private theorem mulPad_ne {w₁ w₂ : ℕ} {r₁ r₂ : Fin 2} (h : ¬ (w₁ = w₂ ∧ r₁ = r₂)) :
    agmwMulPad w₁ r₁ ≠ agmwMulPad w₂ r₂ := fun e => by
  have := r₁.isLt
  have := r₂.isLt
  dsimp only [agmwMulPad] at e
  exact h ⟨by omega, Fin.ext (by omega)⟩

private theorem stepInput_proveAnd_eq {hm : HComMulState} {i : Fin 2} {idA idB idD : ℕ}
    (hh : bitsAndHolds (agmwBank hm i).bits idA idB idD = true) :
    (hm.stepInput i (.proveAnd idA idB idD)).2 = agmwSimProveAnd i idA idB idD hm := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HComAndState.andHolds, agmwSimProveAnd]
  simp only [agmwBank] at hh
  simp only [hh, Bool.and_true, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem cap_simProveAnd (hm : HComMulState) (i : Fin 2) (a b d : ℕ) :
    (agmwSimProveAnd i a b d hm).cap = hm.cap := by
  dsimp only [agmwSimProveAnd]
  split <;> rfl

private theorem match_started_upd_and_none {α : Type} {st : ℕ → Bool}
    {cmd : ℕ → Option (AuthGMWWireOp 2)} (f : ℕ → ℕ → ℕ → α) {w : ℕ} {op : AuthGMWWireOp 2}
    (hcmd : cmd w = some op) (hno : agmwAsAnd op = none) (w' : ℕ) :
    (match Function.update st w true w', cmd w' with
      | true, some (.gate (.and a b)) => some (f w' a b)
      | _, _ => none) =
    (match st w', cmd w' with
      | true, some (.gate (.and a b)) => some (f w' a b)
      | _, _ => none) := by
  by_cases hw' : w' = w
  · subst hw'
    rcases op with _ | (_ | _ | _ | _) <;> simp [hcmd, agmwAsAnd] at hno ⊢
  · simp [hw']

private theorem mul_simProveAnd_setBit (hm : HComMulState) (i k : Fin 2) (a b d s : ℕ)
    (v : Bool) : (agmwSimProveAnd i a b d (hm.setBankBit k s v)).mulSlots = hm.mulSlots := by
  rw [agmw_mul_simProveAnd]
  rfl

private theorem reqMul_mulSlots_frame {hm : HComMulState} {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hmId : mId < hm.cap) (hsp : sp.inBounds hm.cap = true)
    (hnone : (hm.mulSlots mId).req i = none) :
    (hm.stepInput i (.reqMul mId sp)).2.cap = hm.cap ∧
      ∀ m, ((hm.stepInput i (.reqMul mId sp)).2.mulSlots m).shares = (hm.mulSlots m).shares ∧
        ((hm.stepInput i (.reqMul mId sp)).2.mulSlots m).delivered =
          (hm.mulSlots m).delivered ∧
        ((hm.stepInput i (.reqMul mId sp)).2.mulSlots m).req i =
          if m = mId then some sp else (hm.mulSlots m).req i := by
  rw [agmw_stepInput_reqMul_eq hmId hsp hnone]
  refine ⟨rfl, fun m => ?_⟩
  by_cases he : m = mId <;> simp [HComMulState.setMul, he]

private theorem extractMulShare_some {hm : HComMulState} {i : Fin 2} {mId : ℕ} {b : Bool}
    (h : agmwExtractMulShare (hm.stepInput i (.queryMul mId)).1 = some b) :
    mId < hm.cap ∧ (hm.mulSlots mId).delivered i = true ∧
      ∃ uv, (hm.mulSlots mId).shares = some uv ∧ agmwPickShare i uv = b := by
  dsimp only [HComMulState.stepInput] at h
  by_cases hlt : mId < hm.cap
  · simp only [hlt, ↓reduceIte] at h
    by_cases hd : (hm.mulSlots mId).delivered i = true
    · simp only [hd, ↓reduceIte] at h
      rcases hs : (hm.mulSlots mId).shares with _ | ⟨u, v⟩
      · simp [hs, agmwExtractMulShare] at h
      · simp only [hs, agmwExtractMulShare, Option.some.injEq] at h
        exact ⟨hlt, hd, (u, v), rfl, h⟩
    · simp only [ite_eq_right hd] at h
      split_ifs at h <;> simp [agmwExtractMulShare] at h
  · simp [hlt, agmwExtractMulShare] at h

private theorem extractOpened_some {hm : HComMulState} {i : Fin 2} {ids : List ℕ} {d : Bool}
    (h : agmwExtractOpened (hm.stepInput i (.queryOpen ids)).1 = some d) :
    (agmwBank hm (1 - i)).openDelivered ids = true ∧
      (agmwBank hm (1 - i)).opened ids = some d := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver] at h
  by_cases hlt : ids.all (· < hm.cap) = true
  · simp only [hlt, ↓reduceIte] at h
    by_cases hd : (hm.hcomAnd.hcom.bank (1 - i)).openDelivered ids = true
    · simp only [hd, ↓reduceIte] at h
      cases ho : (hm.hcomAnd.hcom.bank (1 - i)).opened ids with
      | none => simp [ho, agmwExtractOpened] at h
      | some v =>
        simp only [ho, Option.map_some, HComOutput.toAnd, HComAndOutput.toMul, agmwExtractOpened,
          Option.some.injEq] at h
        exact ⟨hd, by simpa [agmwBank, h] using ho⟩
    · simp only [ite_eq_right hd] at h
      split_ifs at h <;> simp [agmwExtractOpened, HComOutput.toAnd, HComAndOutput.toMul] at h
  · simp [hlt, agmwExtractOpened] at h

private theorem queryCommit_some {hm : HComMulState} {i : Fin 2} {id : ℕ}
    (h : (hm.stepInput i (.queryCommit id)).1 = some (.committed id)) :
    (agmwBank hm (1 - i)).comDelivered id = true := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver] at h
  by_cases hlt : id < hm.cap
  · simp only [hlt, ↓reduceIte] at h
    by_cases hd : (hm.hcomAnd.hcom.bank (1 - i)).comDelivered id = true
    · exact hd
    · simp only [ite_eq_right hd] at h
      split_ifs at h <;> simp [HComOutput.toAnd, HComAndOutput.toMul] at h
  · simp [hlt] at h

private theorem queryAnd_some {hm : HComMulState} {i : Fin 2} {idA idB idD : ℕ}
    (h : (hm.stepInput i (.queryAnd idA idB idD)).1 =
      some (.andVerified (1 - i) idA idB idD)) :
    hm.hcomAnd.andSlots (1 - i) idD = .verified idA idB := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput] at h
  by_cases hlt : (decide (idA < hm.cap) && decide (idB < hm.cap) && decide (idD < hm.cap)) = true
  · simp only [hlt, ↓reduceIte] at h
    cases ha : hm.hcomAnd.andSlots (1 - i) idD with
    | verified a b =>
      simp only [ha] at h
      by_cases hab : (decide (a = idA) && decide (b = idB)) = true
      · obtain ⟨rfl, rfl⟩ := by simpa using hab
        rfl
      · simp only [ite_eq_right hab] at h
        split_ifs at h <;> simp [HComAndOutput.toMul] at h
    | aborted => simp [ha, HComAndOutput.toMul] at h
    | idle | pending _ _ =>
      simp only [ha] at h
      split_ifs at h <;> simp [HComAndOutput.toMul] at h
  · simp [hlt] at h

private theorem mulPubEq_checkPeer {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) :
    agmwCheckPeerPure i s₁ w op = agmwCheckPeerPure i s₂ w op := by
  dsimp only [agmwCheckPeerPure]
  rcases agmwAsAnd op with _ | ⟨w₁, w₂⟩
  · rcases agmwGateOpen (1 - i) w op with _ | ⟨ids, exp⟩
    · dsimp only
      rw [h.queryCommit_eq]
    · dsimp only
      rw [h.queryOpen_eq]
  · dsimp only
    rw [h.queryAnd_eq, h.queryOpen_eq]

private theorem localShare_congr {i : Fin 2} {iv : ℕ → Option Bool} {sh₁ sh₂ : ℕ → Bool}
    {w : ℕ} {op : AuthGMWWireOp 2} (hd : ∀ u ∈ op.deps, sh₁ u = sh₂ u) :
    agmwLocalShare i iv sh₁ w op = agmwLocalShare i iv sh₂ w op := by
  cases op with
  | input _ => rfl
  | gate g =>
    cases g with
    | const _ | and _ _ => rfl
    | not w₁ => simp [agmwLocalShare, hd w₁ (by simp [AuthGMWWireOp.deps])]
    | xor w₁ w₂ =>
      simp [agmwLocalShare, hd w₁ (by simp [AuthGMWWireOp.deps]),
        hd w₂ (by simp [AuthGMWWireOp.deps])]

private theorem eval_run_eq_of_det_rel {ιE α : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (s₁₀ : M₁.State) (s₂₀ : M₂.State)
    (R : M₁.State → M₂.State → Prop)
    (hinit₁ : M₁.init.eval = PMF.pure s₁₀)
    (hinit₂ : M₂.init.eval = PMF.pure s₂₀)
    (hR0 : R s₁₀ s₂₀)
    (hstep : ∀ q s₁ s₂, R s₁ s₂ →
      ∃ r s₁' s₂',
        Machine.closeEval ((M₁.handle q).run s₁) = PMF.pure (r, s₁') ∧
        Machine.closeEval ((M₂.handle q).run s₂) = PMF.pure (r, s₂') ∧
        R s₁' s₂')
    (prog : ProbOracleComp E α) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  have hrun : ∀ (p : ProbOracleComp E α) s₁ s₂, R s₁ s₂ →
      (Machine.closeEval (M₁.runFrom p s₁)).map Prod.fst =
        (Machine.closeEval (M₂.runFrom p s₂)).map Prod.fst := by
    intro p
    induction p using OracleComp.induction with
    | pure a =>
      intro s₁ s₂ _
      change (PMF.pure (a, s₁)).map Prod.fst = (PMF.pure (a, s₂)).map Prod.fst
      rw [PMF.pure_map, PMF.pure_map]
    | query_bind q cont ih =>
      intro s₁ s₂ hR
      simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, Machine.runFrom_call,
        Machine.closeEval_bind, PMF.map_bind]
      rcases q with k | e
      · simp only [Machine.closeEval_handler_coin M₁, Machine.closeEval_handler_coin M₂,
          PMF.bind_bind, PMF.pure_bind]
        exact congrArg _ (funext fun x => ih x s₁ s₂ hR)
      · obtain ⟨r, s₁', s₂', h1, h2, hR'⟩ := hstep e s₁ s₂ hR
        change (Machine.closeEval ((M₁.handle e).run s₁)).bind _ =
          (Machine.closeEval ((M₂.handle e).run s₂)).bind _
        rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
        exact ih r s₁' s₂' hR'
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, hinit₁, hinit₂,
    PMF.pure_bind, PMF.pure_bind]
  exact hrun prog s₁₀ s₂₀ hR0

/-! ### Small `Fin 2` and `OneInv` definitions -/

private theorem fin2_eq_of_notMem {C : Finset (Fin 2)} {h i : Fin 2}
    (hc : 1 - h ∈ C) (hi : i ∉ C) : i = h := by
  rcases fin2_eq_or_sub h i with rfl | rfl
  · rfl
  · exact (hi hc).elim

private theorem fin2_eq_sub_of_mem {C : Finset (Fin 2)} {h i : Fin 2}
    (hh : h ∉ C) (hi : i ∈ C) : i = 1 - h := by
  rcases fin2_eq_or_sub h i with rfl | rfl
  · exact (hh hi).elim
  · rfl

private theorem localShare_congr_inVal {i : Fin 2} {iv₁ iv₂ : ℕ → Option Bool} {sh : ℕ → Bool}
    {w : ℕ} {op : AuthGMWWireOp 2} (h : iv₁ w = iv₂ w) :
    agmwLocalShare i iv₁ sh w op = agmwLocalShare i iv₂ sh w op := by
  cases op with
  | input _ => simp [agmwLocalShare, h]
  | gate g => cases g <;> rfl

private structure PartyCtrlEq (pR pS : AGMWPartyState) : Prop where
  zero_eq : pR.zeroCommitted = pS.zeroCommitted
  started_eq : pR.started = pS.started
  shCom_eq : pR.shareCommitted = pS.shareCommitted
  ready_eq : pR.ready = pS.ready
  openStarted_eq : pR.openStarted = pS.openStarted
  openSent_eq : pR.openSent = pS.openSent
  opened_isSome : ∀ w, (pR.opened w).isSome = (pS.opened w).isSome
  aborted_eq : pR.aborted = pS.aborted
  cmd_of_started : ∀ w, pR.started w = true → pS.wireCmd w = pR.wireCmd w

private theorem PartyCtrlEq.startWire {pR pS : AGMWPartyState} (hctrl : PartyCtrlEq pR pS)
    {w : ℕ} {op : AuthGMWWireOp 2} (hcmd : pR.wireCmd w = some op) :
    PartyCtrlEq { pR with started := Function.update pR.started w true }
      { pS with wireCmd := Function.update pS.wireCmd w (some op),
                started := Function.update pS.started w true } :=
  { hctrl with
    started_eq := by simp [hctrl.started_eq]
    cmd_of_started := fun w' hs => by
      by_cases hw' : w' = w <;> simp_all [hctrl.cmd_of_started] }

private theorem p_started_cmd_upd {pR : AGMWPartyState}
    (hp : ∀ w, pR.started w = true →
      ∃ op, pR.wireCmd w = some op ∧ ∀ u ∈ op.deps, pR.ready u = true)
    {w : ℕ} {op : AuthGMWWireOp 2} (hcmd : pR.wireCmd w = some op)
    (hdeps : ∀ u ∈ op.deps, pR.ready u = true) :
    ∀ w', Function.update pR.started w true w' = true →
      ∃ op', pR.wireCmd w' = some op' ∧ ∀ u ∈ op'.deps, pR.ready u = true := fun w' hs => by
  by_cases hw' : w' = w
  · subst hw'
    exact ⟨op, hcmd, hdeps⟩
  · exact hp w' (by simpa [hw'] using hs)

private structure OneInv (c : ℕ) (C : Finset (Fin 2)) (h : Fin 2)
    (pR : AGMWPartyState) (hm : HComMulState) (pS : AGMWPartyState) (hmS : HComMulState)
    (sF : AuthGMWState 2) : Prop where
  hm_sound : HMSound c C hm
  hmS_out : HMOutSound hmS
  pub : AGMWMulPubEq hm hmS
  corrupt_bank : agmwBank hm (1 - h) = agmwBank hmS (1 - h)
  corrupt_mul : CorruptMulEq (1 - h) hm hmS
  ctrl : PartyCtrlEq pR pS
  f_cap : sF.cap = c
  f_cmd : ∀ w, pR.wireCmd w = sF.wireCmd w h
  f_inVal : ∀ w, pR.inputVal w = sF.inputVal w h
  f_inVal_some : ∀ w, sF.wireCmd w h = some (.input h) → (sF.inputVal w h).isSome = true
  f_openVote : ∀ w r, pR.openVote w r = sF.openVote w r h
  f_ready : ∀ w, pR.ready w = (sF.wires w).isSome
  f_opened : ∀ w, pR.opened w = if sF.opened w h then sF.wires w else none
  f_opened_wire : ∀ w, sF.opened w h = true → (sF.wires w).isSome = true
  f_aborted : pR.aborted = sF.aborted
  f_corrupt_cmd : ∀ w, pR.ready w = false → sF.wireCmd w (1 - h) = none
  p_ready_lt : ∀ w, pR.ready w = true → w < c ∧ pR.shareCommitted w = true
  p_shCom_started : ∀ w, pR.shareCommitted w = true → pR.started w = true
  p_started_cmd : ∀ w, pR.started w = true →
    ∃ op, pR.wireCmd w = some op ∧ ∀ u ∈ op.deps, pR.ready u = true
  p_openStarted : ∀ w r, pR.openStarted w r = true →
    pR.ready w = true ∧ pR.openVote w r = true ∧ pR.zeroCommitted = true
  h_zero : (agmwBank hm h).bits agmwSlotZero = if pR.zeroCommitted then some false else none
  h_share : ∀ w, (agmwBank hm h).bits (agmwSlotShare w) =
    if pR.shareCommitted w then some (pR.share w) else none
  h_locAnd : ∀ w, (agmwBank hm h).bits (agmwSlotLocAnd w) =
    match pR.started w, pR.wireCmd w with
    | true, some (.gate (.and w₁ w₂)) => some (pR.share w₁ && pR.share w₂)
    | _, _ => none
  h_req : ∀ mId sp, (hm.mulSlots mId).req h = some sp →
    IsMulOutSlot (if h = 0 then sp.idU else sp.idV)
  h_req_ab : ∀ w, (hm.mulSlots (agmwMulAB w)).req h =
    match pR.started w, pR.wireCmd w with
    | true, some (.gate (.and w₁ w₂)) => some (agmwSpecAB w w₁ w₂)
    | _, _ => none
  h_req_ba : ∀ w, (hm.mulSlots (agmwMulBA w)).req h =
    match pR.started w, pR.wireCmd w with
    | true, some (.gate (.and w₁ w₂)) => some (agmwSpecBA w w₁ w₂)
    | _, _ => none
  h_req_pad : ∀ w r, (hm.mulSlots (agmwMulPad w r)).req h =
    if pR.openStarted w r then some (agmwSpecPad w r) else none
  h_shCom_val : ∀ w, pR.shareCommitted w = true → ∀ op, pR.wireCmd w = some op →
    match agmwAsAnd op with
    | none => pR.share w = agmwLocalShare h pR.inputVal pR.share w op
    | some (w₁, w₂) =>
      ∃ uv1 uv2,
        (hm.mulSlots (agmwMulAB w)).delivered h = true ∧
        (hm.mulSlots (agmwMulAB w)).shares = some uv1 ∧
        (hm.mulSlots (agmwMulBA w)).delivered h = true ∧
        (hm.mulSlots (agmwMulBA w)).shares = some uv2 ∧
        pR.share w = ((pR.share w₁ && pR.share w₂) ^^ agmwPickShare h uv1 ^^ agmwPickShare h uv2)
  ready_share : ∀ w v, sF.wires w = some v →
    ∃ sj, (agmwBank hm (1 - h)).bits (agmwSlotShare w) = some sj ∧ (pR.share w ^^ sj) = v

private abbrev OneRel (c : ℕ) (C : Finset (Fin 2)) (h : Fin 2)
    (sR : AGMWRealState) (sI : AGMWIdealState) : Prop :=
  OneInv c C h (sR.1 h) sR.2 (sI.1.party h) sI.1.hm sI.2

private theorem oneInv_init (c : ℕ) (C : Finset (Fin 2)) (h : Fin 2) :
    OneRel c C h ((fun _ => {}), HComMulState.init (6 * c + 1) C)
      (AGMWSimState.init c C, { cap := c }) :=
  { hm_sound := ⟨rfl, fun _ => rfl,
      by simp [agmwBank, HComMulState.init, HComAndState.init, HCom2State.init],
      by simp [agmwBank, HComMulState.init, HComAndState.init, HCom2State.init],
      by simp [HComMulState.init, HComAndState.init],
      by simp [HComMulState.init], by simp [HMOutSound, HComMulState.init],
      by simp [HComMulState.init]⟩
    hmS_out := by simp [HMOutSound, AGMWSimState.init, HComMulState.init]
    pub := ⟨rfl, fun _ => bankPubEq_refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩
    corrupt_bank := rfl, corrupt_mul := by simp [CorruptMulEq, HComMulState.init]
    ctrl := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, by simp⟩
    f_cap := rfl, f_cmd := fun _ => rfl, f_inVal := fun _ => rfl, f_inVal_some := by simp
    f_openVote := fun _ _ => rfl, f_ready := fun _ => rfl, f_opened := fun _ => rfl
    f_opened_wire := by simp, f_aborted := rfl, f_corrupt_cmd := fun _ _ => rfl
    p_ready_lt := by simp, p_shCom_started := by simp, p_started_cmd := by simp
    p_openStarted := by simp, h_zero := rfl, h_share := fun _ => rfl, h_locAnd := fun _ => rfl
    h_req := by simp [HComMulState.init], h_req_ab := fun _ => rfl, h_req_ba := fun _ => rfl
    h_req_pad := fun _ _ => rfl, h_shCom_val := by simp, ready_share := by simp }

/-! ### Shared `OneInv` helpers -/

section Helpers

variable {c : ℕ} {C : Finset (Fin 2)} {h : Fin 2}
  {pR pS : AGMWPartyState} {hm hmS : HComMulState} {sF : AuthGMWState 2}

private theorem OneInv.hmS_cap (hI : OneInv c C h pR hm pS hmS sF) (i : Fin 2) :
    (agmwBank hmS i).cap = 6 * c + 1 :=
  (hI.pub.bank_eq i).cap_eq.symm.trans (hI.hm_sound.cap_eq i)

private theorem OneInv.hmS_bits_none (hI : OneInv c C h pR hm pS hmS sF) {i : Fin 2} {id : ℕ}
    (hn : (agmwBank hm i).bits id = none) : (agmwBank hmS i).bits id = none := by
  have his := (hI.pub.bank_eq i).bits_rel id
  rw [hn] at his
  exact Option.not_isSome_iff_eq_none.mp (by simp [← his])

private theorem OneInv.not_ready_of_not_shCom (hI : OneInv c C h pR hm pS hmS sF) {w : ℕ}
    (hnsc : pR.shareCommitted w = false) : pR.ready w = false := by
  cases hr : pR.ready w with
  | false => rfl
  | true =>
    have := (hI.p_ready_lt w hr).2
    rw [hnsc] at this
    cases this

private theorem not_ready_ne {pR : AGMWPartyState} {w u : ℕ}
    (hnr : pR.ready w = false) (hu : pR.ready u = true) : u ≠ w := fun e => by
  rw [e, hnr] at hu
  cases hu

private theorem OneInv.mul_info (hI : OneInv c C h pR hm pS hmS sF) {mId : ℕ} {uv : Bool × Bool}
    {sp : MulSpec} (hd : (hm.mulSlots mId).delivered h = true)
    (hsh : (hm.mulSlots mId).shares = some uv) (hrh : (hm.mulSlots mId).req h = some sp) :
    (agmwBank hm 0).bits sp.idU = some uv.1 ∧ (agmwBank hm 1).bits sp.idV = some uv.2 ∧
      ∃ a b, (agmwBank hm 0).bits sp.idA = some a ∧ (agmwBank hm 1).bits sp.idB = some b ∧
        (uv.1 ^^ uv.2) = (a && b) := by
  obtain ⟨_, _, hr0', hsh', hb0, hb1⟩ := hI.hm_sound.mul_deliv mId h hd
  obtain ⟨sp'', a, b, hr0'', hr1'', ha, hb, hxm⟩ := hI.hm_sound.mul_shares mId uv hsh
  rw [hsh] at hsh'
  cases hsh'
  have hsp : sp'' = sp := by fin_cases h <;> simp_all
  subst hsp
  rw [hr0''] at hr0'
  cases hr0'
  exact ⟨hb0, hb1, a, b, ha, hb, hxm⟩

private theorem OneInv.pad_eq (hI : OneInv c C h pR hm pS hmS sF) {w : ℕ} {r : Fin 2}
    {uv : Bool × Bool} (hos : pR.openStarted w r = true)
    (hd : (hm.mulSlots (agmwMulPad w r)).delivered h = true)
    (hsh : (hm.mulSlots (agmwMulPad w r)).shares = some uv) :
    uv.1 = uv.2 ∧ (agmwBank hm 0).bits (agmwSlotPad w r) = some uv.1 ∧
      (agmwBank hm 1).bits (agmwSlotPad w r) = some uv.2 := by
  have hbz : (agmwBank hm h).bits agmwSlotZero = some false := by
    simpa [(hI.p_openStarted w r hos).2.2] using hI.h_zero
  obtain ⟨hb0, hb1, a, b, ha, hb, hx⟩ := hI.mul_info hd hsh
    (by simpa [hos] using hI.h_req_pad w r)
  have hab : (a && b) = false := by
    fin_cases h <;> simp only [agmwSpecPad, Fin.zero_eta, Fin.mk_one] at ha hb hbz
    · rw [hbz] at ha
      cases ha
      simp
    · rw [hbz] at hb
      cases hb
      simp
  rw [hab] at hx
  exact ⟨by simpa using hx, hb0, hb1⟩

private theorem OneInv.pad_extract (hI : OneInv c C h pR hm pS hmS sF) {w : ℕ} {r : Fin 2}
    {pad : Bool} (hos : pR.openStarted w r = true)
    (hmR : agmwExtractMulShare (hm.stepInput h (.queryMul (agmwMulPad w r))).1 = some pad) :
    ∃ uv, (hm.mulSlots (agmwMulPad w r)).shares = some uv ∧
      agmwPickShare (1 - h) uv = pad ∧
      ∀ k : Fin 2, (agmwBank hm k).bits (agmwSlotPad w r) = some pad := by
  obtain ⟨_, hdR, uv, hshR, hpk⟩ := extractMulShare_some hmR
  obtain ⟨huvEq, hbp0, hbp1⟩ := hI.pad_eq hos hdR hshR
  refine ⟨uv, hshR, ?_, fun k => ?_⟩
  · fin_cases h <;> simp_all [agmwPickShare]
  · fin_cases k <;> fin_cases h <;> simp_all [agmwPickShare]

private theorem OneInv.locAnd_share_upd (hI : OneInv c C h pR hm pS hmS sF) {w w' : ℕ} (sh : Bool)
    (hnr : pR.ready w = false) :
    (match pR.started w', pR.wireCmd w' with
      | true, some (.gate (.and a b)) =>
        some (Function.update pR.share w sh a && Function.update pR.share w sh b)
      | _, _ => none) =
    (match pR.started w', pR.wireCmd w' with
      | true, some (.gate (.and a b)) => some (pR.share a && pR.share b)
      | _, _ => none) := by
  cases hs' : pR.started w' with
  | false => rfl
  | true =>
    rcases hc' : pR.wireCmd w' with _ | (_ | (_ | _ | _ | ⟨a, b⟩)) <;> dsimp only
    obtain ⟨_, hop', hd'⟩ := hI.p_started_cmd w' hs'
    rw [hc'] at hop'
    cases hop'
    have hna : a ≠ w := fun e => by
      have := hd' a (by simp [AuthGMWWireOp.deps])
      rw [e, hnr] at this
      cases this
    have hnb : b ≠ w := fun e => by
      have := hd' b (by simp [AuthGMWWireOp.deps])
      rw [e, hnr] at this
      cases this
    simp [hna, hnb]

private theorem OneInv.shCom_val_share_upd (hI : OneInv c C h pR hm pS hmS sF) {w w' : ℕ}
    (sh : Bool) (hnr : pR.ready w = false) (hw' : w' ≠ w) (hsc : pR.shareCommitted w' = true)
    (op' : AuthGMWWireOp 2) (hop' : pR.wireCmd w' = some op') :
    let sh' := Function.update pR.share w sh
    match agmwAsAnd op' with
    | none => sh' w' = agmwLocalShare h pR.inputVal sh' w' op'
    | some (a, b) =>
      ∃ uv1 uv2, (hm.mulSlots (agmwMulAB w')).delivered h = true ∧
        (hm.mulSlots (agmwMulAB w')).shares = some uv1 ∧
        (hm.mulSlots (agmwMulBA w')).delivered h = true ∧
        (hm.mulSlots (agmwMulBA w')).shares = some uv2 ∧
        sh' w' = ((sh' a && sh' b) ^^ agmwPickShare h uv1 ^^ agmwPickShare h uv2) := by
  have hne : ∀ u, pR.ready u = true → u ≠ w := fun u hu => not_ready_ne hnr hu
  obtain ⟨_, hc', hd'⟩ := hI.p_started_cmd w' (hI.p_shCom_started w' hsc)
  rw [hop'] at hc'
  cases hc'
  have hv := hI.h_shCom_val w' hsc op' hop'
  dsimp only
  rcases ha : agmwAsAnd op' with _ | ⟨a, b⟩
  · simp only [ha] at hv
    rw [Function.update_of_ne hw']
    exact hv.trans (localShare_congr fun u hu =>
      (Function.update_of_ne (hne u (hd' u hu)) _ _).symm)
  · have := agmwAsAnd_eq_some_iff.mp ha
    subst this
    simpa [agmwAsAnd, hw', hne a (hd' a (by simp [AuthGMWWireOp.deps])),
      hne b (hd' b (by simp [AuthGMWWireOp.deps]))] using hv

private theorem OneInv.corrupt_open_deliver (hI : OneInv c C h pR hm pS hmS sF)
    {w : ℕ} (r : Fin 2) {v : Bool} (hw : w < c) (hab : pR.aborted = false)
    (hov : pR.openVote w r = true) (hv : sF.wires w = some v) :
    ((sF.onInput (1 - h) (.openTo w r)).2.onBackdoor (.deliverOpen w r)).2 =
      { sF with
        openVote := fun w' r' k =>
          if w' = w ∧ r' = r ∧ k = 1 - h then true else sF.openVote w' r' k
        opened := fun w' r' => if w' = w ∧ r' = r then true else sF.opened w' r' } := by
  have hsF1 : (sF.onInput (1 - h) (.openTo w r)).2 =
      { sF with openVote := fun w' r' k =>
          if w' = w ∧ r' = r ∧ k = 1 - h then true else sF.openVote w' r' k } := by
    simp [AuthGMWState.onInput, hI.f_cap, hw]
  rw [hsF1]
  have hvotes : ∀ k : Fin 2,
      (if w = w ∧ r = r ∧ k = 1 - h then true else sF.openVote w r k) = true := fun k => by
    rcases fin2_eq_or_sub h k with hk | hk
    · subst k
      simp [(fin2_sub_ne h).symm, ← hI.f_openVote, hov]
    · subst k
      simp
  dsimp only [AuthGMWState.onBackdoor]
  rw [ite_eq_left ⟨hI.f_cap ▸ hw, by
    rw [← hI.f_aborted, hab]
    rfl, by simp [hv], hvotes⟩]

private theorem OneInv.of_commit_cmd (hI : OneInv c C h pR hm pS hmS sF)
    {w : ℕ} {op : AuthGMWWireOp 2} {iv' : ℕ → Option Bool} {fiv' : ℕ → Fin 2 → Option Bool}
    (hnone : pR.wireCmd w = none)
    (hiv_eq : ∀ w', iv' w' = fiv' w' h)
    (hiv_ne : ∀ w', w' ≠ w → iv' w' = pR.inputVal w')
    (hiv_some : ∀ w', (if w' = w ∧ h = h then some op else sF.wireCmd w' h) = some (.input h) →
      (fiv' w' h).isSome = true) :
    OneInv c C h { pR with wireCmd := Function.update pR.wireCmd w (some op), inputVal := iv' }
      hm pS hmS
      { sF with cap := c,
                wireCmd := fun w' k => if w' = w ∧ k = h then some op else sF.wireCmd w' k,
                inputVal := fiv' } := by
  have hns : pR.started w = false := by
    cases hs : pR.started w with
    | false => rfl
    | true =>
      obtain ⟨_, hc, _⟩ := hI.p_started_cmd w hs
      rw [hnone] at hc
      cases hc
  refine { hI with
    ctrl := { hI.ctrl with
      cmd_of_started := fun w' hs => by
        have hw' : w' ≠ w := fun e => by
          rw [e, hns] at hs
          cases hs
        simpa [hw'] using hI.ctrl.cmd_of_started w' hs }
    f_cap := rfl
    f_cmd := fun w' => by by_cases hw' : w' = w <;> simp [hw', hI.f_cmd]
    f_inVal := hiv_eq, f_inVal_some := hiv_some
    f_corrupt_cmd := fun w' hr => by simp [fin2_sub_ne h, hI.f_corrupt_cmd w' hr]
    p_started_cmd := fun w' hs => by
      have hw' : w' ≠ w := fun e => by
        rw [e, hns] at hs
        cases hs
      simpa [hw'] using hI.p_started_cmd w' hs
    h_locAnd := fun w' => by
      by_cases hw' : w' = w <;> simpa [hw', hns] using hI.h_locAnd w'
    h_req_ab := fun w' => by
      by_cases hw' : w' = w <;> simpa [hw', hns] using hI.h_req_ab w'
    h_req_ba := fun w' => by
      by_cases hw' : w' = w <;> simpa [hw', hns] using hI.h_req_ba w'
    h_shCom_val := fun w' hsc op' hop' => by
      have hw' : w' ≠ w := fun e => by
        have := hI.p_shCom_started w' hsc
        rw [e, hns] at this
        cases this
      dsimp only at hop' ⊢
      rw [Function.update_of_ne hw'] at hop'
      have hv := hI.h_shCom_val w' hsc op' hop'
      cases ha : agmwAsAnd op' with
      | some _ => simpa [ha] using hv
      | none =>
        simp only [ha] at hv
        exact hv.trans (localShare_congr_inVal (hiv_ne w' hw').symm) }

/-! ### Party-port input and wire-execution steps -/

private theorem oneInv_party_input (hI : OneInv c C h pR hm pS hmS sF) (x : AuthGMWInput 2) :
    (pR.onInput c h x).1 = (sF.onInput h x).1 ∧
      OneInv c C h (pR.onInput c h x).2 hm pS hmS (sF.onInput h x).2 := by
  cases x with
  | commitInput w owner b =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput]
    rw [hI.f_cap, ← hI.f_cmd w]
    by_cases hg : w < c ∧ (pR.wireCmd w).isNone = true
    · simp only [ite_eq_left hg]
      refine ⟨trivial, hI.of_commit_cmd (Option.isNone_iff_eq_none.mp hg.2) ?_ ?_ ?_⟩
      · intro w'
        by_cases ho : h = owner <;> by_cases hw' : w' = w <;>
          simp [ho, hw', hI.f_inVal]
      · intro w' hw'
        by_cases ho : h = owner <;> simp [ho, hw']
      · intro w' hc'
        by_cases hw' : w' = w
        · subst hw'
          obtain rfl : owner = h := by simpa using hc'
          simp
        · simp only [hw', false_and, ↓reduceIte] at hc'
          by_cases ho : h = owner
          · subst ho
            simp [hw', hI.f_inVal_some w' hc']
          · simp [ho, hI.f_inVal_some w' hc']
    · simp only [ite_eq_right hg]
      exact ⟨trivial, hI⟩
  | gate w g =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput]
    rw [hI.f_cap, ← hI.f_cmd w]
    by_cases hg : w < c ∧ g.inBounds c = true ∧ (pR.wireCmd w).isNone = true
    · simp only [ite_eq_left hg]
      refine ⟨trivial, hI.of_commit_cmd (Option.isNone_iff_eq_none.mp hg.2.2) hI.f_inVal
        (fun _ _ => rfl) ?_⟩
      intro w' hc'
      by_cases hw' : w' = w
      · subst hw'
        simp at hc'
      · exact hI.f_inVal_some w' (by simpa [hw'] using hc')
    · simp only [ite_eq_right hg]
      exact ⟨trivial, hI⟩
  | openTo w r =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput]
    rw [hI.f_cap]
    by_cases hg : w < c
    · simp only [ite_eq_left hg]
      exact ⟨trivial, { hI with
        ctrl := { hI.ctrl with }, f_cap := rfl
        f_openVote := fun w' r' => by
          by_cases hwr : w' = w ∧ r' = r <;>
            simp [agmwUpd2_self, agmwUpd2_of_ne, hwr, hI.f_openVote]
        p_openStarted := fun w' r' ho => by
          obtain ⟨hr, hv, hz⟩ := hI.p_openStarted w' r' ho
          by_cases hwr : w' = w ∧ r' = r
          · rcases hwr with ⟨rfl, rfl⟩
            simp [agmwUpd2_self, hr, hz]
          · simp [agmwUpd2_of_ne _ _ hwr, hr, hv, hz] }⟩
    · simp only [ite_eq_right hg]
      exact ⟨trivial, hI⟩
  | queryWire w =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput]
    rw [hI.f_cap, hI.f_ready w, hI.f_aborted]
    split_ifs <;> exact ⟨rfl, hI⟩
  | queryOpen w =>
    dsimp only [AGMWPartyState.onInput, AuthGMWState.onInput]
    rw [hI.f_cap, hI.f_opened w, hI.f_aborted]
    cases ho : sF.opened w h with
    | false =>
      by_cases hw : w < c <;> by_cases ha : sF.aborted = true <;> simp [hw, ha, hI]
    | true =>
      simp only [↓reduceIte, hI.f_opened_wire w ho]
      split_ifs <;> exact ⟨rfl, hI⟩

private theorem oneInv_startWire_and {st : Fin 2 → AGMWPartyState} {sS : AGMWSimState}
    (hI : OneRel c C h (st, hm) (sS, sF)) {w w₁ w₂ : ℕ}
    (hw : w < c) (hns : (st h).started w = false)
    (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := 2) (.and w₁ w₂)).deps, (st h).ready u = true)
    (hcmd : (st h).wireCmd w = some (.gate (.and w₁ w₂))) :
    OneRel c C h (agmwRealStartWireBody h w (.gate (.and w₁ w₂)) st hm)
      (agmwSimStartWireBody h w (.gate (.and w₁ w₂)) sS, sF) := by
  dsimp only [OneRel] at hI
  obtain ⟨hw1, hsc1⟩ := hI.p_ready_lt w₁ (hdeps w₁ (by simp [AuthGMWWireOp.deps]))
  obtain ⟨hw2, hsc2⟩ := hI.p_ready_lt w₂ (hdeps w₂ (by simp [AuthGMWWireOp.deps]))
  have hnoneL : (agmwBank hm h).bits (agmwSlotLocAnd w) = none := by
    simpa [hns] using hI.h_locAnd w
  have hnoneLS := hI.hmS_bits_none hnoneL
  set d := (st h).share w₁ && (st h).share w₂
  let hm1 := hm.setBankBit h (agmwSlotLocAnd w) d
  let hm2 := agmwSimProveAnd h (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1
  have hand : bitsAndHolds (agmwBank hm1 h).bits (agmwSlotShare w₁) (agmwSlotShare w₂)
      (agmwSlotLocAnd w) = true := by
    simp [hm1, bank_setBit_self, bitsAndHolds, slotShare_ne_locAnd, hI.h_share, hsc1, hsc2, d]
  have hR1 :=
    agmw_stepInput_commit_eq (b := d) ((hI.hm_sound.cap_eq h) ▸ agmwSlotLocAnd_lt hw) hnoneL
  have hR2 := stepInput_proveAnd_eq hand
  have hcap2 : hm2.cap = 6 * c + 1 :=
    (cap_simProveAnd ..).trans ((hI.hm_sound.setBankBit d hnoneL).cap_eq 0)
  let hm3 := (hm2.stepInput h (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).2
  obtain ⟨hcap3, f3⟩ := reqMul_mulSlots_frame (hm := hm2) (hcap2 ▸ agmwMulAB_lt hw)
    (hcap2 ▸ agmwSpecAB_inBounds hw hw1 hw2) (by
      rw [agmw_mul_simProveAnd]
      simpa [hm1, HComMulState.setBankBit, hns] using hI.h_req_ab w)
  let hm4 := (hm3.stepInput h (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).2
  obtain ⟨_, f4⟩ := reqMul_mulSlots_frame (hm := hm3) (hcap3 ▸ hcap2 ▸ agmwMulBA_lt hw)
    (hcap3 ▸ hcap2 ▸ agmwSpecBA_inBounds hw hw1 hw2) (by
      rw [(f3 _).2.2, ite_eq_right (mulAB_ne_mulBA w w).symm, mul_simProveAnd_setBit]
      simpa [hns] using hI.h_req_ba w)
  have hbk4 : ∀ k, agmwBank hm4 k = agmwBank hm1 k := fun k => by
    dsimp only [hm4, hm3]
    rw [bank_reqMul, bank_reqMul, agmw_bank_simProveAnd]
  have hms4 (m : ℕ) : (hm4.mulSlots m).shares = (hm.mulSlots m).shares ∧
      (hm4.mulSlots m).delivered = (hm.mulSlots m).delivered :=
    ⟨by rw [(f4 m).1, (f3 m).1, mul_simProveAnd_setBit],
     by rw [(f4 m).2.1, (f3 m).2.1, mul_simProveAnd_setBit]⟩
  dsimp only [OneRel, agmwRealStartWireBody, agmwSimStartWireBody, agmwAsAnd]
  rw [hR1, hR2, show agmwSimCommit h (agmwSlotLocAnd w) sS.hm =
      sS.hm.setBankBit h (agmwSlotLocAnd w) false from
    agmw_stepInput_commit_eq ((hI.hmS_cap h) ▸ agmwSlotLocAnd_lt hw) hnoneLS,
    Function.update_self, Function.update_self]
  change OneInv c C h _ hm4 _ _ sF
  refine { hI with
    hm_sound :=
      ((hR2 ▸ (hI.hm_sound.setBankBit d hnoneL).stepInput h _).stepInput h _).stepInput h _
    hmS_out :=
      (((hI.hmS_out.setBankBit false hnoneLS).simProveAnd h _ _ _).stepInput h _).stepInput h _
    pub := pubEq_reqMul (pubEq_reqMul (pubEq_simProveAnd
      (pubEq_setBankBit hI.pub h _ d false) ..) ..) ..
    corrupt_mul := corruptMul_reqMul (corruptMul_reqMul (fun m u1 u2 h1 h2 =>
      hI.corrupt_mul m u1 u2 (mul_simProveAnd_setBit .. ▸ h1)
        (mul_simProveAnd_setBit .. ▸ h2)) h _ _) h _ _
    corrupt_bank := by
      simp only [hbk4 (1 - h), hm1, bank_reqMul, agmw_bank_simProveAnd,
        bank_setBit_ne _ (fin2_sub_ne h), hI.corrupt_bank]
    ctrl := hI.ctrl.startWire hcmd
    p_shCom_started := fun w' hsc => by
      by_cases hw' : w' = w <;> simp [hw', hI.p_shCom_started w' hsc]
    p_started_cmd := p_started_cmd_upd hI.p_started_cmd hcmd hdeps
    h_zero := by
      rw [hbk4 h, bank_setBit_self]
      simpa [slotZero_ne_locAnd] using hI.h_zero
    h_share := fun w' => by
      rw [hbk4 h, bank_setBit_self]
      simpa [slotShare_ne_locAnd] using hI.h_share w'
    h_locAnd := fun w' => by
      rw [hbk4 h, bank_setBit_self]
      by_cases hw' : w' = w
      · simp [hw', hcmd, d]
      · simpa [slotLocAnd_ne hw', hw'] using hI.h_locAnd w'
    h_req := fun m sp hrm => by
      change (hm4.mulSlots m).req h = some sp at hrm
      rw [(f4 m).2.2, (f3 m).2.2, mul_simProveAnd_setBit] at hrm
      by_cases h1 : m = agmwMulBA w
      · obtain rfl : agmwSpecBA w w₁ w₂ = sp := by simpa [h1] using hrm
        exact Or.inr (Or.inl ⟨w, by split_ifs <;> rfl⟩)
      · by_cases h2 : m = agmwMulAB w
        · obtain rfl : agmwSpecAB w w₁ w₂ = sp := by
            simpa [h2, ite_eq_right (mulAB_ne_mulBA w w)] using hrm
          exact Or.inl ⟨w, by split_ifs <;> rfl⟩
        · exact hI.h_req m sp (by simpa [h1, h2] using hrm)
    h_req_ab := fun w' => by
      rw [(f4 _).2.2, (f3 _).2.2, ite_eq_right (mulAB_ne_mulBA w' w), mul_simProveAnd_setBit]
      by_cases hw' : w' = w
      · simp [hw', hcmd]
      · simpa [mulAB_ne hw', hw'] using hI.h_req_ab w'
    h_req_ba := fun w' => by
      rw [(f4 _).2.2, (f3 _).2.2, mul_simProveAnd_setBit]
      by_cases hw' : w' = w
      · simp [hw', hcmd]
      · simpa [mulBA_ne hw', (mulAB_ne_mulBA w w').symm, hw'] using hI.h_req_ba w'
    h_req_pad := fun w' r' => by
      rw [(f4 _).2.2, (f3 _).2.2, ite_eq_right (mulPad_ne_mulBA w' r' w),
        ite_eq_right (mulPad_ne_mulAB w' r' w), mul_simProveAnd_setBit]
      exact hI.h_req_pad w' r'
    h_shCom_val := fun w' hsc op hop => by
      simpa [(hms4 _).1, (hms4 _).2] using hI.h_shCom_val w' hsc op hop
    ready_share := fun w' v hv => by
      rw [hbk4 (1 - h), bank_setBit_ne _ (fin2_sub_ne h)]
      exact hI.ready_share w' v hv }

private theorem oneInv_startWire_lin {st : Fin 2 → AGMWPartyState} {sS : AGMWSimState}
    (hI : OneRel c C h (st, hm) (sS, sF)) {w : ℕ} {op : AuthGMWWireOp 2}
    (hw : w < c) (hns : (st h).started w = false)
    (hdeps : ∀ u ∈ op.deps, (st h).ready u = true)
    (hcmd : (st h).wireCmd w = some op) (hnoAnd : agmwAsAnd op = none) :
    OneRel c C h (agmwRealStartWireBody h w op st hm)
      (agmwSimStartWireBody h w op sS, sF) := by
  dsimp only [OneRel] at hI
  have hnsc : (st h).shareCommitted w = false := Bool.eq_false_iff.mpr fun h' =>
    absurd (hns ▸ hI.p_shCom_started w h') Bool.false_ne_true
  have hnr := hI.not_ready_of_not_shCom hnsc
  have hdep_ne : ∀ u, (st h).ready u = true → u ≠ w := fun u hu => not_ready_ne hnr hu
  have hnoneS : (agmwBank hm h).bits (agmwSlotShare w) = none := by simpa [hnsc] using hI.h_share w
  set sh := agmwLocalShare h (st h).inputVal (st h).share w op
  let hm1 := hm.setBankBit h (agmwSlotShare w) sh
  let hmS1 := sS.hm.setBankBit h (agmwSlotShare w) false
  have hdep_bit : ∀ u ∈ op.deps,
      (agmwBank hm1 h).bits (agmwSlotShare u) = some ((st h).share u) := fun u hu => by
    simp [hm1, bank_setBit_self, slotShare_ne (hdep_ne u (hdeps u hu)), hI.h_share u,
      (hI.p_ready_lt u (hdeps u hu)).2]
  let hm2 := match agmwGateOpen h w op with
    | some (ids, _) => (hm1.stepInput h (.openLin ids)).2 | none => hm1
  let hmS2 := match agmwGateOpen h w op with
    | some (ids, exp) => agmwSetBankOpened hmS1 h ids exp | none => hmS1
  have hopen : HMSound c C hm2 ∧ HMOutSound hmS2 ∧ AGMWMulPubEq hm2 hmS2 ∧
      agmwBank hm2 (1 - h) = agmwBank hmS2 (1 - h) ∧
      (∀ k, (agmwBank hm2 k).bits = (agmwBank hm1 k).bits) ∧
      hm2.mulSlots = hm.mulSlots ∧ hmS2.mulSlots = sS.hm.mulSlots := by
    have hcb1 : agmwBank hm1 (1 - h) = agmwBank hmS1 (1 - h) := by
      simp only [hm1, hmS1, bank_setBit_ne _ (fin2_sub_ne h), hI.corrupt_bank]
    rcases hgo : agmwGateOpen h w op with _ | ⟨ids, exp⟩
    · simp only [hm2, hmS2, hgo]
      exact ⟨hI.hm_sound.setBankBit sh hnoneS,
        hI.hmS_out.setBankBit false (hI.hmS_bits_none hnoneS),
        pubEq_setBankBit hI.pub h _ sh false, hcb1, fun _ => trivial, rfl, rfl⟩
    · have hall : (agmwBank hm1 h).allCommitted ids = true := by
        rw [HComState.allCommitted, List.all_eq_true]
        intro id hid
        rcases agmwGateOpen_mem hgo id hid with rfl | ⟨u, hu, rfl⟩
        · simp [hm1, bank_setBit_self]
        · simp [hdep_bit u hu]
      have hR2 : (hm1.stepInput h (.openLin ids)).2 = agmwSetBankOpened hm1 h ids exp := by
        rw [agmw_stepInput_openLin_eq hall, agmwGateOpen_xorBits (inVal := (st h).inputVal) hgo
          (by simp [hm1, bank_setBit_self, sh]) hdep_bit]
      simp only [hm2, hmS2, hgo, hR2]
      refine ⟨hR2 ▸ (hI.hm_sound.setBankBit sh hnoneS).stepInput h (.openLin ids),
        (hI.hmS_out.setBankBit false (hI.hmS_bits_none hnoneS)).setBankOpened h ids exp,
        pubEq_setBankOpened (pubEq_setBankBit hI.pub h _ sh false) h ids exp,
        by simp only [bank_setOpened_ne _ (fin2_sub_ne h), hcb1],
        fun k => by by_cases hk : k = h <;> simp [agmwBank, agmwSetBankOpened, hk], rfl, rfl⟩
  obtain ⟨hs2, ho2, hp2, hcb2, hbits2, hms2, hmsS2⟩ := hopen
  dsimp only [OneRel, agmwRealStartWireBody, agmwSimStartWireBody]
  rw [hnoAnd]
  dsimp only
  rw [agmw_stepInput_commit_eq ((hI.hm_sound.cap_eq h) ▸ agmwSlotShare_lt hw) hnoneS,
    show agmwSimCommit h (agmwSlotShare w) sS.hm = hmS1 from
      agmw_stepInput_commit_eq ((hI.hmS_cap h) ▸ agmwSlotShare_lt hw) (hI.hmS_bits_none hnoneS),
    Function.update_self, Function.update_self]
  change OneInv c C h _ hm2 _ hmS2 sF
  refine { hI with
    hm_sound := hs2, hmS_out := ho2, pub := hp2, corrupt_bank := hcb2
    corrupt_mul := fun m u1 u2 h1 h2 => hI.corrupt_mul m u1 u2 (hms2 ▸ h1) (hmsS2 ▸ h2)
    ctrl := { hI.ctrl.startWire hcmd with shCom_eq := by simp [hI.ctrl.shCom_eq] }
    p_ready_lt := fun w' hr => by simpa [hdep_ne w' hr] using hI.p_ready_lt w' hr
    p_shCom_started := fun w' hsc =>
      if hw' : w' = w then by simp [hw']
      else by simpa [hw'] using hI.p_shCom_started w' (by simpa [hw'] using hsc)
    p_started_cmd := p_started_cmd_upd hI.p_started_cmd hcmd hdeps
    h_zero := by
      rw [hbits2, bank_setBit_self]
      simpa [slotZero_ne_share] using hI.h_zero
    h_share := fun w' => by
      rw [hbits2, bank_setBit_self]
      by_cases hw' : w' = w
      · simp [hw', sh]
      · simpa [slotShare_ne hw', hw'] using hI.h_share w'
    h_locAnd := fun w' => by
      rw [hbits2, bank_setBit_self]
      dsimp only
      rw [Function.update_of_ne (slotShare_ne_locAnd w w').symm, hI.h_locAnd w']
      exact (hI.locAnd_share_upd sh hnr).symm.trans
        (match_started_upd_and_none
          (fun _ a b => Function.update (st h).share w sh a &&
            Function.update (st h).share w sh b)
          hcmd hnoAnd w').symm
    h_req := hms2 ▸ hI.h_req
    h_req_ab := fun w' =>
      hms2 ▸ (hI.h_req_ab w').trans (match_started_upd_and_none agmwSpecAB hcmd hnoAnd w').symm
    h_req_ba := fun w' =>
      hms2 ▸ (hI.h_req_ba w').trans (match_started_upd_and_none agmwSpecBA hcmd hnoAnd w').symm
    h_req_pad := fun w' r' => hms2 ▸ hI.h_req_pad w' r'
    h_shCom_val := fun w' hsc op' hop' => by
      dsimp only at hsc hop' ⊢
      rw [hms2]
      by_cases hw' : w' = w
      · subst hw'
        cases hcmd.symm.trans hop'
        simp only [hnoAnd, Function.update_self]
        exact localShare_congr fun u hu =>
          (Function.update_of_ne (hdep_ne u (hdeps u hu)) _ _).symm
      · exact hI.shCom_val_share_upd sh hnr hw' (by simpa [hw'] using hsc) op' hop'
    ready_share := fun w' v hv => by
      rw [hbits2, bank_setBit_ne _ (fin2_sub_ne h)]
      simpa [hdep_ne w' ((hI.f_ready w').trans (congrArg Option.isSome hv))] using
        hI.ready_share w' v hv }

private theorem oneInv_finishAnd (hI : OneInv c C h pR hm pS hmS sF) {w w₁ w₂ : ℕ} {u1 u2 : Bool}
    (hw : w < c) (hst : pR.started w = true) (hnsc : pR.shareCommitted w = false)
    (hcmd : pR.wireCmd w = some (.gate (.and w₁ w₂)))
    (hu1 : agmwExtractMulShare (hm.stepInput h (.queryMul (agmwMulAB w))).1 = some u1)
    (hu2 : agmwExtractMulShare (hm.stepInput h (.queryMul (agmwMulBA w))).1 = some u2) :
    let sh := (pR.share w₁ && pR.share w₂) ^^ u1 ^^ u2
    OneInv c C h
      { pR with shareCommitted := Function.update pR.shareCommitted w true,
                share := Function.update pR.share w sh }
      (((hm.stepInput h (.commit (agmwSlotShare w) sh)).2.stepInput h (.openLin (agmwLinAnd w))).2)
      { pS with shareCommitted := Function.update pS.shareCommitted w true }
      (agmwSetBankOpened (agmwSimCommit h (agmwSlotShare w) hmS) h (agmwLinAnd w) false) sF := by
  have hnr := hI.not_ready_of_not_shCom hnsc
  have hdep_ne : ∀ u, pR.ready u = true → u ≠ w := fun u hu => not_ready_ne hnr hu
  obtain ⟨_, hd1, uv1, hs1, hpk1⟩ := extractMulShare_some hu1
  obtain ⟨_, hd2, uv2, hs2, hpk2⟩ := extractMulShare_some hu2
  obtain ⟨h10, h11, _⟩ := hI.mul_info hd1 hs1 (by simpa [hst, hcmd] using hI.h_req_ab w)
  obtain ⟨h20, h21, _⟩ := hI.mul_info hd2 hs2 (by simpa [hst, hcmd] using hI.h_req_ba w)
  have hbAB : (agmwBank hm h).bits (agmwSlotMulAB w) = some u1 := by
    rw [← hpk1]
    fin_cases h <;> simp_all [agmwPickShare, agmwSpecAB]
  have hbBA : (agmwBank hm h).bits (agmwSlotMulBA w) = some u2 := by
    rw [← hpk2]
    fin_cases h <;> simp_all [agmwPickShare, agmwSpecBA]
  have hbL : (agmwBank hm h).bits (agmwSlotLocAnd w) = some (pR.share w₁ && pR.share w₂) := by
    simpa [hst, hcmd] using hI.h_locAnd w
  have hnoneS : (agmwBank hm h).bits (agmwSlotShare w) = none := by simpa [hnsc] using hI.h_share w
  have hnoneSS := hI.hmS_bits_none hnoneS
  set sh := (pR.share w₁ && pR.share w₂) ^^ u1 ^^ u2
  let hm1 := hm.setBankBit h (agmwSlotShare w) sh
  have hall : (agmwBank hm1 h).allCommitted (agmwLinAnd w) = true := by
    simp [HComState.allCommitted, agmwLinAnd, hm1, bank_setBit_self,
      (slotShare_ne_locAnd w w).symm, slotMulAB_ne_share, slotMulBA_ne_share, hbL, hbAB, hbBA]
  have hxor : xorBits (agmwBank hm1 h).bits (agmwLinAnd w) = false := by
    simp only [xorBits, agmwLinAnd, List.foldl_cons, List.foldl_nil, Bool.false_xor, hm1,
      bank_setBit_self]
    update_simp [(slotShare_ne_locAnd w w).symm, slotMulAB_ne_share w w, slotMulBA_ne_share w w]
    simp only [hbL, hbAB, hbBA, Option.getD_some, sh]
    cases (pR.share w₁ && pR.share w₂) <;> cases u1 <;> cases u2 <;> rfl
  have hR1 := agmw_stepInput_commit_eq (b := sh) ((hI.hm_sound.cap_eq h) ▸ agmwSlotShare_lt hw)
    hnoneS
  have hR2 : (hm1.stepInput h (.openLin (agmwLinAnd w))).2 =
      agmwSetBankOpened hm1 h (agmwLinAnd w) false := by
    rw [agmw_stepInput_openLin_eq hall, hxor]
  have hS1 : agmwSimCommit h (agmwSlotShare w) hmS = hmS.setBankBit h (agmwSlotShare w) false :=
    agmw_stepInput_commit_eq ((hI.hmS_cap h) ▸ agmwSlotShare_lt hw) hnoneSS
  dsimp only
  rw [hR1, hR2, hS1]
  refine { hI with
    hm_sound := hR2 ▸ (hI.hm_sound.setBankBit sh hnoneS).stepInput h _
    hmS_out := (hI.hmS_out.setBankBit false hnoneSS).setBankOpened h _ _
    pub := pubEq_setBankOpened (pubEq_setBankBit hI.pub h _ sh false) ..
    corrupt_bank := by
      rw [bank_setOpened_ne _ (fin2_sub_ne h), bank_setOpened_ne _ (fin2_sub_ne h),
        bank_setBit_ne _ (fin2_sub_ne h), bank_setBit_ne _ (fin2_sub_ne h)]
      exact hI.corrupt_bank
    ctrl := { hI.ctrl with shCom_eq := by simp [hI.ctrl.shCom_eq] }
    p_ready_lt := fun w' hr => by simpa [hdep_ne w' hr] using hI.p_ready_lt w' hr
    p_shCom_started := fun w' hsc => by
      by_cases hw' : w' = w
      · subst hw'
        exact hst
      · exact hI.p_shCom_started w' (by simpa [hw'] using hsc)
    h_zero := by
      rw [bank_setOpened_self, bank_setBit_self]
      simpa [slotZero_ne_share] using hI.h_zero
    h_share := fun w' => by
      rw [bank_setOpened_self, bank_setBit_self]
      by_cases hw' : w' = w
      · subst hw'
        simp [sh]
      · simpa [slotShare_ne hw', hw'] using hI.h_share w'
    h_locAnd := fun w' => by
      rw [bank_setOpened_self, bank_setBit_self]
      dsimp only
      rw [Function.update_of_ne (slotShare_ne_locAnd w w').symm, hI.h_locAnd w']
      exact (hI.locAnd_share_upd sh hnr).symm
    h_shCom_val := fun w' hsc op' hop' => by
      dsimp only at hsc hop' ⊢
      by_cases hw' : w' = w
      · subst hw'
        rw [hcmd] at hop'
        cases hop'
        obtain ⟨_, hc', hd'⟩ := hI.p_started_cmd w' hst
        rw [hcmd] at hc'
        cases hc'
        simp only [agmwAsAnd, Function.update_self,
          Function.update_of_ne (hdep_ne w₁ (hd' w₁ (by simp [AuthGMWWireOp.deps]))),
          Function.update_of_ne (hdep_ne w₂ (hd' w₂ (by simp [AuthGMWWireOp.deps])))]
        exact ⟨uv1, uv2, hd1, hs1, hd2, hs2, by simp [sh, hpk1, hpk2]⟩
      · exact hI.shCom_val_share_upd sh hnr hw' (by simpa [hw'] using hsc) op' hop'
    ready_share := fun w' v hv => by
      rw [bank_setOpened_ne _ (fin2_sub_ne h), bank_setBit_ne _ (fin2_sub_ne h)]
      simpa [hdep_ne w' ((hI.f_ready w').trans (congrArg Option.isSome hv))] using
        hI.ready_share w' v hv }

private theorem oneInv_finalize_and (hI : OneInv c C h pR hm pS hmS sF) {w w₁ w₂ : ℕ}
    (hsc : pR.shareCommitted w = true) (hcmd : pR.wireCmd w = some (.gate (.and w₁ w₂)))
    (hr1 : pR.ready w₁ = true) (hr2 : pR.ready w₂ = true)
    (hchk : agmwCheckPeerPure h hm w (.gate (.and w₁ w₂)) = true) :
    ∃ v₁ v₂ sj, sF.wires w₁ = some v₁ ∧ sF.wires w₂ = some v₂ ∧
      (agmwBank hm (1 - h)).bits (agmwSlotShare w) = some sj ∧
      (pR.share w ^^ sj) = (v₁ && v₂) := by
  set j := 1 - h
  have hst := hI.p_shCom_started w hsc
  obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (hI.f_ready w₁ ▸ hr1)
  obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (hI.f_ready w₂ ▸ hr2)
  obtain ⟨sj₁, hsj₁, hx₁⟩ := hI.ready_share w₁ v₁ hv₁
  obtain ⟨sj₂, hsj₂, hx₂⟩ := hI.ready_share w₂ v₂ hv₂
  simp only [agmwCheckPeerPure, agmwAsAnd, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨a', b', ha', hb', hdj⟩ := exists_bits_of_bitsAndHolds
    (hI.hm_sound.and_sound j _ _ _ (Or.inr (queryAnd_some hchk.1)))
  rw [hsj₁] at ha'
  rw [hsj₂] at hb'
  cases ha'
  cases hb'
  have hv0 := hI.h_shCom_val w hsc _ hcmd
  simp only [agmwAsAnd] at hv0
  obtain ⟨uv1, uv2, hd1, hsh1, hd2, hsh2, hshEq⟩ := hv0
  obtain ⟨h10, h11, a1, b1, ha1, hb1, hxm1⟩ :=
    hI.mul_info hd1 hsh1 (by simpa [hst, hcmd] using hI.h_req_ab w)
  obtain ⟨h20, h21, a2, b2, ha2, hb2, hxm2⟩ :=
    hI.mul_info hd2 hsh2 (by simpa [hst, hcmd] using hI.h_req_ba w)
  have hbh1 : (agmwBank hm h).bits (agmwSlotShare w₁) = some (pR.share w₁) := by
    simp [hI.h_share w₁, (hI.p_ready_lt w₁ hr1).2]
  have hbh2 : (agmwBank hm h).bits (agmwSlotShare w₂) = some (pR.share w₂) := by
    simp [hI.h_share w₂, (hI.p_ready_lt w₂ hr2).2]
  have hbj1 : (agmwBank hm j).bits (agmwSlotMulAB w) = some (agmwPickShare j uv1) := by
    fin_cases h <;> simp_all [j, agmwPickShare, agmwSpecAB]
  have hbj2 : (agmwBank hm j).bits (agmwSlotMulBA w) = some (agmwPickShare j uv2) := by
    fin_cases h <;> simp_all [j, agmwPickShare, agmwSpecBA]
  have hex : agmwExtractOpened (hm.stepInput h (.queryOpen (agmwLinAnd w))).1 = some false := by
    simp [hchk.2, agmwExtractOpened]
  obtain ⟨hall, hx⟩ := hI.hm_sound.opened_sound j _ false (extractOpened_some hex).2
  obtain ⟨sj, hsj⟩ := Option.isSome_iff_exists.mp
    (by simpa [HComState.allCommitted, agmwLinAnd, hdj, hbj1, hbj2] using hall)
  simp only [xorBits, agmwLinAnd, List.foldl_cons, List.foldl_nil, Bool.false_xor,
    hsj, hdj, hbj1, hbj2, Option.getD_some] at hx
  have hsje : sj = ((sj₁ && sj₂) ^^ agmwPickShare j uv1 ^^ agmwPickShare j uv2) := by
    revert hx
    generalize (sj₁ && sj₂) = d
    generalize agmwPickShare j uv1 = p1
    generalize agmwPickShare j uv2 = p2
    cases sj <;> cases d <;> cases p1 <;> cases p2 <;> decide
  refine ⟨v₁, v₂, sj, hv₁, hv₂, hsj, ?_⟩
  rw [hshEq, hsje, ← hx₁, ← hx₂]
  fin_cases h <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_zero, sub_self, j,
      agmwSpecAB, agmwSpecBA, agmwPickShare, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one] at ha1 hb1 ha2 hb2 hbh1 hbh2 hsj₁ hsj₂ ⊢
  · cases ha1.symm.trans hbh1
    cases hb1.symm.trans hsj₂
    cases ha2.symm.trans hbh2
    cases hb2.symm.trans hsj₁
    exact agmw_and_share_xor _ _ _ _ _ _ _ _ hxm1 hxm2
  · cases ha1.symm.trans hsj₁
    cases hb1.symm.trans hbh2
    cases ha2.symm.trans hsj₂
    cases hb2.symm.trans hbh1
    rw [Bool.xor_comm, Bool.xor_comm (pR.share w₁), Bool.xor_comm (pR.share w₂)]
    exact agmw_and_share_xor _ _ _ _ _ _ _ _ hxm1 hxm2

private theorem oneInv_finalize_eval (hI : OneInv c C h pR hm pS hmS sF) {w : ℕ}
    {op : AuthGMWWireOp 2} (hw : w < c) (hnr : pR.ready w = false)
    (hsc : pR.shareCommitted w = true) (hcmd : pR.wireCmd w = some op)
    (hchk : agmwCheckPeerPure h hm w op = true) :
    let sF1 := (sF.onInput (1 - h) (agmwCorruptVote hmS (1 - h) w op)).2
    op.inBounds c = true ∧ sF1.wireCmd w (1 - h) = some op ∧
      ∃ v sj, sF1.evalWireOp w op = some v ∧
        (agmwBank hm (1 - h)).bits (agmwSlotShare w) = some sj ∧ (pR.share w ^^ sj) = v := by
  set j := 1 - h
  have hne : j ≠ h := fin2_sub_ne h
  obtain ⟨_, hc', hdeps⟩ := hI.p_started_cmd w (hI.p_shCom_started w hsc)
  rw [hcmd] at hc'
  cases hc'
  have hib : op.inBounds c = true :=
    (AuthGMWWireOp.inBounds_iff_deps c op).mpr fun u hu => (hI.p_ready_lt u (hdeps u hu)).1
  have hjnone : sF.wireCmd w j = none := hI.f_corrupt_cmd w hnr
  have hval := hI.h_shCom_val w hsc op hcmd
  have hopen_of : ∀ ids exp, (hm.stepInput h (.queryOpen ids)).1 = some (.openedLin ids exp) →
      (agmwBank hm j).allCommitted ids = true ∧ xorBits (agmwBank hm j).bits ids = exp :=
    fun ids exp ho => hI.hm_sound.opened_sound j ids exp
      (extractOpened_some (by simp [ho, agmwExtractOpened])).2
  have hrw : ∀ u ∈ op.deps, ∃ vu sju, sF.wires u = some vu ∧
      (agmwBank hm j).bits (agmwSlotShare u) = some sju ∧ (pR.share u ^^ sju) = vu :=
    fun u hu => by
      obtain ⟨vu, hvu⟩ := Option.isSome_iff_exists.mp (hI.f_ready u ▸ hdeps u hu)
      obtain ⟨sju, hsj, hx⟩ := hI.ready_share u vu hvu
      exact ⟨vu, sju, hvu, hsj, hx⟩
  refine ⟨hib, ?_, ?_⟩
  · cases op with
    | input _ => simp [agmwCorruptVote, AuthGMWState.onInput, hI.f_cap, hw, hjnone, j]
    | gate g =>
      simp [agmwCorruptVote, AuthGMWState.onInput, hI.f_cap, hw,
        show g.inBounds c = true from hib, hjnone, j]
  · cases op with
    | input owner =>
      rcases fin2_eq_or_sub h owner with ho | ho
      · subst owner
        simp only [agmwCheckPeerPure, agmwAsAnd, agmwGateOpen, show 1 - h ≠ h from hne,
          ↓reduceIte, decide_eq_true_eq] at hchk
        obtain ⟨hall, hx⟩ := hopen_of _ _ hchk
        obtain ⟨sj, hsj⟩ := Option.isSome_iff_exists.mp
          (by simpa [HComState.allCommitted] using hall)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.f_inVal_some w (hI.f_cmd w ▸ hcmd))
        simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hsj,
          Option.getD_some] at hx
        simp only [agmwAsAnd, agmwLocalShare, ↓reduceIte, hI.f_inVal w, hb,
          Option.getD_some] at hval
        exact ⟨b, sj, by simp [agmwCorruptVote, AuthGMWState.onInput, AuthGMWState.evalWireOp,
          hI.f_cap, hw, hjnone, hne, hb, j], hsj, by simp [hval, hx]⟩
      · subst owner
        simp only [agmwCheckPeerPure, agmwAsAnd, agmwGateOpen, ↓reduceIte,
          decide_eq_true_eq] at hchk
        obtain ⟨sj, hsj⟩ := Option.isSome_iff_exists.mp
          (hI.hm_sound.comDeliv j _ (queryCommit_some hchk))
        have hsjS : (agmwBank hmS j).bits (agmwSlotShare w) = some sj := hI.corrupt_bank ▸ hsj
        simp only [agmwAsAnd, agmwLocalShare, show h ≠ 1 - h from hne.symm, ↓reduceIte] at hval
        exact ⟨sj, sj, by simp [agmwCorruptVote, AuthGMWState.onInput, AuthGMWState.evalWireOp,
          hI.f_cap, hw, hjnone, hsjS, j], hsj, by simp [hval]⟩
    | gate g =>
      have hwires : (sF.onInput j (.gate w g)).2.wires = sF.wires :=
        (AuthGMWState.onInput_frame j (.gate w g) sF).2.1
      cases g with
      | const b =>
        simp only [agmwCheckPeerPure, agmwAsAnd, agmwGateOpen, decide_eq_true_eq] at hchk
        obtain ⟨hall, hx⟩ := hopen_of _ _ hchk
        obtain ⟨sj, hsj⟩ := Option.isSome_iff_exists.mp
          (by simpa [HComState.allCommitted] using hall)
        simp only [agmwAsAnd, agmwLocalShare] at hval
        exact ⟨b, sj, rfl, hsj, by
          simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hsj,
            Option.getD_some] at hx
          rw [hval, hx]
          fin_cases h <;> simp⟩
      | not w₁ =>
        obtain ⟨v₁, sj₁, hv₁, hsj₁, hx₁⟩ := hrw w₁ (by simp [AuthGMWWireOp.deps])
        simp only [agmwCheckPeerPure, agmwAsAnd, agmwGateOpen, decide_eq_true_eq] at hchk
        obtain ⟨hall, hx⟩ := hopen_of _ _ hchk
        obtain ⟨sj, hsj⟩ := Option.isSome_iff_exists.mp
          (by simpa [HComState.allCommitted, hsj₁] using hall)
        simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hsj, hsj₁,
          Option.getD_some] at hx
        simp only [agmwAsAnd, agmwLocalShare] at hval
        refine ⟨!v₁, sj, by simp [agmwCorruptVote, AuthGMWState.evalWireOp, hwires, hv₁, j],
          hsj, ?_⟩
        rw [hval, ← hx₁]
        fin_cases h <;> simp at hx ⊢ <;>
          cases sj <;> cases sj₁ <;> cases pR.share w₁ <;> simp_all
      | xor w₁ w₂ =>
        obtain ⟨v₁, sj₁, hv₁, hsj₁, hx₁⟩ := hrw w₁ (by simp [AuthGMWWireOp.deps])
        obtain ⟨v₂, sj₂, hv₂, hsj₂, hx₂⟩ := hrw w₂ (by simp [AuthGMWWireOp.deps])
        simp only [agmwCheckPeerPure, agmwAsAnd, agmwGateOpen, decide_eq_true_eq] at hchk
        obtain ⟨hall, hx⟩ := hopen_of _ _ hchk
        obtain ⟨sj, hsj⟩ := Option.isSome_iff_exists.mp
          (by simpa [HComState.allCommitted, hsj₁, hsj₂] using hall)
        simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hsj, hsj₁, hsj₂,
          Option.getD_some] at hx
        simp only [agmwAsAnd, agmwLocalShare] at hval
        have hsje : sj = (sj₁ ^^ sj₂) := by cases sj <;> cases sj₁ <;> cases sj₂ <;> simp_all
        refine ⟨v₁ ^^ v₂, sj, by
          simp [agmwCorruptVote, AuthGMWState.evalWireOp, hwires, hv₁, hv₂, j], hsj, ?_⟩
        rw [hval, hsje, ← hx₁, ← hx₂]
        cases pR.share w₁ <;> cases pR.share w₂ <;> cases sj₁ <;> cases sj₂ <;> rfl
      | and w₁ w₂ =>
        obtain ⟨v₁, v₂, sj, hv₁, hv₂, hsj, hxv⟩ := oneInv_finalize_and hI hsc hcmd
          (hdeps w₁ (by simp [AuthGMWWireOp.deps])) (hdeps w₂ (by simp [AuthGMWWireOp.deps])) hchk
        exact ⟨v₁ && v₂, sj, by
          simp [agmwCorruptVote, AuthGMWState.evalWireOp, hwires, hv₁, hv₂, j], hsj, hxv⟩

end Helpers

/-! ### Per-action outer-network step lemmas -/

private abbrev NetOK (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (h : Fin 2)
    (st : Fin 2 → AGMWPartyState) (hm : HComMulState) (sS : AGMWSimState) (sF : AuthGMWState 2)
    (q : AGMWNetQ) : Prop :=
  ∃ sI', agmwSimRun cap C (agmwSimNet (cap κ) C q sS) sF = PMF.pure sI' ∧
    OneRel (cap κ) C h (agmwRealNetStep (cap κ) C q st hm) sI'

section Net

variable {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {h : Fin 2}
  {st : Fin 2 → AGMWPartyState} {hm : HComMulState} {sS : AGMWSimState} {sF : AuthGMWState 2}

private theorem net_initZero (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (i : Fin 2) :
    NetOK cap κ C h st hm sS sF (.initZero i) := by
  dsimp only [OneRel] at hI
  dsimp only [NetOK, agmwRealNetStep, agmwSimNet]
  by_cases hi : i ∈ C
  · simp only [ite_eq_left hi]
    exact ⟨(sS, sF), agmwSimRun_pure .., hI⟩
  · cases fin2_eq_of_notMem hc hi
    simp only [ite_eq_right hh, ← hI.ctrl.zero_eq]
    cases hz : (st h).zeroCommitted with
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, agmwSimRun_pure .., hI⟩
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hn : (agmwBank hm h).bits agmwSlotZero = none := by simpa [hz] using hI.h_zero
      have hnS := hI.hmS_bits_none hn
      refine ⟨_, agmwSimRun_pure .., ?_⟩
      dsimp only [OneRel]
      rw [agmw_stepInput_commit_eq ((hI.hm_sound.cap_eq h) ▸ agmwSlotZero_lt _) hn,
        show agmwSimCommit h agmwSlotZero sS.hm = sS.hm.setBankBit h agmwSlotZero false from
          agmw_stepInput_commit_eq ((hI.hmS_cap h) ▸ agmwSlotZero_lt _) hnS,
        Function.update_self, Function.update_self]
      exact { hI with
        hm_sound := hI.hm_sound.setBankBit false hn
        hmS_out := hI.hmS_out.setBankBit false hnS
        pub := pubEq_setBankBit hI.pub h _ false false
        corrupt_bank := by
          rw [bank_setBit_ne _ (fin2_sub_ne h), bank_setBit_ne _ (fin2_sub_ne h)]
          exact hI.corrupt_bank
        ctrl := { hI.ctrl with zero_eq := rfl }
        p_openStarted := fun w r ho => by
          obtain ⟨a, b, _⟩ := hI.p_openStarted w r ho
          exact ⟨a, b, rfl⟩
        h_zero := by simp [bank_setBit_self]
        h_share := fun w => by
          rw [bank_setBit_self]
          simpa [(slotZero_ne_share w).symm] using hI.h_share w
        h_locAnd := fun w => by
          rw [bank_setBit_self]
          simpa [(slotZero_ne_locAnd w).symm] using hI.h_locAnd w
        ready_share := fun w v hv => by
          rw [bank_setBit_ne _ (fin2_sub_ne h)]
          exact hI.ready_share w v hv }

private theorem net_guarded_vote (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneInv (cap κ) C h (st h) hm (sS.party h) sS.hm sF)
    (i : Fin 2) (gR gS voteR : Fin 2 → Bool) (bq : AuthGMWBackQ 2)
    (voteS : Fin 2 → AuthGMWBackR 2 → Bool) (rBody : Fin 2 → AGMWRealState)
    (sBody : Fin 2 → AGMWSimState)
    (hgeq : gS h = gR h)
    (hvote : gR h = true →
      (sF.onBackdoor bq).2 = sF ∧ voteS h (sF.onBackdoor bq).1 = voteR h)
    (hstep : gR h = true → voteR h = true → OneRel (cap κ) C h (rBody h) (sBody h, sF)) :
    ∃ sI', agmwSimRun cap C
        (if i ∈ C then pure sS
         else if gS i then do
           let br ← qAGMWIdealBack bq
           if voteS i br then pure (sBody i) else pure sS
         else pure sS) sF = PMF.pure sI' ∧
      OneRel (cap κ) C h
        (if i ∈ C then (st, hm) else if gR i && voteR i then rBody i else (st, hm)) sI' := by
  by_cases hi : i ∈ C
  · simp only [ite_eq_left hi]
    exact ⟨_, agmwSimRun_pure .., hI⟩
  · cases fin2_eq_of_notMem hc hi
    simp only [ite_eq_right hh, hgeq]
    cases hg : gR h with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, agmwSimRun_pure .., hI⟩
    | true =>
      obtain ⟨hsF, hv⟩ := hvote hg
      simp only [Bool.true_and, ↓reduceIte, agmwSimRun_bind, agmwSimRun_back, PMF.pure_bind,
        hv, hsF]
      cases hvr : voteR h with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, agmwSimRun_pure .., hI⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨_, agmwSimRun_pure .., hstep hg hvr⟩

private theorem net_startWire (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) :
    NetOK cap κ C h st hm sS sF (.startWire i w op) := by
  dsimp only [OneRel] at hI
  refine net_guarded_vote hh hc hI i
    (fun k => agmwStartWireGuard (cap κ) (st k) w op)
    (fun k => agmwStartWireGuard (cap κ) (sS.party k) w op)
    (fun k => decide ((st k).wireCmd w = some op))
    (.queryWire w op) agmwWireVote
    (fun k => agmwRealStartWireBody k w op st hm)
    (fun k => agmwSimStartWireBody k w op sS)
    (by simp [agmwStartWireGuard, hI.ctrl.aborted_eq, hI.ctrl.started_eq, hI.ctrl.ready_eq])
    (fun hg => ?_) (fun hg hcmd => ?_)
  · simp only [agmwStartWireGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at hg
    obtain ⟨⟨⟨hw, _⟩, _⟩, hdeps⟩ := hg
    have hib : op.inBounds (cap κ) = true :=
      (AuthGMWWireOp.inBounds_iff_deps _ op).mpr fun u hu => (hI.p_ready_lt u (hdeps u hu)).1
    simp [AuthGMWState.onBackdoor, hI.f_cap, hw, agmwWireVote, hib, ← hI.f_cmd w]
  · simp only [agmwStartWireGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true] at hg
    obtain ⟨⟨⟨hw, _⟩, hns⟩, hdeps⟩ := hg
    have hcmd' : (st h).wireCmd w = some op := of_decide_eq_true hcmd
    rcases ha : agmwAsAnd op with _ | ⟨w₁, w₂⟩
    · exact oneInv_startWire_lin hI hw hns hdeps hcmd' ha
    · have := agmwAsAnd_eq_some_iff.mp ha
      subst this
      exact oneInv_startWire_and hI hw hns hdeps hcmd'

private theorem net_finishAnd (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (i : Fin 2) (w : ℕ) :
    NetOK cap κ C h st hm sS sF (.finishAndShare i w) := by
  dsimp only [OneRel] at hI
  dsimp only [NetOK, agmwRealNetStep, agmwSimNet]
  by_cases hi : i ∈ C
  · simp only [ite_eq_left hi]
    exact ⟨_, agmwSimRun_pure .., hI⟩
  · cases fin2_eq_of_notMem hc hi
    have hgeq : agmwFinishAndGuard (cap κ) (sS.party h) w =
        agmwFinishAndGuard (cap κ) (st h) w := by
      simp [agmwFinishAndGuard, hI.ctrl.aborted_eq, hI.ctrl.started_eq, hI.ctrl.shCom_eq]
    simp only [ite_eq_right hh, hgeq]
    cases hg : agmwFinishAndGuard (cap κ) (st h) w with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, agmwSimRun_pure .., hI⟩
    | true =>
      simp only [↓reduceIte]
      simp only [agmwFinishAndGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
      obtain ⟨⟨⟨hw, _⟩, hst⟩, hnsc⟩ := hg
      rw [hI.ctrl.cmd_of_started w hst]
      rcases hcmd : (st h).wireCmd w with _ | (_ | (_ | _ | _ | ⟨w₁, w₂⟩))
      any_goals exact ⟨_, agmwSimRun_pure .., hI⟩
      have hi1 := hI.pub.extractMulShare_isSome h (agmwMulAB w)
      have hi2 := hI.pub.extractMulShare_isSome h (agmwMulBA w)
      cases hu1 : agmwExtractMulShare (hm.stepInput h (.queryMul (agmwMulAB w))).1 <;>
        cases hu1S : agmwExtractMulShare (sS.hm.stepInput h (.queryMul (agmwMulAB w))).1
      · exact ⟨_, agmwSimRun_pure .., hI⟩
      · simp [hu1, hu1S] at hi1
      · simp [hu1, hu1S] at hi1
      · cases hu2 : agmwExtractMulShare (hm.stepInput h (.queryMul (agmwMulBA w))).1 <;>
          cases hu2S : agmwExtractMulShare (sS.hm.stepInput h (.queryMul (agmwMulBA w))).1
        · exact ⟨_, agmwSimRun_pure .., hI⟩
        · simp [hu2, hu2S] at hi2
        · simp [hu2, hu2S] at hi2
        · refine ⟨_, agmwSimRun_pure .., ?_⟩
          dsimp only [OneRel]
          rw [Function.update_self, Function.update_self]
          exact oneInv_finishAnd hI hw hst hnsc hcmd hu1 hu2

private theorem net_finalizeWire (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hnb : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C))
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (w : ℕ) (op : AuthGMWWireOp 2) :
    NetOK cap κ C h st hm sS sF (.finalizeWire w op) := by
  dsimp only [OneRel, NetOK, agmwRealNetStep, agmwSimNet] at hI ⊢
  simp only [ite_eq_right hnb]
  have hok_of (pt : Fin 2 → AGMWPartyState) (m : HComMulState) :
      ((if (0 : Fin 2) ∈ C then true else agmwCanFinalizePure (cap κ) 0 (pt 0) m w op) &&
       (if (1 : Fin 2) ∈ C then true else agmwCanFinalizePure (cap κ) 1 (pt 1) m w op)) =
      agmwCanFinalizePure (cap κ) h (pt h) m w op := by fin_cases h <;> simp_all
  have hcan : agmwCanFinalizePure (cap κ) h (sS.party h) sS.hm w op =
      agmwCanFinalizePure (cap κ) h (st h) hm w op := by
    simp only [agmwCanFinalizePure, agmwFinalizeGuard, ← hI.ctrl.aborted_eq, ← hI.ctrl.ready_eq,
      ← hI.ctrl.shCom_eq, ← mulPubEq_checkPeer hI.pub]
    by_cases hsc : (st h).shareCommitted w = true <;>
      simp [hsc, hI.ctrl.cmd_of_started, hI.p_shCom_started]
  rw [hok_of st hm, hok_of sS.party sS.hm, hcan]
  cases hok : agmwCanFinalizePure (cap κ) h (st h) hm w op with
  | false => exact ⟨_, agmwSimRun_pure .., by simpa using hI⟩
  | true =>
    simp only [↓reduceIte]
    by_cases hg : agmwFinalizeGuard (cap κ) (st h) w op = true
    · simp only [agmwCanFinalizePure, ite_eq_left hg] at hok
      simp only [agmwFinalizeGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
      obtain ⟨⟨⟨⟨hw, hab⟩, hnr⟩, hsc⟩, hcmd⟩ := hg
      obtain ⟨hib, hjcmd, v, sj, heval, hsj, hxv⟩ := oneInv_finalize_eval hI hw hnr hsc hcmd hok
      have hsub : agmwSimRun cap C (agmwSubmitCorruptVote C sS.hm w op) sF =
          PMF.pure ((), (sF.onInput (1 - h) (agmwCorruptVote sS.hm (1 - h) w op)).2) := by
        rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
        · have hc1 : (1 : Fin 2) ∈ C := sub_zero (1 : Fin 2) ▸ hc
          simp only [agmwSubmitCorruptVote, hh, hc1, ↓reduceIte, agmwSimRun_bind,
            agmwSimRun_party_mem cap hc1, agmwSimRun_pure, PMF.pure_bind, sub_zero]
        · have hc0 : (0 : Fin 2) ∈ C := sub_self (1 : Fin 2) ▸ hc
          simp only [agmwSubmitCorruptVote, hc0, ↓reduceIte, agmwSimRun_bind,
            agmwSimRun_party_mem cap hc0, agmwSimRun_pure, PMF.pure_bind, sub_self]
      set sF1 := (sF.onInput (1 - h) (agmwCorruptVote sS.hm (1 - h) w op)).2
      obtain ⟨hcap, hwires, hopened, habF, hcmd_ne, hiv_ne, hov_ne, _, _⟩ :=
        AuthGMWState.onInput_frame (1 - h) (agmwCorruptVote sS.hm (1 - h) w op) sF
      change sF1.wires = sF.wires at hwires
      change sF1.opened = sF.opened at hopened
      have hne : h ≠ 1 - h := (fin2_sub_ne h).symm
      have hall_cmd : ∀ k : Fin 2, sF1.wireCmd w k = some op := fun k => by
        rcases fin2_eq_or_sub h k with hk | hk
        · exact hk ▸ (hcmd_ne w h hne).trans ((hI.f_cmd w).symm.trans hcmd)
        · exact hk ▸ hjcmd
      have hwn : (sF1.wires w).isNone = true := by
        have := hI.f_ready w
        cases hw' : sF.wires w <;> simp_all
      have hno : sF.opened w h = false := Bool.eq_false_iff.mpr fun h1 => by
        simpa [← hI.f_ready, hnr] using hI.f_opened_wire w h1
      have hdel : (sF1.onBackdoor (.deliverWire w op)).2 =
          { sF1 with wires := fun w' => if w' = w then some v else sF1.wires w' } := by
        have hcond : w < sF1.cap ∧ op.inBounds sF1.cap = true ∧ sF1.aborted = false :=
          ⟨hcap ▸ hI.f_cap ▸ hw, hcap ▸ hI.f_cap ▸ hib, habF.trans (hI.f_aborted.symm.trans hab)⟩
        simp [AuthGMWState.onBackdoor, hcond, hwn, hall_cmd, heval]
      refine ⟨({ sS with party := agmwSetReady C w sS.party },
          (sF1.onBackdoor (.deliverWire w op)).2),
        by simp only [agmwSimRun_bind, hsub, agmwSimRun_back, agmwSimRun_pure, PMF.pure_bind, sF1],
        ?_⟩
      dsimp only [OneRel, agmwSetReady]
      simp only [ite_eq_right hh, hdel]
      exact { hI with
        ctrl := { hI.ctrl with ready_eq := by simp [hI.ctrl.ready_eq] }
        f_cap := hcap.trans hI.f_cap
        f_cmd := fun w' => hcmd_ne w' h hne ▸ hI.f_cmd w'
        f_inVal := fun w' => hiv_ne w' h hne ▸ hI.f_inVal w'
        f_inVal_some := fun w' hc' => hiv_ne w' h hne ▸ hI.f_inVal_some w' (hcmd_ne w' h hne ▸ hc')
        f_openVote := fun w' r' => hov_ne w' r' h hne ▸ hI.f_openVote w' r'
        f_ready := fun w' => by by_cases hw' : w' = w <;> simp [hwires, hw', hI.f_ready]
        f_opened := fun w' => if hw' : w' = w then by simpa [hw', hopened, hno] using hI.f_opened w
          else by simpa [hw', hopened, hwires] using hI.f_opened w'
        f_opened_wire := fun w' ho => if hw' : w' = w then by simp [hw']
          else by simpa [hw', hwires] using hI.f_opened_wire w' (hopened ▸ ho)
        f_aborted := habF ▸ hI.f_aborted
        f_corrupt_cmd := fun w' hr' => by
          have hw' : w' ≠ w := fun e => by
            subst e
            simp at hr'
          dsimp only [sF1]
          cases op <;> dsimp only [agmwCorruptVote, AuthGMWState.onInput] <;>
            split_ifs <;> simp [hw', hI.f_corrupt_cmd w' (by simpa [hw'] using hr')]
        p_ready_lt := fun w' hr' =>
          if hw' : w' = w then hw'.symm ▸ ⟨hw, hsc⟩
          else hI.p_ready_lt w' (by simpa [hw'] using hr')
        p_started_cmd := fun w' hs' => let ⟨op', hc', hd'⟩ := hI.p_started_cmd w' hs'
          ⟨op', hc', fun u hu => by by_cases huw : u = w <;> simp [huw, hd' u hu]⟩
        p_openStarted := fun w' r' ho => let ⟨a, b, d⟩ := hI.p_openStarted w' r' ho
          ⟨by by_cases hw' : w' = w <;> simp [hw', a], b, d⟩
        ready_share := fun w' v' hv' => if hw' : w' = w then
            ⟨sj, hw'.symm ▸ hsj, (by simpa [hw'] using hv' : v = v') ▸ hw'.symm ▸ hxv⟩
          else hI.ready_share w' v' (by simpa [hw', hwires] using hv') }
    · simp [agmwCanFinalizePure, hg] at hok

private theorem net_startOpen (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (i : Fin 2) (w : ℕ) (r : Fin 2) :
    NetOK cap κ C h st hm sS sF (.startOpen i w r) := by
  dsimp only [OneRel] at hI
  refine net_guarded_vote hh hc hI i
    (fun k => agmwStartOpenGuard (cap κ) (st k) w r)
    (fun k => agmwStartOpenGuard (cap κ) (sS.party k) w r)
    (fun k => (st k).openVote w r)
    (.queryOpen w r) agmwOpenVote
    (fun k =>
      (Function.update st k { st k with openStarted := agmwUpd2 (st k).openStarted w r true },
        (hm.stepInput k (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2))
    (fun k => { party := Function.update sS.party k
                  { sS.party k with openStarted := agmwUpd2 (sS.party k).openStarted w r true }
                hm := (sS.hm.stepInput k (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2 })
    (by simp [agmwStartOpenGuard, hI.ctrl.aborted_eq, hI.ctrl.ready_eq, hI.ctrl.zero_eq,
      hI.ctrl.openStarted_eq])
    (fun hg => by
      simp only [agmwStartOpenGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
      obtain ⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩ := hg
      simp [AuthGMWState.onBackdoor, hI.f_cap, hw, agmwOpenVote, ← hI.f_openVote w r])
    (fun hg hov => by
        simp only [agmwStartOpenGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
        obtain ⟨⟨⟨⟨hw, _⟩, hr⟩, hz⟩, hnos⟩ := hg
        have hcap : hm.cap = 6 * cap κ + 1 := hI.hm_sound.cap_eq 0
        let hm' := (hm.stepInput h (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2
        obtain ⟨_, f⟩ := reqMul_mulSlots_frame (hm := hm) (hcap ▸ agmwMulPad_lt hw r)
          (hcap ▸ agmwSpecPad_inBounds hw r) (by simpa [hnos] using hI.h_req_pad w r)
        dsimp only [OneRel]
        rw [Function.update_self, Function.update_self]
        exact { hI with
          hm_sound := hI.hm_sound.stepInput h _, hmS_out := hI.hmS_out.stepInput h _
          pub := pubEq_reqMul hI.pub h _ _, corrupt_mul := corruptMul_reqMul hI.corrupt_mul h _ _
          corrupt_bank := by
            rw [bank_reqMul, bank_reqMul]
            exact hI.corrupt_bank
          ctrl := { hI.ctrl with openStarted_eq := by simp [hI.ctrl.openStarted_eq] }
          p_openStarted := fun w' r' ho => by
            by_cases hwr : w' = w ∧ r' = r
            · rcases hwr with ⟨rfl, rfl⟩
              exact ⟨hr, hov, hz⟩
            · exact hI.p_openStarted w' r' (by simpa [agmwUpd2_of_ne _ _ hwr] using ho)
          h_zero := (bank_reqMul ..).symm ▸ hI.h_zero
          h_share := fun w' => (bank_reqMul ..).symm ▸ hI.h_share w'
          h_locAnd := fun w' => (bank_reqMul ..).symm ▸ hI.h_locAnd w'
          h_req := fun m sp hrm => by
            change (hm'.mulSlots m).req h = some sp at hrm
            rw [(f m).2.2] at hrm
            by_cases hm1 : m = agmwMulPad w r
            · subst hm1
              simp only [↓reduceIte, Option.some.injEq] at hrm
              subst hrm
              exact Or.inr (Or.inr ⟨w, r, by split_ifs <;> rfl⟩)
            · exact hI.h_req m sp (by simpa [hm1] using hrm)
          h_req_ab := fun w' => by
            rw [(f _).2.2, ite_eq_right (mulPad_ne_mulAB w r w').symm]
            exact hI.h_req_ab w'
          h_req_ba := fun w' => by
            rw [(f _).2.2, ite_eq_right (mulPad_ne_mulBA w r w').symm]
            exact hI.h_req_ba w'
          h_req_pad := fun w' r' => by
            rw [(f _).2.2]
            by_cases hwr : w' = w ∧ r' = r
            · rcases hwr with ⟨rfl, rfl⟩
              simp [agmwUpd2_self]
            · simpa [ite_eq_right (mulPad_ne hwr), agmwUpd2_of_ne _ _ hwr] using
                hI.h_req_pad w' r'
          h_shCom_val := fun w' hsc op' hop' => by
            dsimp only at hsc hop' ⊢
            change match agmwAsAnd op' with
              | none => _
              | some (a, b) => ∃ uv1 uv2, (hm'.mulSlots (agmwMulAB w')).delivered h = true ∧
                  (hm'.mulSlots (agmwMulAB w')).shares = some uv1 ∧
                  (hm'.mulSlots (agmwMulBA w')).delivered h = true ∧
                  (hm'.mulSlots (agmwMulBA w')).shares = some uv2 ∧ _
            dsimp only [hm']
            simp only [(f _).1, (f _).2.1]
            exact hI.h_shCom_val w' hsc op' hop'
          ready_share := fun w' v hv => (bank_reqMul ..).symm ▸ hI.ready_share w' v hv })

private theorem net_sendOpen (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (w : ℕ) (r : Fin 2) :
    NetOK cap κ C h st hm sS sF (.sendOpen w r) := by
  dsimp only [OneRel] at hI
  dsimp only [NetOK, agmwRealNetStep, agmwSimNet]
  by_cases hs : (1 - r) ∈ C
  · simp only [ite_eq_left hs]
    exact ⟨_, agmwSimRun_pure .., hI⟩
  · have hrh : r = 1 - h := by rw [← fin2_eq_of_notMem hc hs, fin2_sub_sub]
    subst hrh
    simp only [fin2_sub_sub, ite_eq_right hh, ite_eq_left hc]
    have hgeq : agmwSendOpenGuard (cap κ) (sS.party h) w (1 - h) =
        agmwSendOpenGuard (cap κ) (st h) w (1 - h) := by
      simp [agmwSendOpenGuard, hI.ctrl.aborted_eq, hI.ctrl.openStarted_eq, hI.ctrl.openSent_eq]
    rw [hgeq]
    cases hg : agmwSendOpenGuard (cap κ) (st h) w (1 - h) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, agmwSimRun_pure .., hI⟩
    | true =>
      simp only [↓reduceIte]
      have his := hI.pub.extractMulShare_isSome h (agmwMulPad w (1 - h))
      cases hmR : agmwExtractMulShare (hm.stepInput h (.queryMul (agmwMulPad w (1 - h)))).1 <;>
        cases hmS : agmwExtractMulShare (sS.hm.stepInput h (.queryMul (agmwMulPad w (1 - h)))).1
      · exact ⟨_, agmwSimRun_pure .., hI⟩
      · simp [hmR, hmS] at his
      · simp [hmR, hmS] at his
      · simp only [agmwSendOpenGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
        obtain ⟨⟨⟨hw, hab⟩, hos⟩, _⟩ := hg
        obtain ⟨hr, hov, _⟩ := hI.p_openStarted w (1 - h) hos
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hI.f_ready w ▸ hr)
        obtain ⟨sr, hsr, hxv⟩ := hI.ready_share w v hv
        obtain ⟨uvR, hshR, hpkR, hbits⟩ := hI.pad_extract hos hmR
        obtain ⟨_, _, uvS, hshS, _⟩ := extractMulShare_some hmS
        have hbph : (agmwBank hm h).bits (agmwSlotPad w (1 - h)) =
            some (agmwPickShare (1 - h) uvS) := by
          rw [← hI.corrupt_mul _ uvR uvS hshR hshS, hpkR]
          exact hbits h
        have hbsh : (agmwBank hm h).bits (agmwSlotShare w) = some ((st h).share w) := by
          simp [hI.h_share w, (hI.p_ready_lt w hr).2]
        have hall : (agmwBank hm h).allCommitted (agmwLinOpen w (1 - h)) = true := by
          simp [HComState.allCommitted, agmwLinOpen, hbsh, hbph]
        have hxor : xorBits (agmwBank hm h).bits (agmwLinOpen w (1 - h)) =
            ((v ^^ sr) ^^ agmwPickShare (1 - h) uvS) := by
          simp only [xorBits, agmwLinOpen, List.foldl_cons, List.foldl_nil, Bool.false_xor,
            hbsh, hbph, Option.getD_some, ← hxv]
          cases (st h).share w <;> cases sr <;> cases agmwPickShare (1 - h) uvS <;> rfl
        have hR : (hm.stepInput h (.openLin (agmwLinOpen w (1 - h)))).2 =
            agmwSetBankOpened hm h (agmwLinOpen w (1 - h))
              ((v ^^ sr) ^^ agmwPickShare (1 - h) uvS) := by
          rw [agmw_stepInput_openLin_eq hall, hxor]
        have hsF2 := hI.corrupt_open_deliver (1 - h) hw hab hov hv
        set sF2 := ((sF.onInput (1 - h) (.openTo w (1 - h))).2.onBackdoor
          (.deliverOpen w (1 - h))).2
        have hqo : sF2.onInput (1 - h) (.queryOpen w) = (some (.opened v), sF2) := by
          rw [hsF2]
          simp [AuthGMWState.onInput, hI.f_cap, hw, hv]
        have hsrS : (agmwBank sS.hm (1 - h)).bits (agmwSlotShare w) = some sr :=
          hI.corrupt_bank ▸ hsr
        refine ⟨(agmwSimSendOpenState w (1 - h) ((v ^^ sr) ^^ agmwPickShare (1 - h) uvS) sS, sF2),
          ?_, ?_⟩
        · simp only [agmwSimRun_bind, agmwSimRun_party_mem cap hc, agmwSimRun_back, PMF.pure_bind]
          change agmwSimRun cap C (pure (agmwSimSendOpenState w (1 - h)
            (((match (sF2.onInput (1 - h) (.queryOpen w)).1 with
              | some (.opened b) => b | _ => false) ^^ _) ^^ _) sS))
            (sF2.onInput (1 - h) (.queryOpen w)).2 = _
          rw [hqo]
          simp [hsrS, hshS, agmwSimRun_pure]
        · dsimp only [OneRel, agmwSimSendOpenState]
          simp only [fin2_sub_sub, hR, Function.update_self, sF2, hsF2]
          exact { hI with
            hm_sound := hR ▸ hI.hm_sound.stepInput h _
            hmS_out := hI.hmS_out.setBankOpened h _ _
            pub := pubEq_setBankOpened hI.pub ..
            corrupt_bank := by
              rw [bank_setOpened_ne _ (fin2_sub_ne h), bank_setOpened_ne _ (fin2_sub_ne h)]
              exact hI.corrupt_bank
            ctrl := { hI.ctrl with openSent_eq := by simp [hI.ctrl.openSent_eq] }
            f_openVote := fun w' r' => by simp [(fin2_sub_ne h).symm, hI.f_openVote]
            f_opened := fun w' => by simp [(fin2_sub_ne h).symm, hI.f_opened]
            f_opened_wire := fun w' => by
              simpa [(fin2_sub_ne h).symm] using hI.f_opened_wire w'
            h_zero := (bank_setOpened_self ..).symm ▸ hI.h_zero
            h_share := fun w' => (bank_setOpened_self ..).symm ▸ hI.h_share w'
            h_locAnd := fun w' => (bank_setOpened_self ..).symm ▸ hI.h_locAnd w'
            ready_share := fun w' v' hv' => by
              rw [bank_setOpened_ne _ (fin2_sub_ne h)]
              exact hI.ready_share w' v' hv' }

private theorem net_finalizeOpen (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (w : ℕ) (r : Fin 2) :
    NetOK cap κ C h st hm sS sF (.finalizeOpen w r) := by
  dsimp only [OneRel] at hI
  dsimp only [NetOK, agmwRealNetStep, agmwSimNet]
  by_cases hrC : r ∈ C
  · simp only [ite_eq_left hrC]
    exact ⟨_, agmwSimRun_pure .., hI⟩
  · cases fin2_eq_of_notMem hc hrC
    have hgeq : agmwFinalizeOpenGuard (cap κ) (sS.party h) w h =
        agmwFinalizeOpenGuard (cap κ) (st h) w h := by
      have hio : ((sS.party h).opened w).isNone = ((st h).opened w).isNone := by
        have := hI.ctrl.opened_isSome w
        cases h1 : (st h).opened w <;> cases h2 : (sS.party h).opened w <;> simp_all
      simp [agmwFinalizeOpenGuard, hI.ctrl.aborted_eq, hI.ctrl.openStarted_eq, hio]
    simp only [ite_eq_right hh, ite_eq_left hc, hgeq, ← hI.pub.queryOpen_eq]
    cases hg : agmwFinalizeOpenGuard (cap κ) (st h) w h with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, agmwSimRun_pure .., hI⟩
    | true =>
      simp only [↓reduceIte]
      have his := hI.pub.extractMulShare_isSome h (agmwMulPad w h)
      cases hmR : agmwExtractMulShare (hm.stepInput h (.queryMul (agmwMulPad w h))).1 <;>
        cases hmS : agmwExtractMulShare (sS.hm.stepInput h (.queryMul (agmwMulPad w h))).1
      · exact ⟨_, agmwSimRun_pure .., hI⟩
      · simp [hmR, hmS] at his
      · simp [hmR, hmS] at his
      · cases hoR : agmwExtractOpened (hm.stepInput h (.queryOpen (agmwLinOpen w h))).1 with
        | none => exact ⟨_, agmwSimRun_pure .., hI⟩
        | some d =>
          rename_i pad _
          simp only [agmwFinalizeOpenGuard, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at hg
          obtain ⟨⟨⟨hw, hab⟩, hos⟩, _⟩ := hg
          obtain ⟨hr, hov, _⟩ := hI.p_openStarted w h hos
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hI.f_ready w ▸ hr)
          obtain ⟨sj, hsj, hxv⟩ := hI.ready_share w v hv
          obtain ⟨_, _, _, hbp⟩ := hI.pad_extract hos hmR
          have hbpj := hbp (1 - h)
          have hdx := (hI.hm_sound.opened_sound (1 - h) _ d (extractOpened_some hoR).2).2
          simp only [xorBits, agmwLinOpen, List.foldl_cons, List.foldl_nil, Bool.false_xor,
            hsj, hbpj, Option.getD_some] at hdx
          have hrec : ((st h).share w ^^ (d ^^ pad)) = v := by
            rw [← hdx, ← hxv]
            cases (st h).share w <;> cases sj <;> cases pad <;> rfl
          refine ⟨({ sS with
              party := Function.update sS.party h
                { sS.party h with opened := Function.update (sS.party h).opened w (some false) } },
            ((sF.onInput (1 - h) (.openTo w h)).2.onBackdoor (.deliverOpen w h)).2),
            by simp only [agmwSimRun_bind, agmwSimRun_party_mem cap hc, agmwSimRun_back,
              agmwSimRun_pure, PMF.pure_bind], ?_⟩
          dsimp only [OneRel]
          rw [Function.update_self, Function.update_self, hI.corrupt_open_deliver h hw hab hov hv]
          exact { hI with
            ctrl := { hI.ctrl with
              opened_isSome := fun w' => by
                by_cases hw' : w' = w <;> simp [hw', hI.ctrl.opened_isSome] }
            f_openVote := fun w' r' => by simp [(fin2_sub_ne h).symm, hI.f_openVote]
            f_opened := fun w' => by
              by_cases hw' : w' = w
              · subst hw'
                simp [hv, hrec]
              · simp [hw', hI.f_opened]
            f_opened_wire := fun w' ho => by
              by_cases hw' : w' = w
              · subst hw'
                simp [hv]
              · exact hI.f_opened_wire w' (by simpa [hw'] using ho) }

private theorem oneInv_net (hh : h ∉ C) (hc : 1 - h ∈ C)
    (hI : OneRel (cap κ) C h (st, hm) (sS, sF)) (q : AGMWNetQ) :
    NetOK cap κ C h st hm sS sF q := by
  have hnb : ¬ ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C) := fun ⟨h0, h1⟩ => by
    fin_cases h <;> exact hh ‹_›
  cases q with
  | initZero i => exact net_initZero hh hc hI i
  | startWire i w op => exact net_startWire hh hc hI i w op
  | finishAndShare i w => exact net_finishAnd hh hc hI i w
  | finalizeWire w op => exact net_finalizeWire hh hc hnb hI w op
  | startOpen i w r => exact net_startOpen hh hc hI i w r
  | sendOpen w r => exact net_sendOpen hh hc hI w r
  | finalizeOpen w r => exact net_finalizeOpen hh hc hI w r
  | abort =>
    refine ⟨({ sS with party := agmwSetAbort C sS.party }, { sF with aborted := true }),
      by simp only [agmwSimNet, ite_eq_right hnb, agmwSimRun_bind, agmwSimRun_back,
        agmwSimRun_pure, PMF.pure_bind, AuthGMWState.onBackdoor], ?_⟩
    dsimp only [OneRel, agmwRealNetStep, agmwSetAbort]
    simp only [ite_eq_right hh]
    exact { hI with ctrl := { hI.ctrl with aborted_eq := rfl }, f_aborted := rfl }

end Net

/-! ### Top-level single-corrupt simulation theorem -/

/-- Exact zero-error information-theoretic `PMF` execution equality between the `fHComMul`-hybrid
protocol `authGMW2Protocol cap` (with `dummyAdversary`) and `(fAuthGMW 2 cap).toProtocol` (with
`authGMW2Sim cap`) whenever exactly one party is statically corrupted (`h ∉ C` and `1 - h ∈ C`),
covering both `C = {0}` and `C = {1}`, in this library's call-bounded, static-corruption,
pull-based UC port model, as an intermediate step toward #1212. -/
theorem eval_exec_authGMW2_oneCorrupt (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h : Fin 2) (hh : h ∉ C) (hc : 1 - h ∈ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) (z : List Bool) :
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z κ z).eval := by
  have hne : C ≠ ∅ := Finset.ne_empty_of_mem hc
  rw [exec_dummyAdversary, exec]
  refine eval_run_eq_of_det_rel (corruptRouter C (authGMW2Protocol cap κ C))
    (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C)
    ((fun _ => {}), HComMulState.init (6 * cap κ + 1) C)
    (AGMWSimState.init (cap κ) C, { cap := cap κ }) (OneRel (cap κ) C h)
    rfl rfl (oneInv_init (cap κ) C h) ?_ (Z κ z)
  intro q (sR : AGMWRealState) (sI : AGMWIdealState) hI
  rcases sR with ⟨st, hm⟩
  rcases sI with ⟨sS, sF⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · exact ⟨none, (st, hm), (sS, sF),
        (closeEval_authGMW2Real_party ..).trans (ite_eq_left hi),
        (closeEval_authGMW2Ideal_party ..).trans (ite_eq_left hi), hI⟩
    · cases fin2_eq_of_notMem hc hi
      obtain ⟨hout, hI'⟩ := oneInv_party_input hI x
      refine ⟨((st h).onInput (cap κ) h x).1, _, _,
        (closeEval_authGMW2Real_party ..).trans (ite_eq_right hh),
        (closeEval_authGMW2Ideal_party ..).trans (by
          simp only [ite_eq_right hh, ← hout]
          rfl), ?_⟩
      dsimp only [OneRel]
      rwa [Function.update_self]
  · exact ⟨.inl none, (st, hm), (sS, sF), closeEval_authGMW2Real_routedParty ..,
      closeEval_authGMW2Ideal_routedParty .., hI⟩
  · obtain ⟨sI', hrun, hI'⟩ := oneInv_net hh hc hI q
    exact ⟨.inr (.inl .ack), agmwRealNetStep (cap κ) C q st hm, sI',
      closeEval_authGMW2Real_net ..,
      (closeEval_authGMW2Ideal_net ..).trans (by
        rw [hrun, PMF.pure_map]
        rfl), hI'⟩
  · by_cases hi : i ∈ C
    · cases fin2_eq_sub_of_mem hh hi
      obtain ⟨hr, hp', hcb', hcm', hbh, hmono, hms⟩ :=
        pubEq_corrupt_stepInput hI.pub hI.corrupt_bank hI.corrupt_mul x
      refine ⟨.inr (.inr (.inl (hm.stepInput (1 - h) x).1)),
        (st, (hm.stepInput (1 - h) x).2),
        ({ sS with hm := (sS.hm.stepInput (1 - h) x).2 }, sF),
        (closeEval_authGMW2Real_subNet_inl ..).trans (ite_eq_left hc),
        (closeEval_authGMW2Ideal_subNet ..).trans (by
          simp only [routedPure_inl, ite_eq_left hc, ← hr]
          rfl),
        { hI with
          hm_sound := hI.hm_sound.stepInput _ x, hmS_out := hI.hmS_out.stepInput _ x
          pub := hp', corrupt_bank := hcb', corrupt_mul := hcm'
          h_zero := hbh ▸ hI.h_zero, h_share := fun w => hbh ▸ hI.h_share w
          h_locAnd := fun w => hbh ▸ hI.h_locAnd w
          h_req := fun m sp h' => hI.h_req m sp ((hms m).1 ▸ h')
          h_req_ab := fun w => (hms _).1.trans (hI.h_req_ab w)
          h_req_ba := fun w => (hms _).1.trans (hI.h_req_ba w)
          h_req_pad := fun w r => (hms _).1.trans (hI.h_req_pad w r)
          h_shCom_val := fun w hsc op hop => by
            simpa [(hms _).2.1, (hms _).2.2] using hI.h_shCom_val w hsc op hop
          ready_share := fun w v hv =>
            ⟨_, hmono _ _ (hI.ready_share w v hv).choose_spec.1,
              (hI.ready_share w v hv).choose_spec.2⟩ }⟩
    · exact ⟨.inr (.inr (.inl none)), (st, hm), (sS, sF),
        (closeEval_authGMW2Real_subNet_inl ..).trans (ite_eq_right hi),
        (closeEval_authGMW2Ideal_subNet ..).trans (by
          simp only [routedPure_inl, ite_eq_right hi]
          rfl), hI⟩
  · obtain ⟨hr, hp', hcb', hcm'⟩ := pubEq_simStepBackdoor (hI.hm_sound.corrupt_eq ▸ hh) hI.pub
      hI.hm_sound.mul_out hI.hmS_out hI.corrupt_bank hI.corrupt_mul bq
    obtain ⟨hbh, hmono, hreq, hsh, hdel⟩ := simStepBackdoor_frame hI.hm_sound hI.h_req bq
    refine ⟨.inr (.inr (.inr (agmwSimStepBackdoor bq hm).1)),
      (st, (agmwSimStepBackdoor bq hm).2),
      ({ sS with hm := (agmwSimStepBackdoor bq sS.hm).2 }, sF),
      closeEval_authGMW2Real_subNet_of_ne_empty cap κ C (.inr bq) st hm
        (hI.hm_sound.corrupt_eq ▸ hne),
      (closeEval_authGMW2Ideal_subNet ..).trans (by
        simp only [routedPure_inr, ← hr]
        rfl),
      { hI with
        hm_sound := hI.hm_sound.simStepBackdoor hne bq, hmS_out := hI.hmS_out.simStepBackdoor bq
        pub := hp', corrupt_bank := hcb', corrupt_mul := hcm'
        h_zero := (hbh _ fun e => e.ne_zero rfl).trans hI.h_zero
        h_share := fun w => (hbh _ fun e => e.ne_share w rfl).trans (hI.h_share w)
        h_locAnd := fun w => (hbh _ fun e => e.ne_locAnd w rfl).trans (hI.h_locAnd w)
        h_req := fun m sp h' => hI.h_req m sp (by rwa [hreq m] at h')
        h_req_ab := fun w => (hreq _).symm ▸ hI.h_req_ab w
        h_req_ba := fun w => (hreq _).symm ▸ hI.h_req_ba w
        h_req_pad := fun w r => (hreq _).symm ▸ hI.h_req_pad w r
        h_shCom_val := fun w hsc op hop => by
          have hv := hI.h_shCom_val w hsc op hop
          cases ha : agmwAsAnd op with
          | none => simpa [ha] using hv
          | some _ =>
            simp only [ha] at hv
            obtain ⟨uv1, uv2, d1, s1, d2, s2, heq⟩ := hv
            exact ⟨uv1, uv2, hdel _ _ d1, hsh _ _ s1, hdel _ _ d2, hsh _ _ s2, heq⟩
        ready_share := fun w v hv =>
          ⟨_, hmono _ _ (hI.ready_share w v hv).choose_spec.1,
            (hI.ready_share w v hv).choose_spec.2⟩ }⟩

end Cslib.Crypto.Protocols.UC
