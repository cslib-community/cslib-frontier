/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Budgets

/-!
# Pre-State Sharpness of `randSFE2SimExtBound`

Proves that the per-activation external-query budget `randSFE2SimExtBound Cset` established in
`RandSFE.TypedPushPolyTimeTwoParty.Budgets` cannot be lowered over arbitrary simulator pre-states
(as quantified by `Machine.IsExtQueryBounded`) for any of the three two-party randomized SFE
simulators (`randSFE2SimOfBitOT`, `randSFE2SimOfHCom2`, and `randSFE2SimOfHComAnd`):

* At `Cset = ∅`, `randSFE2SimExtBound ∅ = 2` cannot be lowered to `1` (witnessed by
  `AGMWNetQ.finalizeOpen` on `gmwZeroBarrier 2`).
* At `Cset = {0}` or `Cset = {1}`, whenever `0 < wOut κ`, `randSFE2SimExtBound Cset = 6` cannot be
  lowered to `5` (witnessed by `AGMWNetQ.sendOpen` on the first masked output wire
  `gmwCodeOutBase 2`; when `wOut κ = 0`, no masked output wire exists, so the final `queryOpen`
  poll is absent).

These refutations construct explicit simulator pre-states and do not claim reachability from `init`.
All results are original library infrastructure supporting `#1212` and `#5285`, with no
computational hardness assumptions.

## Main results

* `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfBitOT_empty_one`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHCom2_empty_one`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHComAnd_empty_one`: sharpness of
  `randSFE2SimExtBound ∅ = 2`.
* `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfBitOT_five`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHCom2_five`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHComAnd_five`: sharpness of
  `randSFE2SimExtBound Cset = 6` for partial corruption when `0 < wOut κ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-! ### Shared pre-state witnesses and query-peeling helpers -/

private abbrev LiftAGMW {SubIn SubOut SubQ SubR α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 SubIn SubQ) (RoutedNetR SubOut SubR)) α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private abbrev AGMW2SimT (SubQ SubR : Type) :=
  Adversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ))
    (RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))
    (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))

private abbrev OuterProto2 (SubQ SubR : Type) :=
  Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ)))
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR)))

private abbrev GMW2Sim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :=
  maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C)

private abbrev HonSim2 {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) :=
  compSim (randSFEHonestSim 2 wIn wRand)
    (hybridSim (compSim (GMW2Sim wIn wRand wOut C) (hybridSim S)))

private abbrev HonestRun2 {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)) α)
    (b : ℕ) : Prop :=
  ProbOracleComp.IsQueryBounded
    ((randSFEHonestSim 2 wIn wRand κ Cset).runFrom (LiftAGMW p) PUnit.unit) b

private theorem peel_honest_query {α : Type} {wIn wRand : ℕ → ℕ} {κ b : ℕ}
    {Cset : Finset (Fin 2)} {q : GMWCircuitFamilyIdealQ 2}
    {k : GMWCircuitFamilyIdealR 2 →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)) α}
    (h : HonestRun2 wIn wRand κ Cset (queryNet q >>= k) b) :
    1 ≤ b ∧ ∀ r, HonestRun2 wIn wRand κ Cset
      (k (subReply (randSFESimReply (.inr (.inr q)) r))) (b - 1) := by
  have h1 : (randSFEHonestSim 2 wIn wRand κ Cset).runFrom (LiftAGMW (queryNet q >>= k)) PUnit.unit =
      queryNet (randSFESimQuery (wIn κ) (wRand κ) (.inr (.inr q))) >>= fun r =>
        (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
          (LiftAGMW (k (subReply (randSFESimReply (.inr (.inr q)) r)))) PUnit.unit := by
    dsimp only [LiftAGMW, liftSubNet, queryNet, ProbOracleComp.query]
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, bind_map_left]
    refine (Machine.runFrom_bind (randSFEHonestSim 2 wIn wRand κ Cset) _ _ PUnit.unit).trans ?_
    refine (congrArg (· >>= _)
      (Machine.runFrom_query (randSFEHonestSim 2 wIn wRand κ Cset) _ PUnit.unit)).trans ?_
    dsimp only [randSFEHonestSim, randSFESimQuery, randSFESimReply, StateT.run, StateT.lift]
    exact (bind_map_left _ _ _).trans
      (congrArg (OracleComp.query _ >>= ·) (funext fun _ => pure_bind _ _))
  rw [HonestRun2, h1] at h
  exact OracleComp.IsCostBounded.liftBind_iff.mp h

private def witnessDense2 (M : ℕ) (opd : List (Fin 2 → Bool)) (ca : Bool) : DenseAuthState 2 where
  wires := List.replicate M (some false)
  inputVal := List.replicate M (fun _ => none)
  wireCmd := List.replicate M (fun _ => none)
  openVote := List.replicate M (fun _ _ => true)
  opened := opd
  aborted := false
  canAbort := ca

private theorem witnessDense2_valid (M : ℕ) {opd : List (Fin 2 → Bool)}
    (hopd : opd.length = M) (ca : Bool) : (witnessDense2 M opd ca).Valid M :=
  ⟨by simp [witnessDense2], by simp [witnessDense2], by simp [witnessDense2],
    by simp [witnessDense2], hopd, fun row hr _ _ h => by
      rw [List.eq_of_mem_replicate hr] at h
      cases h⟩

private theorem syncHonest_false_eq (M wI : ℕ) (spec : List (ℕ × AuthGMWWireOp 2))
    (ow : Fin 2 → List ℕ) (Cset : Finset (Fin 2)) {s : DenseAuthState 2} (hs : s.Valid M) :
    s.syncHonest M wI spec ow Cset (fun _ => false) = s := by
  rw [DenseAuthState.syncHonest_eq]
  rcases s with ⟨_, _, _, _, _, _, _⟩
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, DenseAuthState.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.ext_getElem
      (by simp [hs.inputVal_length, hs.wireCmd_length, hs.openVote_length]) fun i _ hi => by
        simp [List.getD_eq_getElem?_getD, hi]

private theorem setRow_update_getD_self {opd : List (Fin 2 → Bool)} {w : ℕ}
    (hw : w < opd.length) (r : Fin 2) :
    (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)).getD
      w (fun _ => false) r = true := by
  simp only [DenseAuthState.setRow, List.getD_eq_getElem?_getD, List.getElem?_set_self hw,
    Option.getD_some]
  change (Vector.ofFn (Function.update (opd[w]?.getD fun _ => false) r true))[r.val] = true
  rw [Vector.getElem_ofFn, Fin.eta, Function.update_self]

private theorem peel_gmw2_poll {α : Type} {wIn wRand wOut : ℕ → ℕ}
    {D : (κ : ℕ) → Circuit Boolean.signature (2 * (wIn κ + wRand κ)) (2 * wOut κ)}
    {κ b : ℕ} {Cset : Finset (Fin 2)} {q : RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2)}
    {sD : DenseAuthState 2} (hsD : sD.Valid (gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code))
    (body : DenseAuthState 2 →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2))
        (GMWCircuitFamilyRealR 2 × DenseAuthState 2))
    (hhd : ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).handle
        (.inr (.inr q))).run sD =
      gmwFamilyPollSubmitted 2 >>= fun sub =>
        body ((sD.normalizeCap (gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code)).syncHonest
          (gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code) (wIn κ + wRand κ)
          (gmwCodeWireSpec 2 (wIn κ + wRand κ) (D κ).code)
          (gmwCodePartyOpenWires 2 (wIn κ + wRand κ) (D κ).code) Cset sub))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR 2) → ProbOracleComp AGMWIdealNetSpec α)
    (h : HonestRun2 wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (LiftAGMW (queryNet q >>= k)) sD) b) :
    HonestRun2 wIn wRand κ Cset
      (body sD >>= fun p =>
        (maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
          (LiftAGMW (k (subReply p.1))) p.2) (b - 1) := by
  let M := gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code
  let cont : GMWCircuitFamilyRealR 2 × DenseAuthState 2 → _ := fun p =>
    (maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
      (LiftAGMW (k (subReply p.1))) p.2
  have hrun : (maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
      (LiftAGMW (queryNet q >>= k)) sD =
      ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).handle
        (.inr (.inr q))).run sD >>= cont := by
    simp only [LiftAGMW, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, bind_map_left]
    rfl
  rw [hrun, hhd] at h
  dsimp only [gmwFamilyPollSubmitted] at h
  have h1 := (peel_honest_query (by
    rw [bind_assoc] at h
    exact h)).2 (.inr .ack)
  dsimp only [randSFESimReply, subReply] at h1
  have h1' : HonestRun2 wIn wRand κ Cset
      (body ((sD.normalizeCap M).syncHonest M (wIn κ + wRand κ)
        (gmwCodeWireSpec 2 (wIn κ + wRand κ) (D κ).code)
        (gmwCodePartyOpenWires 2 (wIn κ + wRand κ) (D κ).code) Cset (fun _ => false)) >>= cont)
      (b - 1) := by
    exact h1
  rwa [DenseAuthState.normalizeCap_eq_self_of_valid hsD,
    syncHonest_false_eq M _ _ _ Cset hsD] at h1'

private theorem peel_deliverOpen_witness {α : Type} {wIn wRand wOut : ℕ → ℕ}
    {D : (κ : ℕ) → Circuit Boolean.signature (2 * (wIn κ + wRand κ)) (2 * wOut κ)}
    {κ b w : ℕ} {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ)
    {opd : List (Fin 2 → Bool)} {ca : Bool} {r : Fin 2}
    (hopd : opd.length = gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code)
    (hw : w < gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code)
    (hfalse : opd.getD w (fun _ => false) r = false)
    (hdel : (decide (r ∈ Cset) ||
      (gmwCodePartyOpenWires 2 (wIn κ + wRand κ) (D κ).code r).all fun u =>
        (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r
          true)).toArray.getD u (fun _ => false) r) = true)
    (k : AuthGMWBackR 2 → ProbOracleComp AGMWIdealNetSpec α)
    (h : HonestRun2 wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (LiftAGMW (qAGMWIdealBack (.deliverOpen w r) >>= k))
        (witnessDense2 (gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code) opd ca)) b) :
    1 ≤ b - 1 - Cset.card ∧ HonestRun2 wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (LiftAGMW (k .ack))
        (witnessDense2 (gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code)
          (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true))
          ca)) (b - 1 - Cset.card - 1) := by
  let M := gmwCodeCap 2 (wIn κ + wRand κ) (D κ).code
  let sD := witnessDense2 M opd ca
  have hsb : (sD.stepBackdoor M (.deliverOpen w r)).2 =
      witnessDense2 M (DenseAuthState.setRow opd w
        (Function.update (opd.getD w (fun _ => false)) r true)) ca := by
    simp [sD, M, witnessDense2, DenseAuthState.stepBackdoor, hw, hfalse, List.getD_eq_getElem?_getD]
  simp only [qAGMWIdealBack, bind_assoc] at h
  have h1 := peel_gmw2_poll (witnessDense2_valid M hopd ca) (fun s₁ =>
      let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
      gmwFamilyDeliverOpenSync (wIn κ + wRand κ) (D κ).code Cset s₁ s₂ w r >>= fun _ =>
        pure (.inr (.inr (.inr .ack)), s₂))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU]) _ h
  dsimp only at h1
  rw [hsb] at h1
  dsimp only [gmwFamilyDeliverOpenSync, sD, witnessDense2] at h1
  rw [setRow_update_getD_self (hopd.symm ▸ hw) r, hfalse] at h1
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, gmwFamilyFlushCorrupt, bind_assoc] at h1
  have hflush : ∀ {β : Type} {tail : ProbOracleComp
      (netSpec (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2)) β},
      HonestRun2 wIn wRand κ Cset
        (List.foldlM (fun _ c =>
          if c ∈ Cset then
            queryNet (Sum.inl (c, SFEInput.input
              (gmwFamilyExtractInput (wIn κ + wRand κ) (witnessDense2 M opd ca) c)) :
              GMWCircuitFamilyIdealQ 2) >>= fun _ => pure ()
          else pure ()) () (List.finRange 2) >>= fun _ => tail) (b - 1) →
      HonestRun2 wIn wRand κ Cset tail (b - 1 - Cset.card) := by
    intro β tail h0
    by_cases h0m : (0 : Fin 2) ∈ Cset <;> by_cases h1m : (1 : Fin 2) ∈ Cset
    · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) hneU
    · have hc : Cset = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0m, fun i hi => by fin_cases i <;> first | rfl | exact absurd hi h1m⟩
      subst hc
      simpa [List.finRange_succ, List.finRange_zero, bind_assoc, pure_bind] using
        (peel_honest_query (by
          simpa [List.finRange_succ, List.finRange_zero, bind_assoc, pure_bind] using h0)).2
          (.inl none)
    · have hc : Cset = {1} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h1m, fun i hi => by fin_cases i <;> first | rfl | exact absurd hi h0m⟩
      subst hc
      simpa [List.finRange_succ, List.finRange_zero, bind_assoc, pure_bind] using
        (peel_honest_query (by
          simpa [List.finRange_succ, List.finRange_zero, bind_assoc, pure_bind] using h0)).2
          (.inl none)
    · have hc : Cset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i => by
        fin_cases i <;> assumption
      subst hc
      simpa [List.finRange_succ, List.finRange_zero, pure_bind] using h0
  have h2 := hflush h1
  rw [hdel, ite_eq_left rfl] at h2
  simp only [bind_assoc, pure_bind] at h2
  obtain ⟨hle, h3⟩ := peel_honest_query h2
  exact ⟨hle, h3 (.inr .ack)⟩

private def witnessAGMWState (Cset : Finset (Fin 2)) (w : ℕ) (r : Fin 2) : AGMWSimWordState :=
  let mId := agmwMulPad w r
  let bk : HComWordState :=
    { cap := 6 * w + 7, openDelivered := [agmwLinOpen w r], opened := [(agmwLinOpen w r, false)] }
  let emptyBk : HComWordState := { cap := 6 * w + 7 }
  let hm0 : HComMulWordState :=
    { HComMulWordState.init (6 * w + 7) Cset with
      flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] }
      hcomAnd := { hcom := { bank0 := if r = 0 then emptyBk else bk
                             bank1 := if r = 0 then bk else emptyBk } } }
  let p : AGMWPartyWordState := { openStarted := [(w, r)] }
  { parties := { party0 := p, party1 := p }, hm := hm0 }

private theorem witnessAGMWState_mul_some (Cset : Finset (Fin 2)) (w : ℕ) (r i : Fin 2) :
    (agmwExtractMulShare ((witnessAGMWState Cset w r).hm.stepInput i
      (.queryMul (agmwMulPad w r))).1).isSome = true := by
  have h1 := congrArg Prod.fst
    (HComMulWordState.stepInput_toHComMulState i (.queryMul (agmwMulPad w r))
      (witnessAGMWState Cset w r).hm)
  have hm : agmwMulPad w r < 6 * w + 7 := by
    simp only [agmwMulPad]
    omega
  have hcase : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [h1]
  rcases hcase i with rfl | rfl <;> rcases hcase r with rfl | rfl <;>
    (simp only [HComMulState.stepInput, HComMulWordState.toHComMulState, HComMulWordState.mulSlot,
      HComMulState.cap, HComMulWordState.init, witnessAGMWState,
      HComAndWordState.toHComAndState_hcom, HCom2WordState.toHCom2State, HCom2WordState.bank,
      HComWordState.toHComState, mkBool2, agmwExtractMulShare, Fin.isValue, h10, ↓reduceIte]
     rw [ite_eq_left ?_]
     · simp only [List.contains_cons, List.lookup, beq_self_eq_true, Bool.true_or, ↓reduceIte]
       rfl
     · simp only [agmwMulPad, Fin.val_zero, Fin.val_one]
       omega)

private theorem witnessAGMWState_open_some (Cset : Finset (Fin 2)) (w : ℕ) (r : Fin 2) :
    (agmwExtractOpened ((witnessAGMWState Cset w r).hm.stepInput r
      (.queryOpen (agmwLinOpen w r))).1).isSome = true := by
  have h1 := congrArg Prod.fst
    (HComMulWordState.stepInput_toHComMulState r (.queryOpen (agmwLinOpen w r))
      (witnessAGMWState Cset w r).hm)
  have hm : ((agmwLinOpen w r).all fun x => decide (x < 6 * w + 7)) = true := by
    simp only [agmwLinOpen, agmwSlotShare, agmwSlotPad, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hcase : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [h1]
  rcases hcase r with rfl | rfl
  · have hsub : (1 - 0 : Fin 2) ≠ 0 := by decide
    simp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepReceiver, HComMulWordState.toHComMulState,
      HComMulState.cap, HComAndWordState.toHComAndState_hcom,
      HCom2WordState.toHCom2State, HCom2WordState.bank, HComWordState.toHComState,
      witnessAGMWState, agmwExtractOpened, Fin.isValue, hsub, ↓reduceIte]
    rw [ite_eq_left hm]
    simp only [List.contains_cons, List.lookup, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      Option.map_some]
    rfl
  · have hsub : (1 - 1 : Fin 2) = 0 := by decide
    simp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepReceiver, HComMulWordState.toHComMulState,
      HComMulState.cap, HComAndWordState.toHComAndState_hcom,
      HCom2WordState.toHCom2State, HCom2WordState.bank, HComWordState.toHComState,
      witnessAGMWState, agmwExtractOpened, Fin.isValue, h10, hsub, ↓reduceIte]
    rw [ite_eq_left hm]
    simp only [List.contains_cons, List.lookup, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      Option.map_some]
    rfl

private abbrev OuterHandle2 {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ)
    (sAG : AGMWSimWordState) (sD : DenseAuthState 2) : Prop :=
  ∃ (s : (HonSim2 wIn wRand wOut C S κ Cset).State), ∃ f,
    ((HonSim2 wIn wRand wOut C S κ Cset).handle (randSFE2OuterQ nq)).run s =
    f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
      (LiftAGMW ((GMW2Sim wIn wRand wOut C κ Cset).runFrom (LiftAGMW ((fun sAG' =>
          ((Sum.inr (Sum.inl AGMWNetR.ack) :
            RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR)), sAG')) <$>
          agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit

private theorem peel_honest_outer_agmw {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR)
    {κ b : ℕ} {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ)
    (nq : AGMWNetQ) (sAG : AGMWSimWordState) (sD : DenseAuthState 2)
    (houter : OuterHandle2 wIn wRand wOut C S κ Cset nq sAG sD)
    (h : (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).IsExtQueryBounded b) :
    HonestRun2 wIn wRand κ Cset
      ((GMW2Sim wIn wRand wOut C κ Cset).runFrom
        (LiftAGMW (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD) b := by
  obtain ⟨s, f, hs⟩ := houter
  rw [show fullCorruptionSim π _ κ Cset = _ from ite_eq_right hneU] at h
  have h1 := (OracleComp.isCostBounded_map_iff _ _ _).mp (hs ▸ h (randSFE2OuterQ nq) s)
  let G := GMW2Sim wIn wRand wOut C κ Cset
  let inner := agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG
  let gA : AGMWSimWordState → RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR) × AGMWSimWordState :=
    fun sAG' => ((Sum.inr (Sum.inl AGMWNetR.ack)), sAG')
  have hm1 : LiftAGMW (gA <$> inner) = gA <$> LiftAGMW inner := OracleComp.interpret_map _ _ _
  have hm2 : G.runFrom (gA <$> LiftAGMW inner) sD =
      Prod.map gA id <$> G.runFrom (LiftAGMW inner) sD := Machine.runFrom_map G gA _ sD
  have hm3 : LiftAGMW (Prod.map gA id <$> G.runFrom (LiftAGMW inner) sD) =
      Prod.map gA id <$> LiftAGMW (G.runFrom (LiftAGMW inner) sD) :=
    OracleComp.interpret_map _ _ _
  have hm4 : (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (Prod.map gA id <$> LiftAGMW (G.runFrom (LiftAGMW inner) sD)) PUnit.unit =
      Prod.map (Prod.map gA id) id <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (LiftAGMW (G.runFrom (LiftAGMW inner) sD)) PUnit.unit :=
    Machine.runFrom_map (randSFEHonestSim 2 wIn wRand κ Cset) _ _ PUnit.unit
  have heq : (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
      (LiftAGMW (G.runFrom (LiftAGMW (gA <$> inner)) sD)) PUnit.unit =
      Prod.map (Prod.map gA id) id <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (LiftAGMW (G.runFrom (LiftAGMW inner) sD)) PUnit.unit := by
    calc (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
          (LiftAGMW (G.runFrom (LiftAGMW (gA <$> inner)) sD)) PUnit.unit
        = (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
          (LiftAGMW (G.runFrom (gA <$> LiftAGMW inner) sD)) PUnit.unit := by rw [hm1]
      _ = (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
          (LiftAGMW (Prod.map gA id <$> G.runFrom (LiftAGMW inner) sD)) PUnit.unit := by rw [hm2]
      _ = (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
          (Prod.map gA id <$> LiftAGMW (G.runFrom (LiftAGMW inner) sD)) PUnit.unit := by rw [hm3]
      _ = _ := hm4
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp (heq ▸ h1)

private theorem not_isExtQueryBounded_empty_one_of_outer {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR) (κ : ℕ)
    (houter : ∀ nq sAG sD, OuterHandle2 wIn wRand wOut C S κ ∅ nq sAG sD) :
    ¬ (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ ∅).IsExtQueryBounded 1 := by
  intro h
  let D := xorRandCircuit 2 wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap 2 wI (D κ).code
  let w := gmwZeroBarrier 2 wI
  have hw : w < M := by
    simp only [w, M, gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  let sAG := witnessAGMWState ∅ w 0
  let opd : List (Fin 2 → Bool) := (List.replicate M (fun _ => true)).set w (fun _ => false)
  have h1 := peel_honest_outer_agmw wIn wRand wOut C π S hne (.finalizeOpen w 0) sAG
    (witnessDense2 M opd false) (houter _ _ _) h
  have hsim : agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut D κ) ∅
      (.finalizeOpen w 0) sAG =
      qAGMWIdealBack (.deliverOpen w 0) >>= fun _ =>
        pure ({ sAG with parties :=
          { sAG.parties with party0 := { openStarted := [(w, 0)], opened := [(w, false)] } } } :
          AGMWSimWordState) := by
    rw [gmwCircuitFamilyCap_eq_code]
    have hguard : agmwFinalizeOpenGuardWord M (sAG.parties.partyList 0) w 0 = true := by
      simp [sAG, witnessAGMWState, AGMW2HybridWordState.partyList, agmwFinalizeOpenGuardWord, hw]
    dsimp only [agmwSimNetWord, agmwSimFinalizeOpenWord]
    rw [hguard, witnessAGMWState_mul_some ∅ w 0 0, witnessAGMWState_open_some ∅ w 0]
    simp only [Finset.notMem_empty, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte,
      pure_bind, sAG, witnessAGMWState, AGMW2HybridWordState.setParty,
      AGMW2HybridWordState.partyList]
  rw [hsim] at h1
  have hdel : (decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) ||
      (gmwCodePartyOpenWires 2 wI (D κ).code 0).all fun u =>
        (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) 0
          true)).toArray.getD u (fun _ => false) 0) = true := by
    simp only [Finset.notMem_empty, decide_false, Bool.false_or, List.all_eq_true]
    intro u hu
    have huM : u < M := by
      simp only [gmwCodePartyOpenWires, gmwOpenWires, List.mem_cons, List.mem_map,
        List.mem_range] at hu
      rcases hu with rfl | ⟨j, hj, rfl⟩
      · exact hw
      · simp only [M, gmwCodeCap] at hj ⊢
        omega
    by_cases huw : u = w
    · subst huw
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
      exact setRow_update_getD_self (by simp [opd, huM]) 0
    · simp [DenseAuthState.setRow, opd, Array.getD_eq_getD_getElem?, huM, Ne.symm huw]
  have hle := (peel_deliverOpen_witness hne (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) hdel _ h1).1
  simp at hle

private theorem not_isExtQueryBounded_five_of_outer {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR)
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (houter : ∀ nq sAG sD, OuterHandle2 wIn wRand wOut C S κ Cset nq sAG sD) :
    ¬ (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).IsExtQueryBounded 5 := by
  intro h
  obtain ⟨r, hr⟩ := hne0
  have hsn : (1 - r) ∉ Cset := fun hsr => hneU (Finset.eq_univ_of_forall fun i => by
    fin_cases r <;> fin_cases i <;> first | exact hr | exact hsr)
  have hc1 : Cset.card = 1 := by
    have : Cset = {r} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hr, fun i hi => by fin_cases r <;> fin_cases i <;> first | rfl | exact absurd hi hsn⟩
    simp [this]
  let D := xorRandCircuit 2 wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap 2 wI (D κ).code
  let w := gmwCodeOutBase 2 wI (D κ).code
  have hw : w < M := by
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  have hwz : w ≠ gmwZeroBarrier 2 wI := by
    simp only [w, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  let sAG := witnessAGMWState Cset w r
  let opd : List (Fin 2 → Bool) := List.replicate M (fun _ => false)
  have h1 := peel_honest_outer_agmw wIn wRand wOut C π S hneU (.sendOpen w r) sAG
    (witnessDense2 M opd true) (houter _ _ _) h
  have hguard : agmwSendOpenGuardWord M (sAG.parties.partyList (1 - r)) w r = true := by
    fin_cases r <;> simp [sAG, witnessAGMWState, AGMW2HybridWordState.partyList,
      agmwSendOpenGuardWord, hw]
  dsimp only [agmwSimNetWord, agmwSimSendOpenWord] at h1
  rw [gmwCircuitFamilyCap_eq_code, show decide ((1 - r) ∈ Cset) = false from decide_eq_false hsn,
    hguard, witnessAGMWState_mul_some Cset w r (1 - r)] at h1
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, hr, qAGMWIdealParty, bind_assoc] at h1
  have h2 := peel_gmw2_poll (witnessDense2_valid M (opd := opd) (by simp [opd]) true) (fun s₁ =>
      let (rep, s₂) := s₁.stepInput M r (.openTo w r)
      pure (.inr (.inr (.inl rep)), s₂))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU, ite_eq_left hr]) _ h1
  have hsi : (witnessDense2 M opd true).stepInput M r (.openTo w r) =
      (none, witnessDense2 M opd true) := by
    simp [DenseAuthState.stepInput, witnessDense2, hw, List.getD_eq_getElem?_getD]
  rw [hsi, pure_bind] at h2
  have h3 := (peel_deliverOpen_witness hneU (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) (by simp [hr]) _ h2).2
  set opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)
  have h4 := peel_gmw2_poll
    (witnessDense2_valid M (opd := opd') (by simp [opd', DenseAuthState.setRow, opd]) true)
    (fun s₁ => gmwFamilyCorruptOpenReply wI (D κ).code s₁ r w >>=
      fun rep => pure (.inr (.inr (.inl rep)), s₁))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU, ite_eq_left hr]) _ h3
  dsimp only [gmwFamilyCorruptOpenReply, witnessDense2] at h4
  rw [show decide (w < gmwCodeCap 2 wI (D κ).code) = true from decide_eq_true hw,
    setRow_update_getD_self (by simp [opd, hw]) r, Bool.and_self, ite_eq_left rfl,
    ite_eq_right hwz, ite_eq_left (le_refl w)] at h4
  simp only [bind_assoc] at h4
  have hle := (peel_honest_query h4).1
  omega

/-! ### Specialized sharpness theorems -/

/-- Pre-state sharpness at `Cset = ∅` for `randSFE2SimOfBitOT`:
`randSFE2SimExtBound ∅ = 2` cannot be lowered to `1`. -/
theorem not_isExtQueryBounded_randSFE2SimOfBitOT_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) :
    ¬ (randSFE2SimOfBitOT wIn wRand wOut C κ ∅).IsExtQueryBounded 1 :=
  not_isExtQueryBounded_empty_one_of_outer wIn wRand wOut C _ _ κ
    (randSFE2OfBitOT_exists_outer_handle wIn wRand wOut C κ ∅)

/-- Pre-state sharpness at `Cset = ∅` for `randSFE2SimOfHCom2`:
`randSFE2SimExtBound ∅ = 2` cannot be lowered to `1`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHCom2_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) :
    ¬ (randSFE2SimOfHCom2 wIn wRand wOut C κ ∅).IsExtQueryBounded 1 :=
  not_isExtQueryBounded_empty_one_of_outer wIn wRand wOut C _ _ κ
    (randSFE2OfHCom2_exists_outer_handle wIn wRand wOut C κ ∅)

/-- Pre-state sharpness at `Cset = ∅` for `randSFE2SimOfHComAnd`:
`randSFE2SimExtBound ∅ = 2` cannot be lowered to `1`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHComAnd_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) :
    ¬ (randSFE2SimOfHComAnd wIn wRand wOut C κ ∅).IsExtQueryBounded 1 :=
  not_isExtQueryBounded_empty_one_of_outer wIn wRand wOut C _ _ κ
    (randSFE2OfHComAnd_exists_outer_handle wIn wRand wOut C κ ∅)

/-- Pre-state sharpness at partial corruption (`{0}` or `{1}`) for `randSFE2SimOfBitOT` whenever
`0 < wOut κ`: `randSFE2SimExtBound Cset = 6` cannot be lowered to `5`. -/
theorem not_isExtQueryBounded_randSFE2SimOfBitOT_five (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFE2SimOfBitOT wIn wRand wOut C κ Cset).IsExtQueryBounded 5 :=
  not_isExtQueryBounded_five_of_outer wIn wRand wOut C _ _ hwOut hne0 hneU
    (randSFE2OfBitOT_exists_outer_handle wIn wRand wOut C κ Cset)

/-- Pre-state sharpness at partial corruption (`{0}` or `{1}`) for `randSFE2SimOfHCom2` whenever
`0 < wOut κ`: `randSFE2SimExtBound Cset = 6` cannot be lowered to `5`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHCom2_five (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).IsExtQueryBounded 5 :=
  not_isExtQueryBounded_five_of_outer wIn wRand wOut C _ _ hwOut hne0 hneU
    (randSFE2OfHCom2_exists_outer_handle wIn wRand wOut C κ Cset)

/-- Pre-state sharpness at partial corruption (`{0}` or `{1}`) for `randSFE2SimOfHComAnd` whenever
`0 < wOut κ`: `randSFE2SimExtBound Cset = 6` cannot be lowered to `5`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHComAnd_five (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).IsExtQueryBounded 5 :=
  not_isExtQueryBounded_five_of_outer wIn wRand wOut C _ _ hwOut hne0 hneU
    (randSFE2OfHComAnd_exists_outer_handle wIn wRand wOut C κ Cset)

end Cslib.Crypto.Protocols.UC
