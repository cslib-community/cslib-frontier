/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Core Simulation Invariants and Component Equivalences for `hComMulSimWord`

Proves the reachable ideal-state invariant `IdealWF` on `HComMulState` (preserving `sF.cap = c` and
`MulSpec.inBounds c` across all `fHComMul` transitions and `ProbOracleComp.runWith` executions),
association-list update laws, `HComAndWordState` loop and AND-slot inspection equivalences,
`MulOTWordState` transition equivalences, and initial-state correspondence `toSimState_init` for
`hComMulSimWord` (`HComMulSimWord.Core`, #1212).

Full single-step handler and execution equivalence (`execMachine_hComMulSimWord_step`) builds on
these lemmas in the follow-up equivalence module.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.IdealWF`: reachable invariant on
  `HComMulState` justifying the `MulSpec.inBounds` filter in `simInitRWord` and `simStartOT1Word`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.idealWF_init`, `idealWF_stepInput`,
  `idealWF_stepBackdoor`, `idealWF_runWith`: initialization, single-step, and `runWith`
  preservation of `IdealWF` for `(fHComMul cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.toSimState_init`: initial simulator word
  state `HComMulSimWordState.init` abstracts to `HComMulSimState.init`.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.andSlotIsIdle_eq`, `andSlotIsVerified_eq`,
  `setBitsRangeWord_eq`, `commitZerosRangeWord_eq`, `pollRangeWord_eq`, `setOpenedPairWord_eq`,
  `setOpenedB2Word_eq`, `openB2Word_eq`, `checkRecvWord_eq`, `checkRecvHonestWord_eq`,
  `verifyB2SimWord_eq`, `extractShare0_eq`, `extractShare1_eq`: exact equivalence of word-state
  `HComAndWordState` inspections, loops, and Beaver extractors.
* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.ot_recvOut_eq`, `ot_stepIn_eq`,
  `ot_stepBack_eq`, `populateP1ChoicesWord_eq`, `sampleOrPure_deriveA?_eq`: exact equivalence of
  `MulOTWordState` transitions, `populateP1ChoicesWord`, and lazy `deriveA?` sampling.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Cslib.BitString
open Cslib.ForMathlib.List (lookup_cons_eq_functionUpdate contains_cons_eq_functionUpdate)

/-! ### Reachable invariant on `HComMulState` -/

/-- Reachable invariant on `fHComMul`'s state: capacity equals `c` and every recorded `MulSpec`
request satisfies `MulSpec.inBounds c`. -/
@[expose] def IdealWF (c : ℕ) (sF : HComMulState) : Prop :=
  sF.cap = c ∧ ∀ mId i sp, (sF.mulSlots mId).req i = some sp → sp.inBounds c = true

/-- `HComMulState.init c C` satisfies `IdealWF c`. -/
theorem idealWF_init (c : ℕ) (C : Finset (Fin 2)) : IdealWF c (HComMulState.init c C) :=
  ⟨rfl, fun _ _ _ h => by cases h⟩

private theorem hcom_stepSender_cap (x : HComInput) (b : HComState) :
    (b.stepSender x).2.cap = b.cap := by
  cases x <;> dsimp only [HComState.stepSender] <;> split_ifs
  all_goals rfl

private theorem hcom_stepBackdoor_cap (q : HComBackdoor) (b : HComState) :
    (b.stepBackdoor q).2.cap = b.cap := by
  cases q <;> dsimp only [HComState.stepBackdoor] <;> split_ifs
  all_goals rfl

private theorem hcomAnd_stepInput_cap (i : Fin 2) (x : HComAndInput) (h : HComAndState) :
    ((h.stepInput i x).2.hcom.bank 0).cap = (h.hcom.bank 0).cap := by
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput]
    by_cases hi : (0 : Fin 2) = i
    · subst hi
      simpa only [Function.update_self] using hcom_stepSender_cap _ (h.hcom.bank 0)
    · simp only [Function.update_of_ne hi]
  | queryCommit _ | queryOpen _ => rfl
  | proveAnd _ _ _ => dsimp only [HComAndState.stepInput]; split_ifs <;> rfl
  | queryAnd _ _ idD =>
    dsimp only [HComAndState.stepInput]
    cases h.andSlots (1 - i) idD <;> dsimp only
    split_ifs <;> rfl

private theorem hcomAnd_stepBackdoor_cap (q : HComAndBackdoor) (h : HComAndState) :
    ((h.stepBackdoor q).2.hcom.bank 0).cap = (h.hcom.bank 0).cap := by
  cases q with
  | hcom bq =>
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
    by_cases hi : (0 : Fin 2) = bq.sender
    · rw [hi, Function.update_self, hcom_stepBackdoor_cap]
    · simp only [Function.update_of_ne hi]
  | queryAnd sender idD | abortAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases h.andSlots sender idD <;> rfl
  | deliverAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    split_ifs
    · cases h.andSlots sender idD <;> rfl
    · rfl

private theorem idealWF_setMul_sameReq {c mId : ℕ} {s : HComMulState} {slot : MulSlot}
    (hs : IdealWF c s) (hreq : slot.req = (s.mulSlots mId).req) :
    IdealWF c (s.setMul mId slot) := by
  refine ⟨hs.1, fun m' i sp h => ?_⟩
  dsimp only [HComMulState.setMul] at h
  by_cases hm : m' = mId
  · subst hm
    rw [Function.update_self, hreq] at h
    exact hs.2 m' i sp h
  · rw [Function.update_of_ne hm] at h
    exact hs.2 m' i sp h

private theorem idealWF_setBankBit {c : ℕ} {s : HComMulState} (hs : IdealWF c s)
    (p : Fin 2) (id : ℕ) (b : Bool) : IdealWF c (s.setBankBit p id b) := by
  refine ⟨?_, hs.2⟩
  dsimp only [HComMulState.cap, HComMulState.setBankBit]
  by_cases hp : (0 : Fin 2) = p
  · subst hp
    rw [Function.update_self]
    exact hs.1
  · rw [Function.update_of_ne hp]
    exact hs.1

/-- `HComMulState.stepInput` preserves `IdealWF c`. -/
theorem idealWF_stepInput {c : ℕ} {s : HComMulState} (hs : IdealWF c s)
    (i : Fin 2) (x : HComMulInput) : IdealWF c (s.stepInput i x).2 := by
  have hh (y : HComAndInput) : IdealWF c (s.stepHComAnd i y).2 :=
    ⟨(hcomAnd_stepInput_cap i y s.hcomAnd).trans hs.1, hs.2⟩
  cases x with
  | commit id b => exact hh (.commit id b)
  | openLin ids => exact hh (.openLin ids)
  | proveAnd a b d => exact hh (.proveAnd a b d)
  | queryCommit id =>
    rw [HComMulState.stepInput_queryCommit_snd]
    exact hs
  | queryOpen ids =>
    rw [HComMulState.stepInput_queryOpen_snd]
    exact hs
  | queryAnd a b d =>
    rw [HComMulState.stepInput_queryAnd_snd]
    exact hs
  | queryMul mId =>
    rw [HComMulState.stepInput_queryMul_snd]
    exact hs
  | reqMul mId sp =>
    dsimp only [HComMulState.stepInput]
    split_ifs with hg
    · have hsp : sp.inBounds c = true := by
        simp only [Bool.and_eq_true] at hg
        exact hs.1 ▸ hg.1.2
      refine ⟨hs.1, fun m' i' sp' h => ?_⟩
      dsimp only [HComMulState.setMul] at h
      by_cases hm : m' = mId
      · subst hm
        rw [Function.update_self] at h
        dsimp only at h
        by_cases hi : i' = i
        · subst hi
          rw [Function.update_self, Option.some.injEq] at h
          exact h ▸ hsp
        · rw [Function.update_of_ne hi] at h
          exact hs.2 m' i' sp' h
      · rw [Function.update_of_ne hm] at h
        exact hs.2 m' i' sp' h
    · exact hs

private theorem idealWF_of_mem_pure {c : ℕ} {r r' : HComMulBackR} {s s' : HComMulState}
    (h : (r', s') ∈ (ProbComp.eval (pure (r, s))).support) (hs : IdealWF c s) :
    IdealWF c s' := by
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).2 ▸ hs

/-- Every supported outcome of `HComMulState.stepBackdoor` preserves `IdealWF c`. -/
theorem idealWF_stepBackdoor {c : ℕ} {s : HComMulState} (hs : IdealWF c s)
    (q : HComMulBackdoor) {r : HComMulBackR} {s' : HComMulState}
    (h : (r, s') ∈ (s.stepBackdoor q).eval.support) : IdealWF c s' := by
  cases q with
  | hcomAnd bq =>
    exact idealWF_of_mem_pure h ⟨(hcomAnd_stepBackdoor_cap bq s.hcomAnd).trans hs.1, hs.2⟩
  | queryMul _ =>
    dsimp only [HComMulState.stepBackdoor] at h
    split_ifs at h <;> exact idealWF_of_mem_pure h hs
  | abortMul _ _ =>
    dsimp only [HComMulState.stepBackdoor] at h
    split_ifs at h
    · exact idealWF_of_mem_pure h (idealWF_setMul_sameReq hs rfl)
    all_goals exact idealWF_of_mem_pure h hs
  | commitMulOut mId i =>
    dsimp only [HComMulState.stepBackdoor] at h
    cases hr0 : (s.mulSlots mId).req 0 <;> cases hsh : (s.mulSlots mId).shares <;>
      simp only [hr0, hsh] at h
    case some.some sp uv =>
      rcases uv with ⟨u, v⟩
      dsimp only at h
      split_ifs at h
      all_goals first
        | (apply idealWF_of_mem_pure h
           apply idealWF_setBankBit
           exact idealWF_setMul_sameReq hs rfl)
        | exact idealWF_of_mem_pure h hs
    all_goals (split_ifs at h <;> exact idealWF_of_mem_pure h hs)
  | deliverMul mId i =>
    dsimp only [HComMulState.stepBackdoor] at h
    cases hr0 : (s.mulSlots mId).req 0 <;> cases hsh : (s.mulSlots mId).shares <;>
      simp only [hr0, hsh] at h
    case some.some sp uv =>
      rcases uv with ⟨u, v⟩
      dsimp only at h
      split_ifs at h
      all_goals first
        | exact idealWF_of_mem_pure h (idealWF_setMul_sameReq hs rfl)
        | exact idealWF_of_mem_pure h hs
    all_goals (split_ifs at h <;> exact idealWF_of_mem_pure h hs)
  | computeMul mId cs =>
    dsimp only [HComMulState.stepBackdoor] at h
    cases hr0 : (s.mulSlots mId).req 0 <;> cases hr1 : (s.mulSlots mId).req 1 <;>
      simp only [hr0, hr1] at h
    case some.some sp0 sp1 =>
      cases ha : (s.hcomAnd.hcom.bank 0).bits sp0.idA <;>
        cases hb : (s.hcomAnd.hcom.bank 1).bits sp0.idB <;> simp only [ha, hb] at h
      case some.some a b =>
        split_ifs at h
        · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
          rcases h with ⟨u, -, hu⟩
          exact idealWF_of_mem_pure hu (idealWF_setMul_sameReq hs rfl)
        · exact idealWF_of_mem_pure h (idealWF_setMul_sameReq hs rfl)
        all_goals exact idealWF_of_mem_pure h hs
      all_goals (split_ifs at h <;> exact idealWF_of_mem_pure h hs)
    all_goals (split_ifs at h <;> exact idealWF_of_mem_pure h hs)

/-- Running any `HComMulIdealNetSpec` program against `idealNetOracle (fHComMul cap) C` preserves
`IdealWF c`. -/
theorem idealWF_runWith {α : Type} (cap : ℕ → ℕ) (C : Finset (Fin 2)) {c : ℕ}
    (prog : ProbOracleComp HComMulIdealNetSpec α) {sF sF' : HComMulState} {a : α}
    (hs : IdealWF c sF)
    (h : (a, sF') ∈ (ProbOracleComp.runWith (idealNetOracle (fHComMul cap) C) prog sF).support) :
    IdealWF c sF' := by
  refine ProbOracleComp.runWith_invariant (idealNetOracle (fHComMul cap) C) (IdealWF c)
    (fun q t ht _ t' hq => ?_) prog sF hs a sF' h
  rcases q with ⟨i, x⟩ | bq
  · rw [idealNetOracle_inl] at hq
    split_ifs at hq
    · simp only [fHComMul, StateT.run, ProbComp.eval_pure, PMF.pure_map] at hq
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hq)).2 ▸ idealWF_stepInput ht i x
    · rw [PMF.mem_support_pure_iff] at hq
      exact (Prod.mk.inj hq).2 ▸ ht
  · rw [idealNetOracle_inr, PMF.mem_support_map_iff] at hq
    rcases hq with ⟨⟨r, t''⟩, hr, heq⟩
    have ht'' : t'' = t' := (Prod.mk.inj heq).2
    subst ht''
    exact idealWF_stepBackdoor ht bq hr

/-! ### Association-list update and pure helper laws -/

/-- Prepending `((m, j), v)` to a `(ℕ × ℕ) × β` association list updates curried lookup. -/
theorem lookup_cons_2d {β : Type} (m j : ℕ) (v : β) (l : List ((ℕ × ℕ) × β)) :
    (fun m' j' => (((m, j), v) :: l).lookup (m', j')) =
      Function.update (fun m' j' => l.lookup (m', j')) m
        (Function.update (fun j' => l.lookup (m, j')) j (some v)) := by
  funext m' j'
  rw [congrFun (lookup_cons_eq_functionUpdate (m, j) v l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

/-- Prepending `((m, j), v)` and mapping `f` over lookup results updates curried lookup. -/
theorem lookup_cons_2d_map {β γ : Type} (f : β → γ) (m j : ℕ) (v : β)
    (l : List ((ℕ × ℕ) × β)) :
    (fun m' j' => ((((m, j), v) :: l).lookup (m', j')).map f) =
      Function.update (fun m' j' => (l.lookup (m', j')).map f) m
        (Function.update (fun j' => (l.lookup (m, j')).map f) j (some (f v))) := by
  funext m' j'
  rw [congrFun (lookup_cons_eq_functionUpdate (m, j) v l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

/-- Prepending `(m, j)` to a `ℕ × ℕ` list updates curried `contains` to `true`. -/
theorem contains_cons_2d (m j : ℕ) (l : List (ℕ × ℕ)) :
    (fun m' j' => ((m, j) :: l).contains (m', j')) =
      Function.update (fun m' j' => l.contains (m', j')) m
        (Function.update (fun j' => l.contains (m, j')) j true) := by
  funext m' j'
  rw [congrFun (contains_cons_eq_functionUpdate (m, j) l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

/-- Prepending `(m, j)` updates the `MulP0SimWord.toP0State.otData` presence table. -/
theorem otData_cons {β : Type} (v : β) (m j : ℕ) (l : List (ℕ × ℕ)) :
    (fun m' j' => if ((m, j) :: l).contains (m', j') then some v else none) =
      Function.update (fun m' j' => if l.contains (m', j') then some v else none) m
        (Function.update (fun j' => if l.contains (m, j') then some v else none) j (some v)) := by
  funext m' j'
  rw [congrFun (contains_cons_eq_functionUpdate (m, j) l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

/-- Prepending an in-bounds `(m, sp)` updates `reqGet c` via `Function.update`. -/
theorem reqGet_cons_of_inBounds {c : ℕ} (m : ℕ) {sp : MulSpec}
    (l : List (ℕ × MulSpec)) (hsp : sp.inBounds c = true) :
    (fun m' => reqGet c ((m, sp) :: l) m') =
      Function.update (fun m' => reqGet c l m') m (some sp) := by
  funext m'
  dsimp only [reqGet]
  rw [congrFun (lookup_cons_eq_functionUpdate m sp l) m']
  by_cases hm : m' = m <;> simp [Function.update, hm, hsp]

/-- Rewrites `deriveV` into the `List.ofFn` form used by `hComMulSimSub1`. -/
theorem deriveV_eq (K : ℕ) (v0 c' : Bool) (tr : ChalTriple) :
    deriveV K v0 c' tr = List.ofFn fun t : Fin K =>
      ((tr.as.getD t.val false ^^ (tr.es.getD t.val false && v0)) ^^
        (tr.ys.getD t.val false && c')) :=
  List.map_range_eq_ofFn K _

private theorem deriveA_eq (K vShift : ℕ) (c' : Bool) (vs es ys : List Bool) :
    deriveA K vShift c' vs es ys = List.ofFn fun t : Fin K =>
      ((vs.getD (vShift + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
        (ys.getD t.val false && c')) :=
  List.map_range_eq_ofFn K _

/-- `linYShift` at `shift = 0` coincides with `linY1`. -/
theorem linYShift_zero (c κ mId j : ℕ) : linYShift c κ mId j 0 = linY1 c κ mId j := by
  funext t e
  simp [linYShift, linY1]

/-- `linAShift` at `shift = 0` coincides with `linA1`. -/
theorem linAShift_zero (c κ mId j : ℕ) : linAShift c κ mId j 0 = linA1 c κ mId j := by
  funext t e
  simp [linAShift, linA1]

/-- `linYShift` at `shift = mulCheckReps κ` coincides with `linY2`. -/
theorem linYShift_K (c κ mId j : ℕ) :
    linYShift c κ mId j (mulCheckReps κ) = linY2 c κ mId j := rfl

/-- `linAShift` at `shift = mulCheckReps κ` coincides with `linA2`. -/
theorem linAShift_K (c κ mId j : ℕ) :
    linAShift c κ mId j (mulCheckReps κ) = linA2 c κ mId j := rfl

private theorem foldl_and_eq_allNat (f : ℕ → Bool) (k : ℕ) :
    (List.range k).foldl (fun acc j => acc && f j) true = allNat f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, allNat]

/-- `allLookupTrue` matches `allNat` over `l.lookup (mId, ·) == some true`. -/
theorem allLookupTrue_eq (l : List ((ℕ × ℕ) × Bool)) (mId K : ℕ) :
    allLookupTrue l mId K = allNat (fun j => l.lookup (mId, j) == some true) K :=
  foldl_and_eq_allNat _ K

/-- `allContainsPair` matches `allNat` over `l.contains (mId, ·)`. -/
theorem allContainsPair_eq (l : List (ℕ × ℕ)) (mId K : ℕ) :
    allContainsPair l mId K = allNat (fun j => l.contains (mId, j)) K :=
  foldl_and_eq_allNat _ K

/-- `extractShare1` matches the `xorRange` share extraction of `hComMulSimNetP0`. -/
theorem extractShare1_eq (c κ mId : ℕ) (d : Bool) (h : HComAndWordState) :
    extractShare1 c κ mId d h =
      (xorRange (fun j =>
          ((h.toHComAndState.hcom.bank 1).bits (slotRecvV c κ mId j 0)).getD false)
          (mulCheckReps κ) ^^
        (d && xorRange (fun j =>
          ((h.toHComAndState.hcom.bank 1).bits (slotChoiceC c κ mId j)).getD false)
          (mulCheckReps κ))) := by
  have hb : (h.toHComAndState.hcom.bank 1).bits = fun id => h.hcom.bank1.bits.lookup id := by
    rw [HComAndWordState.toHComAndState_hcom]
    rfl
  have hV : strideSlots (slotR c κ mId + 2) (2 * mulOTLen κ) (mulCheckReps κ) =
      (List.range (mulCheckReps κ)).map (fun j => slotRecvV c κ mId j 0) := by
    refine List.map_congr_left fun j _ => ?_
    dsimp only [slotRecvV]
    omega
  have hC : strideSlots (slotR c κ mId + 1) (2 * mulOTLen κ) (mulCheckReps κ) =
      (List.range (mulCheckReps κ)).map (slotChoiceC c κ mId) := rfl
  rw [hb]
  dsimp only [extractShare1]
  rw [hV, hC]
  change (xorBits (fun id => h.hcom.bank1.bits.lookup id) _ ^^
    (d && xorBits (fun id => h.hcom.bank1.bits.lookup id) _)) = _
  rw [xorBits_map_range, xorBits_map_range]

/-- `extractShare0` matches the `xorRange` share extraction of `hComMulSimNetP1`. -/
theorem extractShare0_eq (c κ mId : ℕ) (d e : Bool) (h : HComAndWordState) :
    extractShare0 c κ mId d e h =
      (((xorRange (fun j =>
          ((h.toHComAndState.hcom.bank 0).bits (slotMaskU c κ mId j 0)).getD false)
          (mulCheckReps κ) ^^
        (e && ((h.toHComAndState.hcom.bank 0).bits (slotR c κ mId)).getD false)) ^^
        (d && e))) := by
  have hb : (h.toHComAndState.hcom.bank 0).bits = fun id => h.hcom.bank0.bits.lookup id := by
    rw [HComAndWordState.toHComAndState_hcom]
    rfl
  have hU : strideSlots (slotR c κ mId + 1 + 2 * mulCheckReps κ) (2 * mulOTLen κ)
      (mulCheckReps κ) =
      (List.range (mulCheckReps κ)).map (fun j => slotMaskU c κ mId j 0) := by
    refine List.map_congr_left fun j _ => ?_
    dsimp only [slotMaskU]
    omega
  rw [hb]
  dsimp only [extractShare0]
  rw [hU]
  change ((xorBits (fun id => h.hcom.bank0.bits.lookup id) _ ^^ _) ^^ _) = _
  rw [xorBits_map_range]

/-! ### `HComAndWordState` and loop equivalence lemmas -/

/-- Reply projection of `HComAndWordState.stepInput_toHComAndState`. -/
theorem stepInput_fst (i : Fin 2) (x : HComAndInput) (h : HComAndWordState) :
    (h.stepInput i x).1 = (h.toHComAndState.stepInput i x).1 :=
  congrArg Prod.fst (HComAndWordState.stepInput_toHComAndState i x h)

/-- State projection of `HComAndWordState.stepInput_toHComAndState`. -/
theorem stepInput_snd (i : Fin 2) (x : HComAndInput) (h : HComAndWordState) :
    (h.stepInput i x).2.toHComAndState = (h.toHComAndState.stepInput i x).2 :=
  congrArg Prod.snd (HComAndWordState.stepInput_toHComAndState i x h)

/-- Reply projection of `HComAndWordState.stepBackdoor_toHComAndState`. -/
theorem stepBackdoor_fst (q : HComAndBackdoor) (h : HComAndWordState) :
    (h.stepBackdoor q).1 = (h.toHComAndState.stepBackdoor q).1 :=
  congrArg Prod.fst (HComAndWordState.stepBackdoor_toHComAndState q h)

/-- State projection of `HComAndWordState.stepBackdoor_toHComAndState`. -/
theorem stepBackdoor_snd (q : HComAndBackdoor) (h : HComAndWordState) :
    (h.stepBackdoor q).2.toHComAndState = (h.toHComAndState.stepBackdoor q).2 :=
  congrArg Prod.snd (HComAndWordState.stepBackdoor_toHComAndState q h)

/-- `andSlotIsIdle` agrees with `h.toHComAndState.andSlots sender idD == .idle`. -/
theorem andSlotIsIdle_eq (h : HComAndWordState) (sender : Fin 2) (idD : ℕ) :
    andSlotIsIdle h sender idD = (h.toHComAndState.andSlots sender idD == .idle) := by
  dsimp only [andSlotIsIdle, clearBankAbort]
  rw [stepBackdoor_fst, HComAndWordState.toHComAndState_setHCom, toHCom2State_setBank]
  dsimp only [HComAndState.stepBackdoor]
  cases h.toHComAndState.andSlots sender idD <;>
    simp [Function.update_self, HComWordState.toHComState]

/-- `andSlotIsVerified` tests whether `h.toHComAndState.andSlots sender idD` is `.verified _ _`. -/
theorem andSlotIsVerified_eq (h : HComAndWordState) (sender : Fin 2) (idD : ℕ) :
    andSlotIsVerified h sender idD =
      (match h.toHComAndState.andSlots sender idD with | .verified _ _ => true | _ => false) := by
  dsimp only [andSlotIsVerified]
  rw [stepBackdoor_fst, stepBackdoor_snd]
  dsimp only [HComAndState.stepBackdoor]
  cases hs : h.toHComAndState.andSlots sender idD <;>
    simp [HComAndState.setAnd, hs]

/-- Bridges `HComAndWordState.setBankBit` to `HComAndState.setBit`. -/
theorem toHComAndState_setBit (h : HComAndWordState) (sender : Fin 2) (id : ℕ) (b : Bool) :
    (h.setBankBit sender id b).toHComAndState = h.toHComAndState.setBit sender id b :=
  h.toHComAndState_setBankBit sender id b

/-- Bridges `HComAndWordState.setBankOpened` to `HComAndState.setOpened`. -/
theorem toHComAndState_setOpened (h : HComAndWordState) (sender : Fin 2)
    (ids : List ℕ) (val : Bool) :
    (h.setBankOpened sender ids val).toHComAndState =
      h.toHComAndState.setOpened sender ids val :=
  h.toHComAndState_setBankOpened sender ids val

/-- `setBitsRangeWord` abstracts to `setBitsList`. -/
theorem setBitsRangeWord_eq (sender : Fin 2) (base : ℕ) (slotFn : ℕ → ℕ)
    (hfn : ∀ t, base + t = slotFn t) (bs : List Bool) (k : ℕ) (h : HComAndWordState) :
    (setBitsRangeWord sender base bs k h).toHComAndState =
      setBitsList h.toHComAndState sender slotFn bs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [setBitsRangeWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toHComAndState_setBit, ih, hfn, setBitsList]

/-- `commitZerosRangeWord` abstracts to `commitListPure` on `List.replicate n false`. -/
theorem commitZerosRangeWord_eq (party : Fin 2) (base : ℕ) (slotFn : ℕ → ℕ)
    (hfn : ∀ t, base + t = slotFn t) (n k : ℕ) (h : HComAndWordState) :
    (commitZerosRangeWord party base k h).toHComAndState =
      commitListPure party slotFn (List.replicate n false) k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [commitZerosRangeWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      stepInput_snd, ih, hfn, commitListPure]
    have hget : (List.replicate n false).getD k false = false := by
      by_cases hk : k < n <;> simp [List.getD, hk]
    rw [hget]

/-- `pollRangeWord` agrees with `pollCommitsPure`. -/
theorem pollRangeWord_eq (party : Fin 2) (base : ℕ) (slotFn : ℕ → ℕ)
    (hfn : ∀ t, base + t = slotFn t) (k : ℕ) (h : HComAndWordState) :
    pollRangeWord party base k h = pollCommitsPure party slotFn k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [pollRangeWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, stepInput_fst, hfn, pollCommitsPure]

/-- `setOpenedPairWord` abstracts to `setOpenedPairLoop`. -/
theorem setOpenedPairWord_eq (c κ mId j shift : ℕ) (es ys as : List Bool) (k : ℕ)
    (h : HComAndWordState) :
    (setOpenedPairWord c κ mId j shift es ys as k h).toHComAndState =
      setOpenedPairLoop (linYShift c κ mId j shift) (linAShift c κ mId j shift)
        es ys as k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [setOpenedPairWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toHComAndState_setOpened, toHComAndState_setOpened, ih, setOpenedPairLoop]

/-- `setOpenedB2Word` abstracts to `setOpenedB2Loop`. -/
theorem setOpenedB2Word_eq (c κ mId j : ℕ) (es ys as : List Bool) (k : ℕ)
    (h : HComAndWordState) :
    (setOpenedB2Word c κ mId j es ys as k h).toHComAndState =
      setOpenedB2Loop c κ mId j es ys as k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [setOpenedB2Word] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toHComAndState_setOpened, ih, setOpenedB2Loop]

/-- `openB2Word` abstracts to `openB2Pure`. -/
theorem openB2Word_eq (c κ mId j : ℕ) (es ys : List Bool) (k : ℕ)
    (h : HComAndWordState) :
    (openB2Word c κ mId j es ys k h).toHComAndState =
      openB2Pure c κ mId j es ys k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [openB2Word] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      stepInput_snd, ih, openB2Pure]

/-- `checkRecvWord` agrees with `checkRecvPure`. -/
theorem checkRecvWord_eq (c κ mId j shift : ℕ) (es vs : List Bool) (ch : Bool) (k : ℕ)
    (h : HComAndWordState) :
    checkRecvWord c κ mId j shift es vs ch k h =
      checkRecvPure (linYShift c κ mId j shift) (linAShift c κ mId j shift)
        shift es vs ch k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [checkRecvWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, stepInput_fst, stepInput_fst, checkRecvPure]
    cases checkRecvPure (linYShift c κ mId j shift) (linAShift c κ mId j shift)
        shift es vs ch k h.toHComAndState with
    | waiting | failed => rfl
    | passed ys =>
      dsimp only [checkRecvStep, classifyOpen]
      rcases (h.toHComAndState.stepInput 1 _).1 with _ | (_ | _ | _ | _) <;>
        rcases (h.toHComAndState.stepInput 1 _).1 with _ | (_ | _ | _ | _) <;> rfl

/-- `checkRecvHonestWord` agrees with `checkRecvHonestPure`. -/
theorem checkRecvHonestWord_eq (c κ mId j shift : ℕ) (es : List Bool) (k : ℕ)
    (h : HComAndWordState) :
    checkRecvHonestWord c κ mId j shift es k h =
      checkRecvHonestPure (linYShift c κ mId j shift) (linAShift c κ mId j shift)
        es k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [checkRecvHonestWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, stepInput_fst, stepInput_fst, checkRecvHonestPure]
    cases checkRecvHonestPure (linYShift c κ mId j shift) (linAShift c κ mId j shift)
        es k h.toHComAndState with
    | waiting | failed => rfl
    | passed ys as =>
      dsimp only [checkRecvHonestStep, classifyOpen]
      rcases (h.toHComAndState.stepInput 1 _).1 with _ | (_ | _ | _ | _) <;>
        rcases (h.toHComAndState.stepInput 1 _).1 with _ | (_ | _ | _ | _) <;> rfl

/-- `verifyB2SimWord` agrees with `verifyB2SimPure`. -/
theorem verifyB2SimWord_eq (c κ mId j : ℕ) (tr : ChalTriple) (k : ℕ)
    (h : HComAndWordState) :
    verifyB2SimWord c κ mId j tr k h =
      verifyB2SimPure c κ mId j tr.es tr.ys tr.as k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [verifyB2SimWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, stepInput_fst, verifyB2SimPure]
    cases verifyB2SimPure c κ mId j tr.es tr.ys tr.as k h.toHComAndState with
    | waiting | failed => rfl
    | passed _ =>
      dsimp only [verifyB2Step, classifyOpen]
      rcases (h.toHComAndState.stepInput 0 _).1 with _ | (_ | _ | _ | _) <;> rfl

/-! ### `MulOTWordState`, `populateP1ChoicesWord`, and `toSimState_init` -/

/-- `MulOTWordState.recvOut` agrees with `(ot.get κ sid).ot.receiverOutput`. -/
theorem ot_recvOut_eq (κ : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    ot.recvOut κ sid = (ot.get κ sid).ot.receiverOutput := by
  dsimp only [MulOTWordState.recvOut, MulOTWordState.get, OTState.receiverOutput]
  cases ot.msgs.lookup sid <;> cases ot.choice.lookup sid <;> simp

/-- `MulOTWordState.stepIn` commutes with `MulOTWordState.get κ` against `multiOTStepIn`. -/
theorem ot_stepIn_eq (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    ((ot.stepIn κ i req).1, (ot.stepIn κ i req).2.get κ) =
      multiOTStepIn i req (ot.get κ) := by
  dsimp only [MulOTWordState.stepIn, multiOTStepIn, fotFixedLenInput]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | choose _ | query => simp [Function.update_eq_self]
    | send msgs =>
      have hn : (ot.get κ req.ssid).ot.senderMsgs.isNone = (ot.msgs.lookup req.ssid).isNone := by
        simp [MulOTWordState.get]
      rw [hn]
      split_ifs
      · refine Prod.ext rfl (funext fun sid' => ?_)
        dsimp only [MulOTWordState.get]
        rw [congrFun (lookup_cons_eq_functionUpdate req.ssid _ ot.msgs) sid']
        by_cases hs : sid' = req.ssid
        · subst hs
          simp only [Function.update_self, Option.map_some]
          rw [fitOTMessages_eq (length_fitOTMessages_m₀ _ _) (length_fitOTMessages_m₁ _ _)]
        · simp [Function.update_of_ne hs, MulOTWordState.get]
      · simp [Function.update_eq_self]
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | send _ => simp [Function.update_eq_self]
    | query => simp [ot_recvOut_eq, Function.update_eq_self]
    | choose b =>
      have hn : (ot.get κ req.ssid).ot.receiverChoice.isNone =
          (ot.choice.lookup req.ssid).isNone := rfl
      rw [hn]
      split_ifs
      · refine Prod.ext rfl (funext fun sid' => ?_)
        dsimp only [MulOTWordState.get]
        rw [congrFun (lookup_cons_eq_functionUpdate req.ssid b ot.choice) sid']
        by_cases hs : sid' = req.ssid <;> simp [Function.update, hs, MulOTWordState.get]
      · simp [Function.update_eq_self]

/-- Reply projection of `ot_stepIn_eq`. -/
theorem ot_stepIn_fst (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    (ot.stepIn κ i req).1 = (multiOTStepIn i req (ot.get κ)).1 :=
  congrArg Prod.fst (ot_stepIn_eq κ i req ot)

/-- State projection of `ot_stepIn_eq`. -/
theorem ot_stepIn_snd (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    (ot.stepIn κ i req).2.get κ = (multiOTStepIn i req (ot.get κ)).2 :=
  congrArg Prod.snd (ot_stepIn_eq κ i req ot)

/-- `MulOTWordState.stepBack` commutes with `MulOTWordState.get κ` against `multiOTStepBack`. -/
theorem ot_stepBack_eq (κ : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    ((ot.stepBack q).1, (ot.stepBack q).2.get κ) = multiOTStepBack q (ot.get κ) := by
  dsimp only [MulOTWordState.stepBack, multiOTStepBack, fotFixedLenBackdoor]
  cases q.query with
  | query =>
    refine Prod.ext ?_ (Function.update_eq_self _ _).symm
    simp [MulOTWordState.statusOf, MulOTWordState.get, OTState.status]
  | deliver =>
    dsimp only
    have hg : ((ot.get κ q.ssid).ot.senderMsgs.isSome &&
        (ot.get κ q.ssid).ot.receiverChoice.isSome && !(ot.get κ q.ssid).ot.aborted) =
        ((ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
          !ot.abort.contains q.ssid) := by
      simp [MulOTWordState.get]
    rw [hg]
    by_cases h : ((ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
        !ot.abort.contains q.ssid) = true
    · simp only [h, ↓reduceIte]
      refine Prod.ext rfl (funext fun sid' => ?_)
      dsimp only [MulOTWordState.get]
      rw [congrFun (contains_cons_eq_functionUpdate q.ssid ot.deliv) sid']
      by_cases hs : sid' = q.ssid <;> simp [Function.update, hs, MulOTWordState.get]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  | abort =>
    dsimp only
    have hd : (ot.get κ q.ssid).ot.delivered = ot.deliv.contains q.ssid := rfl
    rw [hd]
    by_cases h : (!ot.deliv.contains q.ssid) = true
    · simp only [h, ↓reduceIte]
      refine Prod.ext rfl (funext fun sid' => ?_)
      dsimp only [MulOTWordState.get]
      rw [congrFun (contains_cons_eq_functionUpdate q.ssid ot.abort) sid']
      by_cases hs : sid' = q.ssid <;> simp [Function.update, hs, MulOTWordState.get]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]

/-- Reply projection of `ot_stepBack_eq`. -/
theorem ot_stepBack_fst (κ : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    (ot.stepBack q).1 = (multiOTStepBack q (ot.get κ)).1 :=
  congrArg Prod.fst (ot_stepBack_eq κ q ot)

/-- State projection of `ot_stepBack_eq`. -/
theorem ot_stepBack_snd (κ : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    (ot.stepBack q).2.get κ = (multiOTStepBack q (ot.get κ)).2 :=
  congrArg Prod.snd (ot_stepBack_eq κ q ot)

/-- `populateP1ChoicesWord` abstracts to `populateP1Choices`. -/
theorem populateP1ChoicesWord_eq (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
    (ot : MulOTWordState) (k : ℕ) (st : MulP1SimWord × HComAndWordState) :
    let r := populateP1ChoicesWord c κ mId sp cs ot k st
    (r.1.toP1State c, r.2.toHComAndState) =
      populateP1Choices c κ mId sp cs (ot.get κ) k (st.1.toP1State c, st.2.toHComAndState) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [populateP1ChoicesWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      populateP1Choices, ← ih]
    dsimp only [populateP1Step, MulOTWordState.get, OTMessages.select]
    cases ot.msgs.lookup ⟨sp, mId, k⟩ with
    | none =>
      simp only [Option.map_none]
      refine Prod.ext (by simp only [MulP1SimWord.toP1State, lookup_cons_2d]) ?_
      rw [setBitsRangeWord_eq 1 _ (slotRecvV c κ mId k) (fun t => by simp [slotRecvV]),
        toHComAndState_setBit]
    | some msgs =>
      simp only [Option.map_some]
      refine Prod.ext (by simp only [MulP1SimWord.toP1State, lookup_cons_2d]) ?_
      rw [setBitsRangeWord_eq 1 _ (slotRecvV c κ mId k) (fun t => by simp [slotRecvV]),
        toHComAndState_setBit]

/-- `sampleOrPure` on `deriveA?` agrees with `sampleOrDeriveA` on `ot.get κ sid`. -/
theorem sampleOrPure_deriveA?_eq (κ vShift : ℕ) (C : Finset (Fin 2))
    (ot : MulOTWordState) (sid : MulOTSID) (es ys : List Bool) :
    sampleOrPure (mulCheckReps κ) (deriveA? κ vShift C ot sid es ys) =
      sampleOrDeriveA (mulCheckReps κ) vShift C (ot.get κ sid) es ys := by
  dsimp only [sampleOrPure, deriveA?, sampleOrDeriveA, MulOTWordState.get, OTState.receiverOutput]
  by_cases h1 : (1 : Fin 2) ∈ C <;> cases hd : ot.deliv.contains sid <;>
    cases ha : ot.abort.contains sid <;> cases hc : ot.choice.lookup sid <;>
    cases hm : ot.msgs.lookup sid <;> simp [h1, deriveA_eq]

/-- `HComMulSimWordState.init` abstracts to `HComMulSimState.init`. -/
theorem toSimState_init (c κ : ℕ) :
    (HComMulSimWordState.init c κ).toSimState c κ = HComMulSimState.init c κ := by
  dsimp only [HComMulSimWordState.toSimState, HComMulSimWordState.init, HComMulSimState.init,
    MulP0SimWord.toP0State, MulP1SimWord.toP1State, MulOTWordState.get, reqGet]
  simp only [HComAndWordState.toHComAndState_init, List.lookup_nil, List.contains_nil,
    Bool.false_eq_true, ↓reduceIte, Option.map_none]
  rfl

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
