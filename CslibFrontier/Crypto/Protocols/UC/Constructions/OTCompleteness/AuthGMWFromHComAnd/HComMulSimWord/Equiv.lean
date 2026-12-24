/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Single-Step Simulation Equivalence for `hComMulSimWord`

Proves the internal ideal-state invariant `IdealWF` and single-step closed-evaluation equivalence
`execMachine_hComMulSimWord_step` relating `hComMulSimWord cap` (`HComMulSimWord.Core`) to
`hComMulSim cap` (`HComMulSim.lean`) against `(fHComMul cap).toProtocol` (#1212). The public
execution-equivalence theorems `eval_exec_hComMulSimWord_eq` and
`eval_exec_fHComMulWord_hComMulSimWord_eq` are assembled in `HComMulSimWord.lean`.

No invariant is required on the simulator word state `HComMulSimWordState`: `IdealWF c sF` records
only that `sF.cap = c` and every `MulSpec` stored in `sF.mulSlots` satisfies `MulSpec.inBounds c`,
which holds initially and is preserved by every `fHComMul` transition.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.IdealWF`: reachable invariant on
  `HComMulState` justifying the `MulSpec.inBounds` filter in `simInitRWord` and `simStartOT1Word`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.idealWF_init`, `toSimState_init`,
  `execMachine_hComMulSimWord_step`: initialization and single-step invariant-preserving simulation
  for `execMachine (fHComMul cap).toProtocol (hComMulSimWord cap)`.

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
def IdealWF (c : ℕ) (sF : HComMulState) : Prop :=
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
  | commit id b | openLin ids =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput]
    by_cases hi : (0 : Fin 2) = i
    · subst hi
      simpa only [Function.update_self] using hcom_stepSender_cap _ (h.hcom.bank 0)
    · simp only [Function.update_of_ne hi]
  | queryCommit _ | queryOpen _ => rfl
  | proveAnd _ _ _ =>
    dsimp only [HComAndState.stepInput]
    split_ifs <;> rfl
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
  | queryAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases h.andSlots sender idD <;> rfl
  | deliverAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    split_ifs
    · cases h.andSlots sender idD <;> rfl
    · rfl
  | abortAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases h.andSlots sender idD <;> rfl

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

private theorem idealWF_stepInput {c : ℕ} {s : HComMulState} (hs : IdealWF c s)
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

private theorem idealWF_stepBackdoor {c : ℕ} {s : HComMulState} (hs : IdealWF c s)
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

private theorem idealWF_runWith {α : Type} (cap : ℕ → ℕ) (C : Finset (Fin 2)) {c : ℕ}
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

private theorem lookup_cons_2d {β : Type} (m j : ℕ) (v : β) (l : List ((ℕ × ℕ) × β)) :
    (fun m' j' => (((m, j), v) :: l).lookup (m', j')) =
      Function.update (fun m' j' => l.lookup (m', j')) m
        (Function.update (fun j' => l.lookup (m, j')) j (some v)) := by
  funext m' j'
  rw [congrFun (lookup_cons_eq_functionUpdate (m, j) v l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

private theorem lookup_cons_2d_map {β γ : Type} (f : β → γ) (m j : ℕ) (v : β)
    (l : List ((ℕ × ℕ) × β)) :
    (fun m' j' => ((((m, j), v) :: l).lookup (m', j')).map f) =
      Function.update (fun m' j' => (l.lookup (m', j')).map f) m
        (Function.update (fun j' => (l.lookup (m, j')).map f) j (some (f v))) := by
  funext m' j'
  rw [congrFun (lookup_cons_eq_functionUpdate (m, j) v l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

private theorem contains_cons_2d (m j : ℕ) (l : List (ℕ × ℕ)) :
    (fun m' j' => ((m, j) :: l).contains (m', j')) =
      Function.update (fun m' j' => l.contains (m', j')) m
        (Function.update (fun j' => l.contains (m, j')) j true) := by
  funext m' j'
  rw [congrFun (contains_cons_eq_functionUpdate (m, j) l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

private theorem otData_cons {β : Type} (v : β) (m j : ℕ) (l : List (ℕ × ℕ)) :
    (fun m' j' => if ((m, j) :: l).contains (m', j') then some v else none) =
      Function.update (fun m' j' => if l.contains (m', j') then some v else none) m
        (Function.update (fun j' => if l.contains (m, j') then some v else none) j (some v)) := by
  funext m' j'
  rw [congrFun (contains_cons_eq_functionUpdate (m, j) l) (m', j')]
  by_cases hm : m' = m <;> by_cases hj : j' = j <;> simp [Function.update, hm, hj]

private theorem reqGet_cons_of_inBounds {c : ℕ} (m : ℕ) {sp : MulSpec}
    (l : List (ℕ × MulSpec)) (hsp : sp.inBounds c = true) :
    (fun m' => reqGet c ((m, sp) :: l) m') =
      Function.update (fun m' => reqGet c l m') m (some sp) := by
  funext m'
  dsimp only [reqGet]
  rw [congrFun (lookup_cons_eq_functionUpdate m sp l) m']
  by_cases hm : m' = m <;> simp [Function.update, hm, hsp]

private theorem fitBits_eq_ofFn (l : ℕ) (xs : List Bool) :
    fitBits l xs = List.ofFn (BitString.ofList l xs) := by
  apply List.ext_getElem
  · simp [fitBits]
  · intro i hi1 hi2
    simp [fitBits, BitString.ofList]

private theorem fitMsgsWord_eq (l : ℕ) (msgs : OTMessages (List Bool)) :
    fitMsgsWord l msgs = fitOTMessages l msgs := by
  simp only [fitMsgsWord, fitOTMessages, fitBits_eq_ofFn]

private theorem deriveV_eq (K : ℕ) (v0 c' : Bool) (tr : ChalTriple) :
    deriveV K v0 c' tr = List.ofFn fun t : Fin K =>
      ((tr.as.getD t.val false ^^ (tr.es.getD t.val false && v0)) ^^
        (tr.ys.getD t.val false && c')) :=
  List.map_range_eq_ofFn K _

private theorem deriveA_eq (K vShift : ℕ) (c' : Bool) (vs es ys : List Bool) :
    deriveA K vShift c' vs es ys = List.ofFn fun t : Fin K =>
      ((vs.getD (vShift + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
        (ys.getD t.val false && c')) :=
  List.map_range_eq_ofFn K _

private theorem linYShift_zero (c κ mId j : ℕ) : linYShift c κ mId j 0 = linY1 c κ mId j := by
  funext t e
  simp [linYShift, linY1]

private theorem linAShift_zero (c κ mId j : ℕ) : linAShift c κ mId j 0 = linA1 c κ mId j := by
  funext t e
  simp [linAShift, linA1]

private theorem linYShift_K (c κ mId j : ℕ) :
    linYShift c κ mId j (mulCheckReps κ) = linY2 c κ mId j := rfl

private theorem linAShift_K (c κ mId j : ℕ) :
    linAShift c κ mId j (mulCheckReps κ) = linA2 c κ mId j := rfl

private theorem foldl_and_eq_allNat (f : ℕ → Bool) (k : ℕ) :
    (List.range k).foldl (fun acc j => acc && f j) true = allNat f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, allNat]

private theorem allLookupTrue_eq (l : List ((ℕ × ℕ) × Bool)) (mId K : ℕ) :
    allLookupTrue l mId K = allNat (fun j => l.lookup (mId, j) == some true) K :=
  foldl_and_eq_allNat _ K

private theorem allContainsPair_eq (l : List (ℕ × ℕ)) (mId K : ℕ) :
    allContainsPair l mId K = allNat (fun j => l.contains (mId, j)) K :=
  foldl_and_eq_allNat _ K

private theorem extractShare1_eq (c κ mId : ℕ) (d : Bool) (h : HComAndWordState) :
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

private theorem extractShare0_eq (c κ mId : ℕ) (d e : Bool) (h : HComAndWordState) :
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

private theorem stepInput_fst (i : Fin 2) (x : HComAndInput) (h : HComAndWordState) :
    (h.stepInput i x).1 = (h.toHComAndState.stepInput i x).1 :=
  congrArg Prod.fst (HComAndWordState.stepInput_toHComAndState i x h)

private theorem stepInput_snd (i : Fin 2) (x : HComAndInput) (h : HComAndWordState) :
    (h.stepInput i x).2.toHComAndState = (h.toHComAndState.stepInput i x).2 :=
  congrArg Prod.snd (HComAndWordState.stepInput_toHComAndState i x h)

private theorem stepBackdoor_fst (q : HComAndBackdoor) (h : HComAndWordState) :
    (h.stepBackdoor q).1 = (h.toHComAndState.stepBackdoor q).1 :=
  congrArg Prod.fst (HComAndWordState.stepBackdoor_toHComAndState q h)

private theorem stepBackdoor_snd (q : HComAndBackdoor) (h : HComAndWordState) :
    (h.stepBackdoor q).2.toHComAndState = (h.toHComAndState.stepBackdoor q).2 :=
  congrArg Prod.snd (HComAndWordState.stepBackdoor_toHComAndState q h)

private theorem toHCom2State_setBank' (s : HCom2WordState) (i : Fin 2) (b : HComWordState) :
    (s.setBank i b).toHCom2State =
      { bank := Function.update s.toHCom2State.bank i b.toHComState } := by
  dsimp only [HCom2WordState.toHCom2State, HCom2WordState.setBank]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem toHComAndState_hcomSetBit (h : HComAndWordState) (sender : Fin 2)
    (id : ℕ) (b : Bool) :
    (hcomSetBit h sender id b).toHComAndState = h.toHComAndState.setBit sender id b := by
  dsimp only [hcomSetBit, HComAndState.setBit]
  rw [HComAndWordState.toHComAndState_setHCom, toHCom2State_setBank',
    HComAndWordState.toHComAndState_hcom]
  dsimp only [HCom2WordState.toHCom2State, HComWordState.toHComState]
  rw [lookup_cons_eq_functionUpdate]

private theorem toHComAndState_hcomSetOpened (h : HComAndWordState) (sender : Fin 2)
    (ids : List ℕ) (val : Bool) :
    (hcomSetOpened h sender ids val).toHComAndState =
      h.toHComAndState.setOpened sender ids val := by
  dsimp only [hcomSetOpened, HComAndState.setOpened]
  rw [HComAndWordState.toHComAndState_setHCom, toHCom2State_setBank',
    HComAndWordState.toHComAndState_hcom]
  dsimp only [HCom2WordState.toHCom2State, HComWordState.toHComState]
  rw [lookup_cons_eq_functionUpdate]

private theorem andSlotIsIdle_eq (h : HComAndWordState) (sender : Fin 2) (idD : ℕ) :
    andSlotIsIdle h sender idD = (h.toHComAndState.andSlots sender idD == .idle) := by
  dsimp only [andSlotIsIdle, clearBankAbort]
  rw [stepBackdoor_fst, HComAndWordState.toHComAndState_setHCom, toHCom2State_setBank']
  dsimp only [HComAndState.stepBackdoor]
  cases h.toHComAndState.andSlots sender idD <;>
    simp [Function.update_self, HComWordState.toHComState]

private theorem andSlotIsVerified_eq (h : HComAndWordState) (sender : Fin 2) (idD : ℕ) :
    andSlotIsVerified h sender idD =
      (match h.toHComAndState.andSlots sender idD with | .verified _ _ => true | _ => false) := by
  dsimp only [andSlotIsVerified]
  rw [stepBackdoor_fst, stepBackdoor_snd]
  dsimp only [HComAndState.stepBackdoor]
  cases hs : h.toHComAndState.andSlots sender idD <;>
    simp [HComAndState.setAnd, hs]

private theorem setBitsRangeWord_eq (sender : Fin 2) (base : ℕ) (slotFn : ℕ → ℕ)
    (hfn : ∀ t, base + t = slotFn t) (bs : List Bool) (k : ℕ) (h : HComAndWordState) :
    (setBitsRangeWord sender base bs k h).toHComAndState =
      setBitsList h.toHComAndState sender slotFn bs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [setBitsRangeWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toHComAndState_hcomSetBit, ih, hfn, setBitsList]

private theorem commitZerosRangeWord_eq (party : Fin 2) (base : ℕ) (slotFn : ℕ → ℕ)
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

private theorem pollRangeWord_eq (party : Fin 2) (base : ℕ) (slotFn : ℕ → ℕ)
    (hfn : ∀ t, base + t = slotFn t) (k : ℕ) (h : HComAndWordState) :
    pollRangeWord party base k h = pollCommitsPure party slotFn k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [pollRangeWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, stepInput_fst, hfn, pollCommitsPure]

private theorem setOpenedPairWord_eq (c κ mId j shift : ℕ) (es ys as : List Bool) (k : ℕ)
    (h : HComAndWordState) :
    (setOpenedPairWord c κ mId j shift es ys as k h).toHComAndState =
      setOpenedPairLoop (linYShift c κ mId j shift) (linAShift c κ mId j shift)
        es ys as k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [setOpenedPairWord] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toHComAndState_hcomSetOpened, toHComAndState_hcomSetOpened, ih, setOpenedPairLoop]

private theorem setOpenedB2Word_eq (c κ mId j : ℕ) (es ys as : List Bool) (k : ℕ)
    (h : HComAndWordState) :
    (setOpenedB2Word c κ mId j es ys as k h).toHComAndState =
      setOpenedB2Loop c κ mId j es ys as k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [setOpenedB2Word] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toHComAndState_hcomSetOpened, ih, setOpenedB2Loop]

private theorem openB2Word_eq (c κ mId j : ℕ) (es ys : List Bool) (k : ℕ)
    (h : HComAndWordState) :
    (openB2Word c κ mId j es ys k h).toHComAndState =
      openB2Pure c κ mId j es ys k h.toHComAndState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [openB2Word] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      stepInput_snd, ih, openB2Pure]

private theorem checkRecvWord_eq (c κ mId j shift : ℕ) (es vs : List Bool) (ch : Bool) (k : ℕ)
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

private theorem checkRecvHonestWord_eq (c κ mId j shift : ℕ) (es : List Bool) (k : ℕ)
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

private theorem verifyB2SimWord_eq (c κ mId j : ℕ) (tr : ChalTriple) (k : ℕ)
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

private theorem ot_recvOut_eq (κ : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    ot.recvOut κ sid = (ot.get κ sid).ot.receiverOutput := by
  dsimp only [MulOTWordState.recvOut, MulOTWordState.get, OTState.receiverOutput]
  cases ot.msgs.lookup sid <;> cases ot.choice.lookup sid <;>
    simp [fitMsgsWord_eq]

private theorem ot_stepIn_eq (κ : ℕ) (i : Fin 2)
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
          simp only [Function.update_self, Option.map_some, fitMsgsWord_eq]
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

private theorem ot_stepIn_fst (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    (ot.stepIn κ i req).1 = (multiOTStepIn i req (ot.get κ)).1 :=
  congrArg Prod.fst (ot_stepIn_eq κ i req ot)

private theorem ot_stepIn_snd (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    (ot.stepIn κ i req).2.get κ = (multiOTStepIn i req (ot.get κ)).2 :=
  congrArg Prod.snd (ot_stepIn_eq κ i req ot)

private theorem ot_stepBack_eq (κ : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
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

private theorem ot_stepBack_fst (κ : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    (ot.stepBack q).1 = (multiOTStepBack q (ot.get κ)).1 :=
  congrArg Prod.fst (ot_stepBack_eq κ q ot)

private theorem ot_stepBack_snd (κ : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    (ot.stepBack q).2.get κ = (multiOTStepBack q (ot.get κ)).2 :=
  congrArg Prod.snd (ot_stepBack_eq κ q ot)

private theorem populateP1ChoicesWord_eq (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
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
        toHComAndState_hcomSetBit]
    | some msgs =>
      simp only [Option.map_some, fitMsgsWord_eq]
      refine Prod.ext (by simp only [MulP1SimWord.toP1State, lookup_cons_2d]) ?_
      rw [setBitsRangeWord_eq 1 _ (slotRecvV c κ mId k) (fun t => by simp [slotRecvV]),
        toHComAndState_hcomSetBit]

private theorem sampleOrPure_deriveA?_eq (κ vShift : ℕ) (C : Finset (Fin 2))
    (ot : MulOTWordState) (sid : MulOTSID) (es ys : List Bool) :
    sampleOrPure (mulCheckReps κ) (deriveA? κ vShift C ot sid es ys) =
      sampleOrDeriveA (mulCheckReps κ) vShift C (ot.get κ sid) es ys := by
  dsimp only [sampleOrPure, deriveA?, sampleOrDeriveA, MulOTWordState.get, OTState.receiverOutput]
  by_cases h1 : (1 : Fin 2) ∈ C <;> cases hd : ot.deliv.contains sid <;>
    cases ha : ot.abort.contains sid <;> cases hc : ot.choice.lookup sid <;>
    cases hm : ot.msgs.lookup sid <;> simp [h1, fitMsgsWord_eq, deriveA_eq]

/-- `HComMulSimWordState.init` abstracts to `HComMulSimState.init`. -/
theorem toSimState_init (c κ : ℕ) :
    (HComMulSimWordState.init c κ).toSimState c κ = HComMulSimState.init c κ := by
  dsimp only [HComMulSimWordState.toSimState, HComMulSimWordState.init, HComMulSimState.init,
    MulP0SimWord.toP0State, MulP1SimWord.toP1State, MulOTWordState.get, reqGet]
  simp only [HComAndWordState.toHComAndState_init, List.lookup_nil, List.contains_nil,
    Bool.false_eq_true, ↓reduceIte, Option.map_none]
  rfl

/-! ### `SimEq` and `RunEq` combinators -/

private def SimEq {R : Type} (c κ : ℕ)
    (pW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState))
    (pA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)) : Prop :=
  (fun p => (p.1, p.2.toSimState c κ)) <$> pW = pA

private theorem simEq_pure {R : Type} {c κ : ℕ} {r : R} {sW : HComMulSimWordState}
    {sA : HComMulSimState} (h : sW.toSimState c κ = sA) :
    SimEq c κ (pure (r, sW)) (pure (r, sA)) := by
  simp only [SimEq, map_pure, h]

private theorem simEq_bind {R α : Type} {c κ : ℕ}
    (m : ProbOracleComp HComMulIdealNetSpec α)
    {kW : α → ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState)}
    {kA : α → ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)}
    (h : ∀ a, SimEq c κ (kW a) (kA a)) :
    SimEq c κ (m >>= kW) (m >>= kA) := by
  dsimp only [SimEq] at h ⊢
  simp only [map_eq_pure_bind, bind_assoc] at h ⊢
  exact congrArg (m >>= ·) (funext h)

private theorem simEq_ite {R : Type} {c κ : ℕ} {P Q : Prop}
    [d1 : Decidable P] [d2 : Decidable Q]
    {tW eW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState)}
    {tA eA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)}
    (hPQ : P ↔ Q) (ht : P → SimEq c κ tW tA) (he : ¬ P → SimEq c κ eW eA) :
    SimEq c κ (@ite _ P d1 tW eW) (@ite _ Q d2 tA eA) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hPQ.mp h)]
    exact ht h
  · rw [ite_eq_right h, ite_eq_right (fun hq => h (hPQ.mpr hq))]
    exact he h

private noncomputable def mulOracle (cap : ℕ → ℕ) (C : Finset (Fin 2)) :
    (q : RoutedNetQ 2 HComMulInput HComMulBackdoor) → HComMulState →
      PMF (HComMulIdealNetSpec q × HComMulState) :=
  idealNetOracle (fHComMul cap) C

private def RunEq {R : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sF : HComMulState)
    (pW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState))
    (pA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)) : Prop :=
  (ProbOracleComp.runWith (mulOracle cap C) pW sF).map
      (Prod.map (fun p => (p.1, p.2.toSimState (cap κ) κ)) id) =
    ProbOracleComp.runWith (mulOracle cap C) pA sF

private theorem runEq_ite {R : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : HComMulState} {P Q : Prop} [d1 : Decidable P] [d2 : Decidable Q]
    {tW eW : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimWordState)}
    {tA eA : ProbOracleComp HComMulIdealNetSpec (R × HComMulSimState)}
    (hPQ : P ↔ Q) (ht : P → RunEq cap κ C sF tW tA) (he : ¬ P → RunEq cap κ C sF eW eA) :
    RunEq cap κ C sF (@ite _ P d1 tW eW) (@ite _ Q d2 tA eA) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hPQ.mp h)]
    exact ht h
  · rw [ite_eq_right h, ite_eq_right (fun hq => h (hPQ.mpr hq))]
    exact he h

private theorem RunEq.of_simEq {R : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : HComMulState} {pW pA} (h : SimEq (cap κ) κ pW pA) :
    RunEq (R := R) cap κ C sF pW pA := by
  dsimp only [RunEq, SimEq] at h ⊢
  rw [← h, ProbOracleComp.runWith_map]

private theorem RunEq.map_fst {R R' : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : HComMulState} (f : R → R') {pW pA} (h : RunEq cap κ C sF pW pA) :
    RunEq cap κ C sF ((fun p => (f p.1, p.2)) <$> pW) ((fun p => (f p.1, p.2)) <$> pA) := by
  dsimp only [RunEq] at h ⊢
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ← h, PMF.map_comp, PMF.map_comp]
  rfl

/-! ### Subroutine equivalence (`Sub0` and `Sub1`) -/

private theorem simEq_sub0Party (c κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (s : HComMulSimWordState) :
    SimEq c κ (simSub0PartyWord c C i x s)
      (hComMulSimSub0 c C (.inl (i, x)) (s.toSimState c κ)) := by
  have hst : ∀ y, ({ s with hcom := (s.hcom.stepInput i y).2 } : HComMulSimWordState).toSimState
      c κ = { s.toSimState c κ with hcom := ((s.toSimState c κ).hcom.stepInput i y).2 } :=
    fun y => by simp only [HComMulSimWordState.toSimState, stepInput_snd]
  dsimp only [simSub0PartyWord, hComMulSimSub0]
  by_cases hi : i ∉ C
  · rw [ite_eq_left hi, ite_eq_left hi]
    exact simEq_pure rfl
  rw [ite_eq_right hi, ite_eq_right hi]
  cases x with
  | commit id b | openLin ids =>
    dsimp only
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure (hst _)
    · exact simEq_pure (hst _)
  | proveAnd idA idB idD =>
    dsimp only
    have hidle : andSlotIsIdle s.hcom i idD =
        ((s.toSimState c κ).hcom.andSlots i idD == .idle) := andSlotIsIdle_eq s.hcom i idD
    rw [hidle]
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure (hst _)
    · exact simEq_pure (hst _)
  | queryCommit id | queryOpen ids =>
    dsimp only
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure rfl
    · rw [stepInput_fst]
      exact simEq_pure rfl
  | queryAnd idA idB idD =>
    dsimp only
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure rfl
    · refine simEq_bind _ fun o => ?_
      have hab : (s.hcom.hcom.bank (1 - i)).aborted =
          ((s.toSimState c κ).hcom.hcom.bank (1 - i)).aborted := by
        simp [HComMulSimWordState.toSimState, HCom2WordState.toHCom2State,
          HComWordState.toHComState]
      rw [hab]
      split_ifs <;> exact simEq_pure rfl
    · rw [stepInput_fst]
      exact simEq_pure rfl

private theorem simEq_sub0Back (c κ : ℕ) (C : Finset (Fin 2)) (bq : HComAndBackdoor)
    (s : HComMulSimWordState) :
    SimEq c κ (simSub0BackWord c C bq s) (hComMulSimSub0 c C (.inr bq) (s.toSimState c κ)) := by
  have hst : ({ s with hcom := (s.hcom.stepBackdoor bq).2 } : HComMulSimWordState).toSimState
      c κ = { s.toSimState c κ with hcom := ((s.toSimState c κ).hcom.stepBackdoor bq).2 } := by
    simp only [HComMulSimWordState.toSimState, stepBackdoor_snd]
  rcases bq with ⟨sender, cmd⟩ | ⟨sender, idD⟩ | ⟨sender, idD⟩ | ⟨sender, idD⟩
  · cases cmd with
    | queryCommit _ | queryOpen _ =>
      dsimp only [simSub0BackWord, hComMulSimSub0]
      split_ifs
      · exact simEq_bind _ fun _ => simEq_pure rfl
      · rw [stepBackdoor_fst]
        exact simEq_pure rfl
    | deliverCommit _ | deliverOpen _ =>
      dsimp only [simSub0BackWord, hComMulSimSub0]
      split_ifs
      · exact simEq_bind _ fun _ => simEq_pure hst
      · exact simEq_pure hst
    | abort =>
      dsimp only [simSub0BackWord, hComMulSimSub0]
      exact simEq_bind _ fun _ => simEq_pure hst
  · dsimp only [simSub0BackWord, hComMulSimSub0]
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure rfl
    · rw [stepBackdoor_fst]
      exact simEq_pure rfl
  · dsimp only [simSub0BackWord, hComMulSimSub0]
    split_ifs
    · exact simEq_bind _ fun _ => simEq_pure hst
    · exact simEq_pure hst
  · dsimp only [simSub0BackWord, hComMulSimSub0]
    refine simEq_ite ?_ (fun _ => simEq_bind _ fun _ => simEq_pure hst)
      (fun _ => simEq_pure hst)
    rw [andSlotIsVerified_eq]
    dsimp only [HComMulSimWordState.toSimState]
    cases s.hcom.toHComAndState.andSlots sender idD <;> rfl

private theorem runWith_sample_uniformBits_congr {α : Type} (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (K : ℕ) (sF : HComMulState) (kW kA : List Bool → ProbOracleComp HComMulIdealNetSpec α)
    (hk : ∀ v, v.length = K →
      ProbOracleComp.runWith (mulOracle cap C) (kW v) sF =
        ProbOracleComp.runWith (mulOracle cap C) (kA v) sF) :
    ProbOracleComp.runWith (mulOracle cap C) (ProbOracleComp.sample (uniformBits K) >>= kW) sF =
      ProbOracleComp.runWith (mulOracle cap C)
        (ProbOracleComp.sample (uniformBits K) >>= kA) sF := by
  rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun v hv => hk v ?_
  rw [eval_uniformBits, uniformList, PMF.mem_support_map_iff] at hv
  rcases hv with ⟨f, -, rfl⟩
  exact List.length_ofFn

private theorem runEq_sub1_back_default (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : HComMulState) (bq : SubSessionBackdoor MulOTSID OTBackdoor)
    (s : HComMulSimWordState) :
    RunEq cap κ C sF
      (pure ((.inr (s.ot.stepBack bq).1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply),
        { s with ot := (s.ot.stepBack bq).2 }))
      (pure (.inr (multiOTStepBack bq (s.toSimState (cap κ) κ).ot).1,
        { s.toSimState (cap κ) κ with
          ot := (multiOTStepBack bq (s.toSimState (cap κ) κ).ot).2 })) := by
  refine RunEq.of_simEq ?_
  rw [ot_stepBack_fst κ bq s.ot]
  exact simEq_pure (by simp only [HComMulSimWordState.toSimState, ot_stepBack_snd])

private theorem toSimState_sub1_lazy (c κ : ℕ) (sid : MulOTSID) (s : HComMulSimWordState)
    (v0 : Bool) {v1 v2 : List Bool} (hv1 : v1.length = mulCheckReps κ)
    (hv2 : v2.length = mulCheckReps κ) :
    let vs := v0 :: (v1 ++ v2)
    ({ s with ot := { s.ot with
        msgs := (sid, ⟨vs, vs⟩) :: s.ot.msgs, deliv := sid :: s.ot.deliv } } :
      HComMulSimWordState).toSimState c κ =
    { s.toSimState c κ with
      ot := Function.update (s.toSimState c κ).ot sid
        { (s.toSimState c κ).ot sid with
          ot := { ((s.toSimState c κ).ot sid).ot with
            senderMsgs := some ⟨vs, vs⟩, delivered := true } } } := by
  have hvs : (v0 :: (v1 ++ v2)).length = mulOTLen κ := by
    simp only [List.length_cons, List.length_append, hv1, hv2, mulOTLen]
    omega
  dsimp only [HComMulSimWordState.toSimState]
  congr 1
  funext sid'
  dsimp only [MulOTWordState.get]
  rw [congrFun (lookup_cons_eq_functionUpdate sid _ s.ot.msgs) sid',
    congrFun (contains_cons_eq_functionUpdate sid s.ot.deliv) sid']
  by_cases hs : sid' = sid
  · subst hs
    have hfit : fitOTMessages (mulOTLen κ) ⟨v0 :: (v1 ++ v2), v0 :: (v1 ++ v2)⟩ =
        ⟨v0 :: (v1 ++ v2), v0 :: (v1 ++ v2)⟩ := fitOTMessages_eq hvs hvs
    simp only [Function.update_self, Option.map_some, hfit]
  · simp [Function.update_of_ne hs, MulOTWordState.get]

private theorem runEq_sub1_deliver (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sF : HComMulState)
    (sp : MulSpec) (mId j : ℕ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simSub1BackWord (cap κ) κ C ⟨⟨sp, mId, j⟩, .deliver⟩ s)
      (hComMulSimSub1 (cap κ) κ C (.inr ⟨⟨sp, mId, j⟩, .deliver⟩) (s.toSimState (cap κ) κ)) := by
  dsimp only [simSub1BackWord, hComMulSimSub1]
  simp only [beq_self_eq_true, Bool.true_and]
  refine runEq_ite ?_ (fun _ => ?_)
    (fun _ => runEq_sub1_back_default cap κ C sF ⟨⟨sp, mId, j⟩, .deliver⟩ s)
  · simp [sub1LazyGuard, HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
      MulOTWordState.get]
  · have hch : ((s.toSimState (cap κ) κ).ot ⟨sp, mId, j⟩).ot.receiverChoice =
        s.ot.choice.lookup ⟨sp, mId, j⟩ := rfl
    rw [hch]
    cases hcl : s.ot.choice.lookup ⟨sp, mId, j⟩ with
    | none => exact RunEq.of_simEq (simEq_pure rfl)
    | some c' =>
      have hrc : ((s.toSimState (cap κ) κ).ot ⟨sp, mId, j⟩).ot.receiverChoice = some c' :=
        hch.trans hcl
      dsimp only [RunEq]
      rw [← ProbOracleComp.runWith_map]
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]
      rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
      refine congrArg _ (funext fun v0 => ?_)
      have hc1 : (s.toSimState (cap κ) κ).chal1Data mId j =
          (s.chal1Data.lookup (mId, j)).map (fun t => (t.es, t.ys, t.as)) := rfl
      have hc2 : (s.toSimState (cap κ) κ).chal2Data mId j =
          (s.chal2Data.lookup (mId, j)).map (fun t => (t.es, t.ys, t.as)) := rfl
      rw [hc1, hc2]
      have hlenV (tr : ChalTriple) :
          (deriveV (mulCheckReps κ) v0 c' tr).length = mulCheckReps κ := by simp [deriveV]
      cases s.chal1Data.lookup (mId, j) with
      | some tr1 =>
        cases s.chal2Data.lookup (mId, j) with
        | some tr2 =>
          simp only [Option.map_some, sampleOrPure, pure_bind, ← deriveV_eq,
            toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 (hlenV tr1) (hlenV tr2), hrc]
        | none =>
          simp only [Option.map_some, Option.map_none, sampleOrPure, pure_bind, ← deriveV_eq]
          exact runWith_sample_uniformBits_congr cap C _ sF _ _ fun v2 hv2 => by
            simp only [toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 (hlenV tr1) hv2, hrc]
      | none =>
        simp only [Option.map_none, sampleOrPure]
        refine runWith_sample_uniformBits_congr cap C _ sF _ _ fun v1 hv1 => ?_
        cases s.chal2Data.lookup (mId, j) with
        | some tr2 =>
          simp only [Option.map_some, pure_bind, ← deriveV_eq,
            toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 hv1 (hlenV tr2), hrc]
        | none =>
          simp only [Option.map_none]
          exact runWith_sample_uniformBits_congr cap C _ sF _ _ fun v2 hv2 => by
            simp only [toSimState_sub1_lazy (cap κ) κ ⟨sp, mId, j⟩ s v0 hv1 hv2, hrc]

private theorem runEq_sub1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sF : HComMulState)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simSub1Word (cap κ) κ C subQ s)
      (hComMulSimSub1 (cap κ) κ C subQ (s.toSimState (cap κ) κ)) := by
  rcases subQ with ⟨i, x⟩ | ⟨⟨sp, mId, j⟩, cmd⟩
  · refine RunEq.of_simEq ?_
    dsimp only [simSub1Word, hComMulSimSub1]
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    rw [ot_stepIn_fst κ i x s.ot]
    exact simEq_pure (by simp only [HComMulSimWordState.toSimState, ot_stepIn_snd])
  · cases cmd with
    | query | abort => exact runEq_sub1_back_default cap κ C sF _ s
    | deliver => exact runEq_sub1_deliver cap κ C sF sp mId j s

/-! ### Outer party-`0` equivalence -/

private theorem runWith_qIdealBack_queryMul (cap : ℕ → ℕ) (C : Finset (Fin 2))
    {sF : HComMulState} {mId : ℕ} (hm : mId < sF.cap) :
    ProbOracleComp.runWith (mulOracle cap C) (qIdealBack (.queryMul mId)) sF =
      PMF.pure (.mulStatus (sF.mulSlots mId).req (sF.mulSlots mId).shares.isSome
        (sF.mulSlots mId).delivered (sF.mulSlots mId).aborted, sF) := by
  dsimp only [mulOracle]
  simp only [qIdealBack, queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    idealNetOracle_inr, fHComMul, StateT.run, HComMulState.stepBackdoor, hm, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure]

private theorem runEq_initR (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {sF : HComMulState}
    (hWF : IdealWF (cap κ) sF) (mId : ℕ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simInitRWord (cap κ) κ C mId s)
      (hComMulSimNetP0 (cap κ) κ C (.initR mId) (s.toSimState (cap κ) κ)) := by
  dsimp only [simInitRWord, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact RunEq.of_simEq (simEq_pure rfl)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine runEq_ite Iff.rfl (fun hg => ?_) (fun _ => RunEq.of_simEq (simEq_pure rfl))
  have hm : mId < sF.cap := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hWF.1 ▸ hg.1.1
  dsimp only [RunEq]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    runWith_qIdealBack_queryMul cap C hm, PMF.pure_bind, PMF.pure_bind]
  cases hr : (sF.mulSlots mId).req 0 with
  | none =>
    simp only [extractMulReq, hr, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  | some sp =>
    have hsp := hWF.2 mId 0 sp hr
    simp only [extractMulReq, hr, hsp, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    dsimp only [Prod.map, id_eq, HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
    rw [reqGet_cons_of_inBounds mId s.p0.req hsp, lookup_cons_eq_functionUpdate, stepInput_snd]

private theorem simEq_startOT0 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (pure (.ack, simStartOT0Pure c κ C mId j s))
      (hComMulSimNetP0 c κ C (.startOT0 mId j) (s.toSimState c κ)) := by
  dsimp only [simStartOT0Pure, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  have hot : ((s.toSimState c κ).hyb.p0.otData mId j).isNone = !s.p0.otStarted.contains (mId, j) :=
    by dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
       cases s.p0.otStarted.contains (mId, j) <;> rfl
  rw [hot]
  cases hrb : s.p0.rBit.lookup mId <;> cases hr : reqGet c s.p0.req mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State, hrb, hr,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some r sp =>
    split_ifs
    · refine simEq_pure ?_
      dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
      rw [commitZerosRangeWord_eq 0 _ (slotMaskU c κ mId j) (fun t => by simp [slotMaskU]),
        commitZerosRangeWord_eq 0 _ (slotMaskR c κ mId j) (fun t => by simp [slotMaskR]),
        ot_stepIn_snd, otData_cons]
    · exact simEq_pure rfl

private theorem simEq_respondChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    SimEq c κ (simRespondChal1Word c κ C mId j es s)
      (hComMulSimNetP0 c κ C (.respondChal1 mId j es) (s.toSimState c κ)) := by
  dsimp only [simRespondChal1Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  have hot : ((s.toSimState c κ).hyb.p0.otData mId j).isSome = s.p0.otStarted.contains (mId, j) :=
    by dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
       cases s.p0.otStarted.contains (mId, j) <;> rfl
  rw [hot]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p0.req mId with
  | none => exact simEq_pure rfl
  | some sp =>
    refine simEq_bind _ fun ys => ?_
    rw [sampleOrPure_deriveA?_eq]
    refine simEq_bind _ fun as => simEq_pure ?_
    dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
    rw [setOpenedPairWord_eq, linYShift_zero, linAShift_zero, contains_cons_2d,
      lookup_cons_2d_map]

private theorem simEq_sendChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simSendChal2Word c κ C mId j s)
      (hComMulSimNetP0 c κ C (.sendChal2 mId j) (s.toSimState c κ)) := by
  dsimp only [simSendChal2Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  have hot : ((s.toSimState c κ).hyb.p0.otData mId j).isSome = s.p0.otStarted.contains (mId, j) :=
    by dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
       cases s.p0.otStarted.contains (mId, j) <;> rfl
  rw [hot]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p0.chal2.lookup (mId, j) with
  | some _ => exact simEq_pure rfl
  | none =>
    dsimp only
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    cases reqGet c s.p0.req mId with
    | none => exact simEq_pure rfl
    | some sp =>
      dsimp only
      refine simEq_ite ?_ (fun _ => ?_) (fun _ => simEq_pure rfl)
      · rw [stepInput_fst,
          pollRangeWord_eq 0 _ (slotRecvV c κ mId j) (fun t => by simp [slotRecvV])]
      · refine simEq_bind _ fun es => simEq_bind _ fun ys => ?_
        rw [sampleOrPure_deriveA?_eq]
        refine simEq_bind _ fun as => simEq_pure ?_
        dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
        rw [setOpenedPairWord_eq, linYShift_K, linAShift_K, lookup_cons_2d,
          lookup_cons_2d_map]

private theorem simEq_verifyChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simVerifyChal2Word c κ C mId j s)
      (hComMulSimNetP0 c κ C (.verifyChal2 mId j) (s.toSimState c κ)) := by
  dsimp only [simVerifyChal2Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.chal2Data.lookup (mId, j) with
  | none => exact simEq_pure rfl
  | some tr =>
    dsimp only [Option.map_some]
    rw [verifyB2SimWord_eq]
    cases verifyB2SimPure c κ mId j tr.es tr.ys tr.as (mulCheckReps κ) s.hcom.toHComAndState with
    | waiting => exact simEq_pure rfl
    | passed _ =>
      exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
        lookup_cons_2d])
    | failed =>
      exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State, lookup_cons_2d,
          contains_cons_eq_functionUpdate])

private theorem simEq_openD (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simOpenDWord c κ C mId s)
      (hComMulSimNetP0 c κ C (.openD mId) (s.toSimState c κ)) := by
  dsimp only [simOpenDWord, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, allLookupTrue_eq]
  cases hrb : s.p0.rBit.lookup mId <;> cases hr : reqGet c s.p0.req mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State, hrb, hr,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some r sp =>
    split_ifs
    · refine simEq_bind _ fun oc => ?_
      split_ifs
      · refine simEq_bind _ fun d => simEq_pure ?_
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          lookup_cons_eq_functionUpdate, toHComAndState_hcomSetOpened]
      · exact simEq_pure rfl
    · exact simEq_pure rfl

private theorem simEq_commitU (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simCommitUWord c κ C mId s)
      (hComMulSimNetP0 c κ C (.commitU mId) (s.toSimState c κ)) := by
  dsimp only [simCommitUWord, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  cases hrb : s.p0.rBit.lookup mId <;> cases hr : reqGet c s.p0.req mId <;>
    cases hd : s.p0.beaverD.lookup mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State, hrb, hr, hd,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some.some r sp d =>
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    refine simEq_bind _ fun ocu => ?_
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    rw [stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 0 (.queryOpen (linE c κ mId sp.idB))).1 with
      _ | (_ | ⟨_, e⟩ | _ | _)
    · exact simEq_pure rfl
    · exact simEq_pure rfl
    · dsimp only [classifyOpen]
      have hst : ({ s with
          p0 := { s.p0 with beaverU := (mId, false) :: s.p0.beaverU }
          hcom := hcomSetOpened s.hcom 0 (linCheckU c κ mId sp.idU e) (d && e) } :
          HComMulSimWordState).toSimState c κ =
          { s.toSimState c κ with
            hyb := { (s.toSimState c κ).hyb with
              p0 := { (s.toSimState c κ).hyb.p0 with
                beaverU := Function.update (s.toSimState c κ).hyb.p0.beaverU mId
                  (some false) } }
            hcom := s.hcom.toHComAndState.setOpened 0
              (linCheckU c κ mId sp.idU e) (d && e) } := by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          lookup_cons_eq_functionUpdate, toHComAndState_hcomSetOpened]
      refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
      · rw [extractShare1_eq]
        exact simEq_bind _ fun _ => simEq_bind _ fun _ =>
          simEq_bind _ fun _ => simEq_pure hst
      · exact simEq_bind _ fun _ => simEq_bind _ fun _ => simEq_pure hst
    · exact simEq_pure rfl
    · exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          contains_cons_eq_functionUpdate])

private theorem simEq_finish0 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simFinish0Word c κ C mId s)
      (hComMulSimNetP0 c κ C (.finish0 mId) (s.toSimState c κ)) := by
  dsimp only [simFinish0Word, hComMulSimNetP0]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p0.req mId <;> cases s.p0.beaverD.lookup mId <;>
    cases s.p0.beaverU.lookup mId <;> dsimp only
  case some.some.some sp d uSim =>
    rw [stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
      _ | (_ | ⟨_, b⟩ | _ | _)
    · exact simEq_pure rfl
    · exact simEq_pure rfl
    · cases b
      · exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
            lookup_cons_eq_functionUpdate])
      · exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
            contains_cons_eq_functionUpdate])
    · exact simEq_pure rfl
    · exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
          contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

/-! ### Outer party-`1` equivalence -/

private theorem runEq_startOT1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) {sF : HComMulState}
    (hWF : IdealWF (cap κ) sF) (mId j : ℕ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simStartOT1Word (cap κ) κ C mId j s)
      (hComMulSimNetP1 (cap κ) κ C (.startOT1 mId j) (s.toSimState (cap κ) κ)) := by
  dsimp only [simStartOT1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact RunEq.of_simEq (simEq_pure rfl)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine runEq_ite Iff.rfl (fun hg => ?_) (fun _ => RunEq.of_simEq (simEq_pure rfl))
  have hm : mId < sF.cap := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    exact hWF.1 ▸ hg.1.1.1
  dsimp only [RunEq]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    runWith_qIdealBack_queryMul cap C hm, PMF.pure_bind, PMF.pure_bind]
  cases hr : (sF.mulSlots mId).req 1 with
  | none =>
    simp only [extractMulReq, hr, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  | some sp =>
    have hsp := hWF.2 mId 1 sp hr
    simp only [extractMulReq, hr, hsp, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    dsimp only [Prod.map, id_eq, HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
    rw [reqGet_cons_of_inBounds mId s.p1.req hsp, lookup_cons_2d, ot_stepIn_snd]

private theorem simEq_commitOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simCommitOT1Word c κ C mId j s)
      (hComMulSimNetP1 c κ C (.commitOT1 mId j) (s.toSimState c κ)) := by
  dsimp only [simCommitOT1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  cases hch : s.p1.choice.lookup (mId, j) <;> cases hr : reqGet c s.p1.req mId
  all_goals
    simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, hch, hr,
      Option.isSome_none, Option.isSome_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte]
    try (split_ifs <;> exact simEq_pure rfl)
  case some.some ch sp =>
    split_ifs
    · have hq : (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩ (s.ot.get κ)).1 =
          s.ot.recvOut κ ⟨sp, mId, j⟩ := by
        rw [ot_recvOut_eq]
        rfl
      rw [hq]
      rcases s.ot.recvOut κ ⟨sp, mId, j⟩ with _ | (vs | _)
      · exact simEq_pure rfl
      · dsimp only [classifyOT]
        by_cases hlen : vs.length = mulOTLen κ
        · simp only [hlen, decide_true, ↓reduceIte]
          refine simEq_pure ?_
          dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
          rw [commitZerosRangeWord_eq 1 _ (slotRecvV c κ mId j) (fun t => by simp [slotRecvV]),
            stepInput_snd, lookup_cons_2d]
        · simp only [hlen, decide_false, ↓reduceIte]
          exact simEq_pure rfl
      · exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
            contains_cons_eq_functionUpdate])
    · exact simEq_pure rfl

private theorem simEq_check0Com (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simCheck0ComWord c κ C mId j s)
      (hComMulSimNetP1 c κ C (.check0Com mId j) (s.toSimState c κ)) := by
  dsimp only [simCheck0ComWord, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  refine simEq_ite ?_ (fun _ => ?_) (fun _ => simEq_pure rfl)
  · rw [stepInput_fst,
      pollRangeWord_eq 1 _ (slotMaskR c κ mId j) (fun t => by simp [slotMaskR]),
      pollRangeWord_eq 1 _ (slotMaskU c κ mId j) (fun t => by simp [slotMaskU])]
  · have hp1a : ({ s.p1 with ready0 := (mId, j) :: s.p1.ready0 } : MulP1SimWord).toP1State c =
        { s.p1.toP1State c with
          ready0 := Function.update (s.p1.toP1State c).ready0 mId
            (Function.update ((s.p1.toP1State c).ready0 mId) j true) } := by
      simp only [MulP1SimWord.toP1State, contains_cons_2d]
    refine simEq_ite ?_ (fun _ => ?_)
      (fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, contains_cons_2d]))
    · rw [allContainsPair_eq, ← contains_cons_2d]
    · cases reqGet c s.p1.req mId with
      | none =>
        exact simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, contains_cons_2d])
      | some sp =>
        refine simEq_bind _ fun cs => simEq_pure ?_
        have hpop := populateP1ChoicesWord_eq c κ mId sp cs s.ot (mulCheckReps κ)
          ({ s.p1 with ready0 := (mId, j) :: s.p1.ready0 }, s.hcom)
        dsimp only at hpop
        rw [hp1a] at hpop
        rcases Prod.ext_iff.mp hpop with ⟨hp, hh⟩
        dsimp only at hp hh
        simp only [HComMulSimWordState.toSimState, hp, hh]
        rfl

private theorem simEq_sendChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simSendChal1Word c κ C mId j s)
      (hComMulSimNetP1 c κ C (.sendChal1 mId j) (s.toSimState c κ)) := by
  dsimp only [simSendChal1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, allContainsPair_eq]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p1.chal1.lookup (mId, j) with
  | some _ => exact simEq_pure rfl
  | none =>
    dsimp only
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    exact simEq_bind _ fun _ => simEq_pure (by
      simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, lookup_cons_2d])

private theorem simEq_verifyChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simVerifyChal1Word c κ C mId j s)
      (hComMulSimNetP1 c κ C (.verifyChal1 mId j) (s.toSimState c κ)) := by
  dsimp only [simVerifyChal1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
    cases s.p1.chal1.lookup (mId, j) <;> dsimp only
  case some.some.some ch vs es =>
    dsimp only [check1Outcome]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      rw [checkRecvWord_eq, linYShift_zero, linAShift_zero]
      cases checkRecvPure (linY1 c κ mId j) (linA1 c κ mId j) 0 es vs ch (mulCheckReps κ)
          s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed _ =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_cons_2d])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, lookup_cons_2d,
            contains_cons_eq_functionUpdate])
    · simp only [h0, ↓reduceIte]
      rw [checkRecvHonestWord_eq, linYShift_zero, linAShift_zero]
      cases checkRecvHonestPure (linY1 c κ mId j) (linA1 c κ mId j) es (mulCheckReps κ)
          s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed _ _ =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_cons_2d])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, lookup_cons_2d,
            contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

private theorem simEq_respondChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) :
    SimEq c κ (simRespondChal2Word c κ C mId j es s)
      (hComMulSimNetP1 c κ C (.respondChal2 mId j es) (s.toSimState c κ)) := by
  dsimp only [simRespondChal2Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;> dsimp only
  case some.some ch vs =>
    dsimp only [check2Outcome]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      rw [checkRecvWord_eq, linYShift_K, linAShift_K]
      cases checkRecvPure (linY2 c κ mId j) (linA2 c κ mId j) (mulCheckReps κ) es vs ch
          (mulCheckReps κ) s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed ys =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_cons_2d, openB2Word_eq])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, lookup_cons_2d,
            contains_cons_eq_functionUpdate])
    · simp only [h0, ↓reduceIte]
      rw [checkRecvHonestWord_eq, linYShift_K, linAShift_K]
      cases checkRecvHonestPure (linY2 c κ mId j) (linA2 c κ mId j) es (mulCheckReps κ)
          s.hcom.toHComAndState with
      | waiting => exact simEq_pure rfl
      | passed ys as =>
        exact simEq_pure (by simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_cons_2d, setOpenedB2Word_eq])
      | failed =>
        exact simEq_bind _ fun _ => simEq_pure (by
          simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State, lookup_cons_2d,
            contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

private theorem simEq_openE (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simOpenEWord c κ C mId s)
      (hComMulSimNetP1 c κ C (.openE mId) (s.toSimState c κ)) := by
  dsimp only [simOpenEWord, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte, allLookupTrue_eq]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p1.req mId with
  | none => exact simEq_pure rfl
  | some sp =>
    refine simEq_bind _ fun oc => ?_
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    exact simEq_bind _ fun e => simEq_pure (by
      simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
        lookup_cons_eq_functionUpdate, toHComAndState_hcomSetOpened])

private theorem simEq_commitV (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simCommitVWord c κ C mId s)
      (hComMulSimNetP1 c κ C (.commitV mId) (s.toSimState c κ)) := by
  dsimp only [simCommitVWord, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;> dsimp only
  case some.some sp e =>
    refine simEq_bind _ fun ocv => ?_
    refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
    rw [stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
      _ | (_ | ⟨_, d⟩ | _ | _)
    · exact simEq_pure rfl
    · exact simEq_pure rfl
    · dsimp only [classifyOpen]
      have hst : ({ s with
          p1 := { s.p1 with beaverV := (mId, false) :: s.p1.beaverV }
          hcom := hcomSetOpened s.hcom 1 (linCheckV c κ mId sp.idV d) false } :
          HComMulSimWordState).toSimState c κ =
          { s.toSimState c κ with
            hyb := { (s.toSimState c κ).hyb with
              p1 := { (s.toSimState c κ).hyb.p1 with
                beaverV := Function.update (s.toSimState c κ).hyb.p1.beaverV mId
                  (some false) } }
            hcom := s.hcom.toHComAndState.setOpened 1
              (linCheckV c κ mId sp.idV d) false } := by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          lookup_cons_eq_functionUpdate, toHComAndState_hcomSetOpened]
      refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
      · rw [extractShare0_eq]
        exact simEq_bind _ fun _ => simEq_bind _ fun _ =>
          simEq_bind _ fun _ => simEq_pure hst
      · exact simEq_bind _ fun _ => simEq_bind _ fun _ => simEq_pure hst
    · exact simEq_pure rfl
    · exact simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          contains_cons_eq_functionUpdate])
  all_goals exact simEq_pure rfl

private theorem simEq_finish1 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    SimEq c κ (simFinish1Word c κ C mId s)
      (hComMulSimNetP1 c κ C (.finish1 mId) (s.toSimState c κ)) := by
  dsimp only [simFinish1Word, hComMulSimNetP1]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  cases reqGet c s.p1.req mId <;> cases s.p1.beaverE.lookup mId <;>
    cases s.p1.beaverV.lookup mId <;> dsimp only
  case some.some.some sp e vSim =>
    have hab : SimEq c κ
        (do let _ ← qIdealBack (.abortMul mId 1)
            return (MulNetR.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } }))
        (do let _ ← qIdealBack (.abortMul mId 1)
            return (.ack, { s.toSimState c κ with hyb := { (s.toSimState c κ).hyb with
              p1 := { (s.toSimState c κ).hyb.p1 with
                aborted := Function.update (s.toSimState c κ).hyb.p1.aborted mId true } } })) :=
      simEq_bind _ fun _ => simEq_pure (by
        simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
          contains_cons_eq_functionUpdate])
    rw [stepInput_fst, stepInput_fst]
    rcases (s.hcom.toHComAndState.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
      _ | (_ | ⟨_, d⟩ | _ | _) <;>
    rcases (s.hcom.toHComAndState.stepInput 1 (.queryOpen (linCheckU c κ mId sp.idU e))).1 with
      _ | (_ | ⟨_, w⟩ | _ | _) <;>
    dsimp only [classifyOpen, finish1Poll]
    all_goals first
      | exact simEq_pure rfl
      | exact hab
      | (by_cases hw : (w == (d && e)) = true
         · simp only [hw, ↓reduceIte]
           exact simEq_bind _ fun _ => simEq_pure (by
             simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
               lookup_cons_eq_functionUpdate])
         · simp only [hw]
           exact hab)
  all_goals exact simEq_pure rfl

private theorem simEq_abortParty0 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simAbortPartyWord c C mId 0 s)
      (hComMulSimNetP0 c κ C (.abortParty mId 0) (s.toSimState c κ)) := by
  dsimp only [simAbortPartyWord, hComMulSimNetP0]
  simp only [↓reduceIte]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  exact simEq_bind _ fun _ => simEq_pure (by
    simp only [HComMulSimWordState.toSimState, MulP0SimWord.toP0State,
      contains_cons_eq_functionUpdate])

private theorem simEq_abortParty1 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) :
    SimEq c κ (simAbortPartyWord c C mId 1 s)
      (hComMulSimNetP1 c κ C (.abortParty mId 1) (s.toSimState c κ)) := by
  dsimp only [simAbortPartyWord, hComMulSimNetP1]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact simEq_pure rfl
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
  dsimp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State]
  refine simEq_ite Iff.rfl (fun _ => ?_) (fun _ => simEq_pure rfl)
  exact simEq_bind _ fun _ => simEq_pure (by
    simp only [HComMulSimWordState.toSimState, MulP1SimWord.toP1State,
      contains_cons_eq_functionUpdate])

/-! ### Top-level single-step simulation theorem -/

private theorem runEq_simHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {sF : HComMulState} (hWF : IdealWF (cap κ) sF)
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState) :
    RunEq cap κ C sF (simHandleWord cap κ C q s)
      (((hComMulSim cap κ C).handle q).run (s.toSimState (cap κ) κ)) := by
  let fO : MulNetR → RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inl r)
  have hO {pW pA} (h : SimEq (cap κ) κ pW pA) :
      RunEq cap κ C sF ((fun p => (fO p.1, p.2)) <$> pW) ((fun p => (fO p.1, p.2)) <$> pA) :=
    (RunEq.of_simEq h).map_fst fO
  match q with
  | .inl _ => exact RunEq.of_simEq (simEq_pure rfl)
  | .inr (.outer nq) =>
    match nq with
    | .initR m => exact (runEq_initR cap κ C hWF m s).map_fst fO
    | .startOT0 m j => exact hO (simEq_startOT0 (cap κ) κ C m j s)
    | .startOT1 m j => exact (runEq_startOT1 cap κ C hWF m j s).map_fst fO
    | .commitOT1 m j => exact hO (simEq_commitOT1 (cap κ) κ C m j s)
    | .check0Com m j => exact hO (simEq_check0Com (cap κ) κ C m j s)
    | .sendChal1 m j => exact hO (simEq_sendChal1 (cap κ) κ C m j s)
    | .respondChal1 m j es => exact hO (simEq_respondChal1 (cap κ) κ C m j es s)
    | .verifyChal1 m j => exact hO (simEq_verifyChal1 (cap κ) κ C m j s)
    | .sendChal2 m j => exact hO (simEq_sendChal2 (cap κ) κ C m j s)
    | .respondChal2 m j es => exact hO (simEq_respondChal2 (cap κ) κ C m j es s)
    | .verifyChal2 m j => exact hO (simEq_verifyChal2 (cap κ) κ C m j s)
    | .openD m => exact hO (simEq_openD (cap κ) κ C m s)
    | .openE m => exact hO (simEq_openE (cap κ) κ C m s)
    | .commitU m => exact hO (simEq_commitU (cap κ) κ C m s)
    | .commitV m => exact hO (simEq_commitV (cap κ) κ C m s)
    | .finish0 m => exact hO (simEq_finish0 (cap κ) κ C m s)
    | .finish1 m => exact hO (simEq_finish1 (cap κ) κ C m s)
    | .abortParty m 0 => exact hO (simEq_abortParty0 (cap κ) κ C m s)
    | .abortParty m 1 => exact hO (simEq_abortParty1 (cap κ) κ C m s)
  | .inr (.sub 0 (.inl (i, x))) =>
    let fS0 : RoutedNetR HComAndOutput (Option HComAndOutput) →
        RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inr ⟨0, r⟩)
    exact (RunEq.of_simEq (simEq_sub0Party (cap κ) κ C i x s)).map_fst fS0
  | .inr (.sub 0 (.inr bq)) =>
    let fS0 : RoutedNetR HComAndOutput (Option HComAndOutput) →
        RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inr ⟨0, r⟩)
    exact (RunEq.of_simEq (simEq_sub0Back (cap κ) κ C bq s)).map_fst fS0
  | .inr (.sub 1 subQ) =>
    let fS1 : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply →
        RoutedNetR HComMulOutput HComMulCompNetR := fun r => .inr (.inr ⟨1, r⟩)
    exact (runEq_sub1 cap κ C sF subQ s).map_fst fS1

/-- Single-step invariant preservation and distributional simulation of
`execMachine (fHComMul cap).toProtocol (hComMulSimWord cap)` against `hComMulSim cap`. -/
theorem execMachine_hComMulSimWord_step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : HComMulExecQ)
    (st : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State)
    (hst : IdealWF (cap κ) st.2) :
    let repM : (execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).State →
        (execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).State :=
      Prod.map (HComMulSimWordState.toSimState (cap κ) κ) id
    (∀ a st', (a, st') ∈ (Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).handle q).run
        st)).support → IdealWF (cap κ) st'.2) ∧
    (Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) κ C).handle q).run
        st)).map (fun (a, st') => (a, repM st')) =
      Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run
          (repM st)) := by
  intro repM
  have hmem {α : Type} {p₁ p₂ : PMF α} (hp : p₁ = p₂) {z : α} (hz : z ∈ p₁.support) :
      z ∈ p₂.support := hp ▸ hz
  rcases st with ⟨sW, sF⟩
  let sA : (hComMulSim cap κ C).State := HComMulSimWordState.toSimState (cap κ) κ sW
  rcases q with ⟨i, x⟩ | q'
  · by_cases hi : i ∈ C
    · have hL := closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSimWord cap)
        κ hi x (sW, sF)
      have hR := closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSim cap)
        κ hi x (sA, sF)
      refine ⟨fun a st' h => ?_, ?_⟩
      · have h' := hmem hL h
        exact (congrArg Prod.snd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h')).2) ▸ hst
      · exact (congrArg (PMF.map fun (a, st') => (a, repM st')) hL).trans
          ((PMF.pure_map _ _).trans hR.symm)
    · have hL := closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
        κ hi x (sW, sF)
      have hR := closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSim cap)
        κ hi x (sA, sF)
      refine ⟨fun a st' h => ?_, ?_⟩
      · have h' := hmem hL h
        simp only [fHComMul, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h'
        exact (congrArg Prod.snd (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h')).2) ▸
          idealWF_stepInput hst i x
      · exact (congrArg (PMF.map fun (a, st') => (a, repM st')) hL).trans
          ((PMF.map_comp _ _ _).trans hR.symm)
  · have hL := closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) κ C q' sW sF
    have hR := closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSim cap) κ C q' sA sF
    refine ⟨fun a st' h => ?_, ?_⟩
    · rcases (PMF.mem_support_map_iff _ _ _).mp (hmem hL h) with ⟨⟨⟨r, sW'⟩, sF'⟩, hr, heq⟩
      have hsF' : sF' = st'.2 := congrArg Prod.snd (Prod.mk.inj heq).2
      exact hsF' ▸ idealWF_runWith cap C _ hst hr
    · let fM : RoutedNetR HComMulOutput HComMulCompNetR ×
          ((hComMulSimWord cap κ C).State × (fHComMul cap).State) →
          RoutedNetR HComMulOutput HComMulCompNetR ×
          ((hComMulSim cap κ C).State × (fHComMul cap).State) :=
        fun x => (x.1, repM x.2)
      have hL' := congrArg (PMF.map fM) hL
      rw [PMF.map_comp] at hL'
      have hrun := runEq_simHandleWord cap κ C hst q' sW
      dsimp only [RunEq] at hrun
      have hmap := congrArg (PMF.map fun x :
          (RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimState) × HComMulState =>
          (x.1.1, (x.1.2, x.2))) hrun
      rw [PMF.map_comp] at hmap
      exact hL'.trans (hmap.trans hR.symm)

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
