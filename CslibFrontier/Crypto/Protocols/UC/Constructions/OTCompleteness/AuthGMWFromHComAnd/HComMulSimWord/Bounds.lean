/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen

/-!
# Encoded-Length Growth Bounds for `hComMulSimWord`

Proves the internal encoding-length, fold-step growth, and single-activation reply/state growth
bounds for `hComMulSimWord` (`HComMulSimWord.Core`, #1212). Because `reqGet` filters `MulSpec`
entries by `MulSpec.inBounds c` and `MulOTWordState` stores four separate prepend-only tables
normalized to `mulOTLen κ`, the additive state-growth bound is completely independent of both the
starting state and `PPTParam.replyBound` (making `hComMulSimWord` steady for
`PPTCertificate.isPPT_comp_of_steady`). Outgoing request-cost bounds live in
`HComMulSimWord.Cost`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.slotBits`, `netGrowth`, `slen`: binary length
  of the extended slot capacity `c + c * mulSlotStride κ`, per-activation polynomial growth budget,
  and encoded simulator-state length.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.growth_simHandleWord`: single-activation reply
  and steady (reply-bound-independent) state-growth bounds for `simHandleWord`.
* Step-level length bounds (`length_hcomSetBit_le`, `length_hcomSetOpened_le`,
  `length_stepInput_commit_le`, `length_stepInput_openLin_le`, `length_checkRecvStep_le`,
  `length_checkRecvHonestStep_le`, `length_verifyB2Step_le`, `length_populateP1Step_prod_le`)
  shared with the pure polynomial-time helper module.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString

/-! ### Core size metrics and binary-natural length helpers -/

/-- Encoded bit length of an `HComMulSimWordState`. -/
abbrev slen (s : HComMulSimWordState) : ℕ := (encHComMulSimWordState s).length

/-- Binary bit length of the extended `fHComAnd` slot bound `c + c * mulSlotStride κ`. -/
@[expose] def slotBits (c κ : ℕ) : ℕ := (encNat (c + c * mulSlotStride κ)).length

/-- Per-activation additive state-growth budget (independent of `PPTParam.replyBound`). -/
@[expose] def netGrowth (c κ : ℕ) : ℕ :=
  8192 * mulCheckReps κ * mulCheckReps κ * (slotBits c κ + 1)

theorem length_fin2_le (i : Fin 2) : (encFinEnum (Fin 2) i).length ≤ 1 := by
  have h : (encFinEnum (Fin 2) i).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt i
  omega

private theorem length_encFinite_fin2_le (j : Fin 2) : (encFinite (Fin 2) j).length ≤ 1 := by
  have h : (encFinite (Fin 2) j).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinite_lt j
  omega

theorem length_bool (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl

private theorem length_encNat_le_slotBits {c κ x : ℕ} (h : x ≤ c + c * mulSlotStride κ) :
    (encNat x).length ≤ slotBits c κ :=
  length_encNat_mono h

theorem length_lt_c_le_slotBits {c κ x : ℕ} (h : x < c) :
    (encNat x).length ≤ slotBits c κ :=
  length_encNat_le_slotBits (by omega)

private theorem length_rep_le_slotBits {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ) :
    (encNat j).length ≤ slotBits c κ := by
  refine length_encNat_le_slotBits ?_
  have hL : 1 ≤ 2 * mulOTLen κ := by
    unfold mulOTLen
    omega
  have hK : mulCheckReps κ ≤ mulSlotStride κ := by
    unfold mulSlotStride
    have := Nat.le_mul_of_pos_right (mulCheckReps κ) hL
    omega
  have hc : mulSlotStride κ ≤ c * mulSlotStride κ :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem reqGet_inBounds {c : ℕ} {l : List (ℕ × MulSpec)} {mId : ℕ} {sp : MulSpec}
    (h : reqGet c l mId = some sp) : sp.inBounds c = true := by
  dsimp only [reqGet] at h
  cases hl : l.lookup mId with
  | none => simp [hl] at h
  | some sp' =>
    simp only [hl] at h
    split_ifs at h with hb
    exact (Option.some.inj h) ▸ hb

private theorem length_deriveV (K : ℕ) (v0 c' : Bool) (tr : ChalTriple) :
    (deriveV K v0 c' tr).length = K := by
  simp [deriveV]

private theorem length_deriveA (K vShift : ℕ) (c' : Bool) (vs es ys : List Bool) :
    (deriveA K vShift c' vs es ys).length = K := by
  simp [deriveA]

private theorem length_deriveA? {κ vShift : ℕ} {C : Finset (Fin 2)} {ot : MulOTWordState}
    {sid : MulOTSID} {es ys as : List Bool}
    (h : deriveA? κ vShift C ot sid es ys = some as) : as.length = mulCheckReps κ := by
  dsimp only [deriveA?] at h
  split_ifs at h
  cases hc : ot.choice.lookup sid <;> cases hm : ot.msgs.lookup sid <;>
    simp only [hc, hm, reduceCtorEq, Option.some.injEq] at h
  rw [← h, length_deriveA]

/-! ### Exact encoding lengths for state and wire records -/

private theorem length_encMulSpec (sp : MulSpec) :
    (encMulSpec sp).length =
      2 * (encNat sp.idA).length + 2 * (encNat sp.idB).length +
      2 * (encNat sp.idU).length + (encNat sp.idV).length + 3 := by
  enc_len [encMulSpec_apply, encMulSpecFields]

theorem length_encMulSpec_of_inBounds {c κ : ℕ} {sp : MulSpec}
    (h : sp.inBounds c = true) : (encMulSpec sp).length ≤ 7 * slotBits c κ + 3 := by
  obtain ⟨ha, hb, hu, hv⟩ := mulSpec_bounds h
  have := length_lt_c_le_slotBits (κ := κ) ha
  have := length_lt_c_le_slotBits (κ := κ) hb
  have := length_lt_c_le_slotBits (κ := κ) hu
  have := length_lt_c_le_slotBits (κ := κ) hv
  rw [length_encMulSpec]
  omega

private theorem length_encMulOTSID (sid : MulOTSID) :
    (encMulOTSID sid).length =
      2 * (encMulSpec sid.spec).length + 2 * (encNat sid.mId).length +
      (encNat sid.rep).length + 2 := by
  enc_len [encMulOTSID_apply, encMulOTSIDFields]

private theorem length_encMulOTSID_of_bounds {c κ mId j : ℕ} {sp : MulSpec}
    (hsp : sp.inBounds c = true) (hm : mId < c) (hj : j < mulCheckReps κ) :
    (encMulOTSID ⟨sp, mId, j⟩).length ≤ 17 * slotBits c κ + 8 := by
  have h1 := length_encMulSpec_of_inBounds (κ := κ) hsp
  have h2 := length_lt_c_le_slotBits (κ := κ) hm
  have h3 := length_rep_le_slotBits hm hj
  rw [length_encMulOTSID]
  dsimp only
  omega

private theorem length_encOTBitsMsgs (m : OTMessages (List Bool)) :
    (encOTBitsMsgs m).length = 2 * m.m₀.length + m.m₁.length + 1 := by
  enc_len [encOTBitsMsgs_apply, encOTBitsMsgsFields]

private theorem length_encChalTriple (tr : ChalTriple) :
    (encChalTriple tr).length = 2 * tr.es.length + 2 * tr.ys.length + tr.as.length + 2 := by
  enc_len [encChalTriple_apply, encChalTripleFields]

private theorem length_encMulP0SimWord (p : MulP0SimWord) :
    (encMulP0SimWord p).length =
      2 * (encList (encProd encNat encMulSpec) p.req).length +
      2 * (encList (encProd encNat encBool) p.rBit).length +
      2 * (encList (encProd encNat encNat) p.otStarted).length +
      2 * (encList (encProd encNat encNat) p.chal1Done).length +
      2 * (encList (encProd (encProd encNat encNat) encBits) p.chal2).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) p.sessOk).length +
      2 * (encList (encProd encNat encBool) p.beaverD).length +
      2 * (encList (encProd encNat encBool) p.beaverU).length +
      2 * (encList (encProd encNat encBool) p.outShare).length +
      (encList encNat p.aborted).length + 9 := by
  enc_len [encMulP0SimWord_apply, encMulP0SimWordFields]

private theorem length_encMulP1SimWord (p : MulP1SimWord) :
    (encMulP1SimWord p).length =
      2 * (encList (encProd encNat encMulSpec) p.req).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) p.choice).length +
      2 * (encList (encProd (encProd encNat encNat) encBits) p.recvV).length +
      2 * (encList (encProd encNat encNat) p.ready0).length +
      2 * (encList (encProd (encProd encNat encNat) encBits) p.chal1).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) p.check1Ok).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) p.check2Ok).length +
      2 * (encList (encProd encNat encBool) p.beaverE).length +
      2 * (encList (encProd encNat encBool) p.beaverV).length +
      2 * (encList (encProd encNat encBool) p.outShare).length +
      (encList encNat p.aborted).length + 10 := by
  enc_len [encMulP1SimWord_apply, encMulP1SimWordFields]

private theorem length_encMulOTWordState (ot : MulOTWordState) :
    (encMulOTWordState ot).length =
      2 * (encList (encProd encMulOTSID encOTBitsMsgs) ot.msgs).length +
      2 * (encList (encProd encMulOTSID encBool) ot.choice).length +
      2 * (encList encMulOTSID ot.deliv).length +
      (encList encMulOTSID ot.abort).length + 3 := by
  enc_len [encMulOTWordState_apply, encMulOTWordStateFields]

private theorem length_encHComMulSimWordState (s : HComMulSimWordState) :
    slen s =
      2 * (encMulP0SimWord s.p0).length +
      2 * (encMulP1SimWord s.p1).length +
      2 * (encMulOTWordState s.ot).length +
      2 * (encList (encProd (encProd encNat encNat) encChalTriple) s.chal1Data).length +
      2 * (encList (encProd (encProd encNat encNat) encChalTriple) s.chal2Data).length +
      (encHComAndWordState s.hcom).length + 5 := by
  enc_len [slen, encHComMulSimWordState_apply, encHComMulSimWordStateFields]

private theorem length_encCheckLoopRes (r : CheckLoopRes) :
    (encCheckLoopRes r).length = match r with
      | .waiting => 1
      | .passed ys => ys.length + 2
      | .failed => 2 := by
  cases r <;> rw [encCheckLoopRes_apply] <;> enc_len [encCheckLoopRes_toSum, encUnit_apply]

private theorem length_encHonestCheckRes (r : HonestCheckRes) :
    (encHonestCheckRes r).length = match r with
      | .waiting => 1
      | .passed ys as => 2 * ys.length + as.length + 3
      | .failed => 2 := by
  cases r <;> rw [encHonestCheckRes_apply] <;> enc_len [encHonestCheckRes_toSum, encUnit_apply]

private theorem length_lookup_bits_le (l : List ((ℕ × ℕ) × List Bool)) {k : ℕ × ℕ} {es : List Bool}
    (h : l.lookup k = some es) :
    es.length ≤ (encList (encProd (encProd encNat encNat) encBits) l).length := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  have h1 : (encProd (encProd encNat encNat) encBits (k, es)).length ≤
      ((l₁ ++ (k, es) :: l₂).map fun a =>
        (encProd (encProd encNat encNat) encBits a).length).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, by simp, rfl⟩)
  have h2 : es.length ≤ (encProd (encProd encNat encNat) encBits (k, es)).length := by enc_len
  exact h2.trans (h1.trans (sum_length_le_length_encList _ _))

/-! ### Step-level and fold-level growth bounds (shared with `PurePolyTime`) -/

private theorem length_hcomAnd_setBank_le (h : HComAndWordState) (sender : Fin 2)
    {b : HComWordState} {d : ℕ}
    (hb : (encHComWordState b).length ≤ (encHComWordState (h.hcom.bank sender)).length + d) :
    (encHComAndWordState { h with hcom := h.hcom.setBank sender b }).length ≤
      (encHComAndWordState h).length + 4 * d := by
  have h2 : ∀ x : HCom2WordState, (encHCom2WordState x).length =
      2 * (encHComWordState x.bank0).length + (encHComWordState x.bank1).length + 1 := fun x => by
    enc_len [encHCom2WordState_apply, encHCom2WordStateFields]
  have hset : (encHCom2WordState (h.hcom.setBank sender b)).length ≤
      (encHCom2WordState h.hcom).length + 2 * d := by
    by_cases hs : sender = 0 <;>
      simp only [HCom2WordState.setBank, HCom2WordState.bank, hs, ↓reduceIte] at hb ⊢ <;>
      rw [h2, h2] <;> dsimp only <;> omega
  exact (length_encHComAndWordState_setHCom_le h hset).trans (by omega)

/-- Encoded-length growth of `hcomSetBit`. -/
theorem length_hcomSetBit_le (h : HComAndWordState) (sender : Fin 2) (id : ℕ) (b : Bool) :
    (encHComAndWordState (hcomSetBit h sender id b)).length ≤
      (encHComAndWordState h).length + 32 * (encNat id).length + 40 :=
  (length_hcomAnd_setBank_le h sender (d := 8 * (encNat id).length + 10) (by
    have hb := length_bool b
    enc_len [encHComWordState_apply, encHComWordStateFields, encList_cons, hb])).trans (by omega)

/-- Encoded-length growth of `hcomSetOpened`. -/
theorem length_hcomSetOpened_le (h : HComAndWordState) (sender : Fin 2) (ids : List ℕ)
    (val : Bool) :
    (encHComAndWordState (hcomSetOpened h sender ids val)).length ≤
      (encHComAndWordState h).length + 32 * (encList encNat ids).length + 40 :=
  (length_hcomAnd_setBank_le h sender (d := 8 * (encList encNat ids).length + 10) (by
    have hv := length_bool val
    enc_len [encHComWordState_apply, encHComWordStateFields, encList_cons, hv])).trans (by omega)

/-- Encoded-length growth of a single `HComAndWordState.stepInput` `.commit`. -/
theorem length_stepInput_commit_le (h : HComAndWordState) (i : Fin 2) (id : ℕ) (b : Bool) :
    (encHComAndWordState (h.stepInput i (.commit id b)).2).length ≤
      (encHComAndWordState h).length + 64 * (encNat id).length + 384 := by
  have hi := length_fin2_le i
  have hb := length_bool b
  have hq : (hcomAndPartyPort.query (i, .commit id b)).length ≤ 2 * (encNat id).length + 6 := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (i, .commit id b)).length ≤ _
    rw [length_encProd, encHComAndInput_apply]
    enc_len [encHComAndInput_toSum, hi, hb]
  have hs := length_encHComAndWordState_stepInput_le (i, .commit id b) h
  dsimp only at hs
  omega

/-- Encoded-length growth of a single `HComAndWordState.stepInput` `.openLin`. -/
theorem length_stepInput_openLin_le (h : HComAndWordState) (i : Fin 2) (ids : List ℕ) :
    (encHComAndWordState (h.stepInput i (.openLin ids)).2).length ≤
      (encHComAndWordState h).length + 32 * (encList encNat ids).length + 352 := by
  have hi := length_fin2_le i
  have hq : (hcomAndPartyPort.query (i, .openLin ids)).length ≤
      (encList encNat ids).length + 5 := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (i, .openLin ids)).length ≤ _
    rw [length_encProd, encHComAndInput_apply]
    enc_len [encHComAndInput_toSum, hi]
  have hs := length_encHComAndWordState_stepInput_le (i, .openLin ids) h
  dsimp only at hs
  omega

/-- Encoded-length bound for `linYShift` from a uniform element bit-length bound `B`. -/
theorem length_linYShift_le {c κ mId j shift t B : ℕ} (e : Bool)
    (h1 : (encNat (slotMaskR c κ mId j (shift + t))).length ≤ B)
    (h2 : (encNat (slotR c κ mId)).length ≤ B) :
    (encList encNat (linYShift c κ mId j shift t e)).length ≤ 4 * B + 2 := by
  cases e <;> simp only [linYShift, ↓reduceIte, Bool.false_eq_true] <;>
    enc_len [encList_cons, encList_nil, h1, h2]

/-- Encoded-length bound for `linAShift` from a uniform element bit-length bound `B`. -/
theorem length_linAShift_le {c κ mId j shift t B : ℕ} (e : Bool)
    (h1 : (encNat (slotMaskU c κ mId j (shift + t + 1))).length ≤ B)
    (h2 : (encNat (slotMaskU c κ mId j 0)).length ≤ B) :
    (encList encNat (linAShift c κ mId j shift t e)).length ≤ 4 * B + 2 := by
  cases e <;> simp only [linAShift, ↓reduceIte, Bool.false_eq_true] <;>
    enc_len [encList_cons, encList_nil, h1, h2]

/-- Encoded-length bound for `linB2` from a uniform element bit-length bound `B`. -/
theorem length_linB2_le {c κ mId j t B : ℕ} (e y : Bool)
    (h1 : (encNat (slotRecvV c κ mId j (mulCheckReps κ + t + 1))).length ≤ B)
    (h2 : (encNat (slotRecvV c κ mId j 0)).length ≤ B)
    (h3 : (encNat (slotChoiceC c κ mId j)).length ≤ B) :
    (encList encNat (linB2 c κ mId j t e y)).length ≤ 6 * B + 3 := by
  cases e <;> cases y <;>
    simp only [linB2, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil,
      List.singleton_append] <;>
    enc_len [encList_cons, encList_nil, h1, h2, h3]

/-- One step of `checkRecvStep` adds at most `1` bit to `encCheckLoopRes`. -/
theorem length_checkRecvStep_le (acc : CheckLoopRes) (py pa : OpenPoll)
    (vNext v0 e ch : Bool) :
    (encCheckLoopRes (checkRecvStep acc py pa vNext v0 e ch)).length ≤
      (encCheckLoopRes acc).length + 1 := by
  rw [length_encCheckLoopRes, length_encCheckLoopRes]
  cases acc with
  | waiting | failed => simp [checkRecvStep]
  | passed ys =>
    cases py <;> cases pa <;> dsimp only [checkRecvStep] <;>
      try (split_ifs <;> simp)
    all_goals omega

/-- One step of `checkRecvHonestStep` adds at most `3` bits to `encHonestCheckRes`. -/
theorem length_checkRecvHonestStep_le (acc : HonestCheckRes) (py pa : OpenPoll) :
    (encHonestCheckRes (checkRecvHonestStep acc py pa)).length ≤
      (encHonestCheckRes acc).length + 3 := by
  rw [length_encHonestCheckRes, length_encHonestCheckRes]
  cases acc with
  | waiting | failed => simp [checkRecvHonestStep]
  | passed ys as =>
    cases py <;> cases pa <;> simp [checkRecvHonestStep]
    omega

/-- One step of `verifyB2Step` never grows `encCheckLoopRes` by more than `1` bit. -/
theorem length_verifyB2Step_le (acc : CheckLoopRes) (pb : OpenPoll) (a : Bool) :
    (encCheckLoopRes (verifyB2Step acc pb a)).length ≤ (encCheckLoopRes acc).length + 1 := by
  rw [length_encCheckLoopRes, length_encCheckLoopRes]
  cases acc with
  | waiting | failed => simp [verifyB2Step]
  | passed ys =>
    cases pb <;> dsimp only [verifyB2Step] <;> try (split_ifs <;> simp)
    all_goals omega

private theorem foldl_range_growth {α : Type} (sz : α → ℕ) (step : α → ℕ → α)
    {k d : ℕ} (hstep : ∀ acc t, t < k → sz (step acc t) ≤ sz acc + d) (init : α) :
    sz ((List.range k).foldl step init) ≤ sz init + k * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := ih fun acc t ht => hstep acc t (Nat.lt_succ_of_lt ht)
    have h2 := hstep ((List.range k).foldl step init) k (Nat.lt_succ_self k)
    rw [Nat.succ_mul]
    omega

private theorem length_setBitsRangeWord_le (sender : Fin 2) (base : ℕ) (bs : List Bool)
    (k : ℕ) {B : ℕ} (hB : ∀ t < k, (encNat (base + t)).length ≤ B) (h : HComAndWordState) :
    (encHComAndWordState (setBitsRangeWord sender base bs k h)).length ≤
      (encHComAndWordState h).length + k * (32 * B + 40) :=
  foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht =>
    (length_hcomSetBit_le acc sender (base + t) (bs.getD t false)).trans (by
      have h2 := hB t ht
      omega)) h

private theorem length_commitZerosRangeWord_le (party : Fin 2) (base k : ℕ) {B : ℕ}
    (hB : ∀ t < k, (encNat (base + t)).length ≤ B) (h : HComAndWordState) :
    (encHComAndWordState (commitZerosRangeWord party base k h)).length ≤
      (encHComAndWordState h).length + k * (64 * B + 384) :=
  foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht =>
    (length_stepInput_commit_le acc party (base + t) false).trans (by
      have h2 := hB t ht
      omega)) h

/-- Encoded-length growth of one `populateP1Step` on `(MulP1SimWord × HComAndWordState)`. -/
theorem length_populateP1Step_prod_le (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
    (ot : MulOTWordState) (acc : MulP1SimWord × HComAndWordState) (j : ℕ) {B : ℕ}
    (hC : (encNat (slotChoiceC c κ mId j)).length ≤ B)
    (hV : ∀ t < mulOTLen κ, (encNat (slotRecvV c κ mId j 0 + t)).length ≤ B) :
    (encProd encMulP1SimWord encHComAndWordState
      (populateP1Step c κ mId sp cs ot acc j)).length ≤
      (encProd encMulP1SimWord encHComAndWordState acc).length +
        (64 * (encNat mId).length + 32 * (encNat j).length + 8 * mulOTLen κ + 64 +
          (mulOTLen κ + 1) * (32 * B + 40)) := by
  have haux (vs : List Bool) (hvs : vs.length = mulOTLen κ) :
      (encProd encMulP1SimWord encHComAndWordState
        ({ acc.1 with
            choice := ((mId, j), cs.getD j false) :: acc.1.choice
            recvV := ((mId, j), vs) :: acc.1.recvV },
          setBitsRangeWord 1 (slotRecvV c κ mId j 0) vs (mulOTLen κ)
            (hcomSetBit acc.2 1 (slotChoiceC c κ mId j) (cs.getD j false)))).length ≤
        (encProd encMulP1SimWord encHComAndWordState acc).length +
          (64 * (encNat mId).length + 32 * (encNat j).length + 8 * mulOTLen κ + 64 +
            (mulOTLen κ + 1) * (32 * B + 40)) := by
    have hh1 := length_hcomSetBit_le acc.2 1 (slotChoiceC c κ mId j) (cs.getD j false)
    have hh2 := length_setBitsRangeWord_le 1 (slotRecvV c κ mId j 0) vs (mulOTLen κ) hV
      (hcomSetBit acc.2 1 (slotChoiceC c κ mId j) (cs.getD j false))
    have hp1 : (encMulP1SimWord { acc.1 with
        choice := ((mId, j), cs.getD j false) :: acc.1.choice
        recvV := ((mId, j), vs) :: acc.1.recvV }).length ≤
        (encMulP1SimWord acc.1).length + 32 * (encNat mId).length + 16 * (encNat j).length +
          4 * mulOTLen κ + 32 := by
      have hch := length_bool (cs.getD j false)
      rw [length_encMulP1SimWord, length_encMulP1SimWord]
      enc_len [encList_cons, hch, hvs]
    rw [length_encProd, length_encProd, Nat.succ_mul (mulOTLen κ)]
    dsimp only at hp1 ⊢
    omega
  dsimp only [populateP1Step]
  cases ot.msgs.lookup ⟨sp, mId, j⟩ with
  | some msgs => exact haux _ (by simp only [fitOTMessages_select, List.length_ofFn])
  | none => exact haux _ List.length_replicate

private theorem length_setOpenedPairWord_le {c κ mId j shift : ℕ} (es ys as : List Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ) (hsh : shift ≤ mulCheckReps κ)
    (h : HComAndWordState) :
    (encHComAndWordState (setOpenedPairWord c κ mId j shift es ys as (mulCheckReps κ) h)).length ≤
      (encHComAndWordState h).length + mulCheckReps κ * (256 * slotBits c κ + 208) := by
  refine foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht => ?_) h
  have hY := length_linYShift_le (shift := shift) (t := t) (es.getD t false)
    (length_encNat_le_slotBits (slotMaskR_lt hm hj (by omega)).le)
    (length_encNat_le_slotBits (slotR_lt hm).le)
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hA := length_linAShift_le (shift := shift) (t := t) (es.getD t false)
    (length_encNat_le_slotBits (slotMaskU_lt hm hj (by omega)).le)
    (length_encNat_le_slotBits (slotMaskU_lt hm hj (by omega)).le)
  have h1 := length_hcomSetOpened_le acc 0 (linYShift c κ mId j shift t (es.getD t false))
    (ys.getD t false)
  have h2 := length_hcomSetOpened_le
    (hcomSetOpened acc 0 (linYShift c κ mId j shift t (es.getD t false)) (ys.getD t false))
    0 (linAShift c κ mId j shift t (es.getD t false)) (as.getD t false)
  exact h2.trans (by omega)

private theorem length_linB2_slotBits {c κ mId j t : ℕ} (e y : Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ) (ht : t < mulCheckReps κ) :
    (encList encNat (linB2 c κ mId j t e y)).length ≤ 6 * slotBits c κ + 3 := by
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  exact length_linB2_le e y
    (length_encNat_le_slotBits (slotRecvV_lt hm hj (by omega)).le)
    (length_encNat_le_slotBits (slotRecvV_lt hm hj (by omega)).le)
    (length_encNat_le_slotBits (slotChoiceC_lt hm hj).le)

private theorem length_check2Outcome_le {c κ mId j : ℕ} (C : Finset (Fin 2)) (ch : Bool)
    (vs es : List Bool) (hm : mId < c) (hj : j < mulCheckReps κ) (h : HComAndWordState) :
    (encHComAndWordState (check2Outcome c κ C mId j ch vs es h).2).length ≤
      (encHComAndWordState h).length + mulCheckReps κ * (192 * slotBits c κ + 448) := by
  dsimp only [check2Outcome]
  split_ifs
  · cases checkRecvWord c κ mId j (mulCheckReps κ) es vs ch (mulCheckReps κ) h with
    | waiting | failed => exact Nat.le_add_right _ _
    | passed ys =>
      refine foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht =>
        (length_stepInput_openLin_le acc 1
          (linB2 c κ mId j t (es.getD t false) (ys.getD t false))).trans (by
            have hB := length_linB2_slotBits (es.getD t false) (ys.getD t false) hm hj ht
            omega)) h
  · cases checkRecvHonestWord c κ mId j (mulCheckReps κ) es (mulCheckReps κ) h with
    | waiting | failed => exact Nat.le_add_right _ _
    | passed ys as =>
      refine foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht => ?_) h
      have hB := length_linB2_slotBits (es.getD t false) (ys.getD t false) hm hj ht
      have hs := length_hcomSetOpened_le acc 1
        (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) (as.getD t false)
      omega

private theorem length_linBeaver_le {c κ mId id : ℕ} (hm : mId < c) (hid : id < c) (b : Bool) :
    (encList encNat (linD c κ mId id)).length ≤ 4 * slotBits c κ + 2 ∧
    (encList encNat (linE c κ mId id)).length ≤
      (mulCheckReps κ + 1) * (2 * slotBits c κ + 1) ∧
    (encList encNat (linCheckU c κ mId id b)).length ≤
      (mulCheckReps κ + 2) * (2 * slotBits c κ + 1) ∧
    (encList encNat (linCheckV c κ mId id b)).length ≤
      (2 * mulCheckReps κ + 1) * (2 * slotBits c κ + 1) := by
  have hR := length_encNat_le_slotBits (slotR_lt (κ := κ) hm).le
  have hI := length_lt_c_le_slotBits (κ := κ) hid
  have hC : ∀ x ∈ (List.range (mulCheckReps κ)).map (slotChoiceC c κ mId),
      (encNat x).length ≤ slotBits c κ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    exact length_encNat_le_slotBits (slotChoiceC_lt hm (List.mem_range.mp hj)).le
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hU : ∀ x ∈ (List.range (mulCheckReps κ)).map (fun j => slotMaskU c κ mId j 0),
      (encNat x).length ≤ slotBits c κ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    exact length_encNat_le_slotBits (slotMaskU_lt hm (List.mem_range.mp hj) (by omega)).le
  have hV : ∀ x ∈ (List.range (mulCheckReps κ)).map (fun j => slotRecvV c κ mId j 0),
      (encNat x).length ≤ slotBits c κ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    exact length_encNat_le_slotBits (slotRecvV_lt hm (List.mem_range.mp hj) (by omega)).le
  refine ⟨by enc_len [linD, encList_cons, encList_nil, hR, hI],
    length_encList_le_mul encNat (by simp [linE]) fun x hx => ?_,
    length_encList_le_mul encNat (by cases b <;> simp [linCheckU]) fun x hx => ?_,
    length_encList_le_mul encNat (by cases b <;> simp [linCheckV] <;> omega) fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact hC x h
    · exact (List.mem_singleton.mp h) ▸ hI
  · rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h1 | h2
      · exact hU x h1
      · cases b
        · simp at h2
        · exact (List.mem_singleton.mp h2) ▸ hR
    · exact (List.mem_singleton.mp h) ▸ hI
  · rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h1 | h2
      · exact hV x h1
      · cases b
        · simp at h2
        · exact hC x h2
    · exact (List.mem_singleton.mp h) ▸ hI

private theorem length_ot_stepIn_le (κ : ℕ) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    (encMulOTWordState (ot.stepIn κ i req).2).length ≤
      (encMulOTWordState ot).length + 8 * (encMulOTSID req.ssid).length + 12 * mulOTLen κ + 10 := by
  dsimp only [MulOTWordState.stepIn]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | send msgs =>
      dsimp only
      split_ifs
      · have hm : (encOTBitsMsgs (fitOTMessages (mulOTLen κ) msgs)).length =
            3 * mulOTLen κ + 1 := by
          rw [length_encOTBitsMsgs]
          simp only [length_fitOTMessages_m₀, length_fitOTMessages_m₁]
          omega
        rw [length_encMulOTWordState, length_encMulOTWordState]
        enc_len [encList_cons, hm]
      · dsimp only
        omega
    | choose _ | query =>
      dsimp only
      omega
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | choose b =>
      dsimp only
      split_ifs
      · have hb := length_bool b
        rw [length_encMulOTWordState, length_encMulOTWordState]
        enc_len [encList_cons, hb]
      · dsimp only
        omega
    | send _ | query =>
      dsimp only
      omega

private theorem length_ot_stepBack_le (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    (encMulOTWordState (ot.stepBack q).2).length ≤
      (encMulOTWordState ot).length + 4 * (encMulOTSID q.ssid).length + 2 := by
  dsimp only [MulOTWordState.stepBack]
  cases q.query with
  | query =>
    dsimp only
    omega
  | deliver =>
    dsimp only
    split_ifs
    · rw [length_encMulOTWordState, length_encMulOTWordState]
      enc_len [encList_cons]
    · dsimp only
      omega
  | abort =>
    dsimp only
    split_ifs
    · rw [length_encMulOTWordState, length_encMulOTWordState]
      enc_len [encList_cons]
    · dsimp only
      omega

/-! ### Wire-port length projections and `lowerWith` support helpers -/

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HComMulIdealNetSpec α) :
    FunctionOracleComp (WordInterface.net hcomMulIdealNetPort).Channel α :=
  ProbOracleComp.lowerWith (WordInterface.net hcomMulIdealNetPort) b p

private theorem mem_low_ite {α : Type} {lim : ℕ} {P : Prop} [Decidable P]
    {a b : ProbOracleComp HComMulIdealNetSpec α} {y : α}
    (h : y ∈ OracleComp.support (low lim (if P then a else b))) :
    (P ∧ y ∈ OracleComp.support (low lim a)) ∨ (¬ P ∧ y ∈ OracleComp.support (low lim b)) := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h
    exact .inl ⟨hp, h⟩
  · rw [ite_eq_right hp] at h
    exact .inr ⟨hp, h⟩

private theorem exists_of_mem_low_map {α β : Type} {lim : ℕ} {f : α → β}
    {p : ProbOracleComp HComMulIdealNetSpec α} {b : β}
    (h : b ∈ OracleComp.support (low lim (f <$> p))) :
    ∃ a ∈ OracleComp.support (low lim p), f a = b := by
  rw [map_eq_pure_bind, WordInterface.mem_lowerWith_bind_iff] at h
  rcases h with ⟨a, ha, hb⟩
  exact ⟨a, ha, (WordInterface.eq_of_mem_lowerWith_pure hb).symm⟩

private theorem length_uniformBits_of_mem_low {lim K : ℕ} {bs : List Bool}
    (h : bs ∈ OracleComp.support (low lim (ProbOracleComp.sample (uniformBits K)))) :
    bs.length = K := by
  dsimp only [low] at h
  rw [ProbOracleComp.lowerWith_sample] at h
  have hs : bs ∈ (ProbComp.eval (uniformBits K)).support :=
    (congrArg (bs ∈ ·) (ProbOracleComp.support_sample
      (spec := fun _ : (WordInterface.net hcomMulIdealNetPort).Channel × List Bool => List Bool)
      (uniformBits K))).mp h
  rw [eval_uniformBits, uniformList, PMF.mem_support_map_iff] at hs
  rcases hs with ⟨f, -, rfl⟩
  exact List.length_ofFn

private theorem length_sampleOrPure_of_mem_low {lim K : ℕ} {o : Option (List Bool)}
    {bs : List Bool} (ho : ∀ xs, o = some xs → xs.length = K)
    (h : bs ∈ OracleComp.support (low lim (sampleOrPure K o))) : bs.length = K := by
  cases o with
  | some xs =>
    rw [WordInterface.eq_of_mem_lowerWith_pure h]
    exact ho xs rfl
  | none => exact length_uniformBits_of_mem_low h

private theorem reply_of_mem_low_queryNet {lim : ℕ}
    {q : RoutedNetQ 2 HComMulInput HComMulBackdoor}
    {r : RoutedNetR HComMulOutput HComMulBackR}
    (h : r ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net hcomMulIdealNetPort) lim
      (queryNet (NetR := RoutedNetR HComMulOutput HComMulBackR) q))) :
    ∃ u : List Bool, u.length ≤ lim ∧ hcomMulIdealNetPort.replyDecoder.decode u = r := by
  dsimp only [queryNet, ProbOracleComp.lowerWith] at h
  rw [ProbOracleComp.simulate_query] at h
  dsimp only [WordInterface.lowerQuery] at h
  obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
  obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
  exact ⟨w.take lim, List.length_take_le lim w, rfl⟩

private theorem length_toAnd?_le (o : Option HComMulOutput) :
    (encSilentOption encHComAndOutput (o.bind HComMulOutput.toAnd?)).length ≤
      (encSilentOption encHComMulOutput o).length := by
  cases o with
  | none => rfl
  | some a =>
    cases a with
    | mulShare _ _ => simp [HComMulOutput.toAnd?]
    | committed _ | openedLin _ _ | andVerified _ _ _ _ | aborted =>
      simp only [Option.bind_some, HComMulOutput.toAnd?, encSilentOption_some, List.length_cons]
      rw [encHComAndOutput_apply, encHComMulOutput_apply]
      enc_len [encHComAndOutput_toSum, encHComMulOutput_toSum, encUnit_apply]

private theorem length_qIdealParty_toAnd_le {lim R : ℕ} {i : Fin 2} {x : HComMulInput}
    {o : Option HComMulOutput}
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R)
    (ho : o ∈ OracleComp.support (low lim (qIdealParty i x))) :
    (encSilentOption encHComAndOutput (o.bind HComMulOutput.toAnd?)).length ≤ R := by
  obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp ho
  cases r with
  | inr _ =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    simp
  | inl o' =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    obtain ⟨u, hu, hdec⟩ := reply_of_mem_low_queryNet hr
    have h1 := length_toAnd?_le o'
    have h2 : (encSilentOption encHComMulOutput o').length ≤
        (hcomMulIdealNetPort.reply (.inl o')).length := by
      change _ ≤ (encSum (encSilentOption encHComMulOutput) encHComMulBackR (.inl o')).length
      enc_len
    exact h1.trans (h2.trans (hdec ▸ hR u hu))

private theorem length_qIdealHComBack_le {lim R : ℕ} {bq : HComAndBackdoor}
    {o : Option HComAndOutput}
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R)
    (ho : o ∈ OracleComp.support (low lim (qIdealHComBack bq))) :
    (encSilentOption encHComAndOutput o).length ≤ R := by
  obtain ⟨br, hbr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp ho
  obtain ⟨r, hr, hret2⟩ := WordInterface.mem_lowerWith_bind_iff.mp hbr
  cases r with
  | inl _ =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret2] at hret
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    simp
  | inr br' =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret2] at hret
    cases br' with
    | mulStatus _ _ _ _ | ack =>
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      simp
    | hcomAnd o' =>
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      obtain ⟨u, hu, hdec⟩ := reply_of_mem_low_queryNet hr
      have h1 : (encSilentOption encHComAndOutput o').length ≤
          (hcomMulIdealNetPort.reply (.inr (.hcomAnd o'))).length := by
        change _ ≤ (encSum _ encHComMulBackR (.inr (.hcomAnd o'))).length
        rw [length_encSum, Sum.elim_inr, encHComMulBackR_apply]
        enc_len [encHComMulBackR_toSum]
      exact h1.trans (hdec ▸ hR u hu)

theorem length_realQuery_sub_ge (j : Fin 2)
    (subQ : RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j)) :
    ((hcomMulSubRoutedNetPort j).query subQ).length ≤
      (hcomMulRealNetPort.query (.inr (.sub j subQ))).length := by
  change _ ≤ (true :: true :: encProd (encFinite (Fin 2)) encBits
    (j, (hcomMulSubRoutedNetPort j).query subQ)).length
  enc_len

private theorem length_realReply_sub_le (j : Fin 2)
    (subR : RoutedNetR (HComMulSubOut j) (HComMulIdealNR j)) :
    (hcomMulRealNetPort.reply (.inr (.inr ⟨j, subR⟩))).length ≤
      ((hcomMulSubRoutedNetPort j).reply subR).length + 5 := by
  have hj := length_encFinite_fin2_le j
  change (true :: true :: encProd (encFinite (Fin 2)) encBits
    (j, (hcomMulSubRoutedNetPort j).reply subR)).length ≤ _
  enc_len [hj]

private theorem length_realReply_outer (r : MulNetR) :
    (hcomMulRealNetPort.reply (.inr (.inl r))).length = (encMulNetR r).length + 2 := rfl

private theorem length_encMulNetR_le (r : MulNetR) :
    (encMulNetR r).length ≤ match r with
      | .ack => 1
      | .challenge none => 1
      | .challenge (some es) => es.length + 2 := by
  cases r with
  | ack => decide
  | challenge o =>
    cases o with
    | none => decide
    | some es =>
      rw [encMulNetR_apply]
      enc_len [encMulNetR_toSum, encSilentOption_some]

private theorem length_otBackReply_le (r : OTBackdoorReply) :
    (mulOTBackPort.reply r).length ≤ 16 := by
  cases r with
  | ack => decide
  | status st =>
    rcases st with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem length_otRecvOut_le (κ : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    (mulOTPartyPort.reply (ot.recvOut κ sid)).length ≤ mulOTLen κ + 2 := by
  dsimp only [MulOTWordState.recvOut]
  split_ifs
  · change ([true] : List Bool).length ≤ _
    simp
  · cases ot.msgs.lookup sid with
    | none => simp [mulOTPartyPort, WordPort.party]
    | some msgs =>
      cases ot.choice.lookup sid with
      | none => simp [mulOTPartyPort, WordPort.party]
      | some b =>
        change (true :: true :: (fitOTMessages (mulOTLen κ) msgs).select b).length ≤ _
        simp only [List.length_cons, fitOTMessages_select, List.length_ofFn]
        omega
  · simp [mulOTPartyPort, WordPort.party]

private theorem slen_setHCom_le (s : HComMulSimWordState) {h' : HComAndWordState} {d : ℕ}
    (hh : (encHComAndWordState h').length ≤ (encHComAndWordState s.hcom).length + d) :
    slen { s with hcom := h' } ≤ slen s + d := by
  rw [length_encHComMulSimWordState, length_encHComMulSimWordState]
  dsimp only
  omega

private theorem slen_setOT_le (s : HComMulSimWordState) {ot' : MulOTWordState} {d : ℕ}
    (ho : (encMulOTWordState ot').length ≤ (encMulOTWordState s.ot).length + d) :
    slen { s with ot := ot' } ≤ slen s + 2 * d := by
  rw [length_encHComMulSimWordState, length_encHComMulSimWordState]
  dsimp only
  omega

private theorem slen_ge_hcom (s : HComMulSimWordState) :
    (encHComAndWordState s.hcom).length ≤ slen s := by
  rw [length_encHComMulSimWordState]
  omega

private theorem netGrowth_ge_lin (c κ : ℕ) :
    4096 * mulCheckReps κ * (slotBits c κ + 1) ≤ netGrowth c κ ∧
    1024 * mulCheckReps κ * mulCheckReps κ * (slotBits c κ + 1) ≤ netGrowth c κ ∧
    1024 * (slotBits c κ + 1) + 1024 * mulOTLen κ + 1024 ≤ netGrowth c κ := by
  have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hB : 1 ≤ slotBits c κ + 1 := Nat.succ_pos _
  have hKK : mulCheckReps κ ≤ mulCheckReps κ * mulCheckReps κ := Nat.le_mul_self _
  have h8 : 8192 * mulCheckReps κ * (slotBits c κ + 1) ≤ netGrowth c κ := by
    dsimp only [netGrowth]
    exact Nat.mul_le_mul_right _ (by nlinarith only [hK, hKK])
  refine ⟨(Nat.mul_le_mul_right _ (by omega)).trans h8,
    Nat.mul_le_mul_right _ (by nlinarith only [hK, hKK]), ?_⟩
  refine le_trans ?_ h8
  rw [hL]
  nlinarith only [hK, hB]

/-! ### Subroutine growth bounds (`Sub0` and `Sub1`) -/

private theorem growth_sub0Party (c lim : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (s : HComMulSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimWordState}
    (hy : y ∈ OracleComp.support (low lim (simSub0PartyWord c C i x s))) :
    ((hcomMulSubRoutedNetPort 0).reply y.1).length ≤
        16 * (hcomAndPartyPort.query (i, x)).length + R + 40 ∧
      slen y.2 ≤ slen s + 32 * (hcomAndPartyPort.query (i, x)).length + 192 := by
  have hnone : (encSilentOption encHComAndOutput none).length ≤ 1 := by decide
  have hab : (encSilentOption encHComAndOutput (some .aborted)).length ≤ 16 := by decide
  have hst := slen_setHCom_le s (by
    simpa only [Nat.add_assoc] using length_encHComAndWordState_stepInput_le (i, x) s.hcom)
  have hrp : (encSilentOption encHComAndOutput (s.hcom.stepInput i x).1).length ≤
      16 * (hcomAndPartyPort.query (i, x)).length + 36 :=
    length_encHComAndWordState_reply_stepInput_le (i, x) s.hcom
  have hok {o : Option HComAndOutput} {s'}
      (hp : y ∈ OracleComp.support (low lim (pure (.inl o, s'))))
      (hr : (encSilentOption encHComAndOutput o).length ≤
        16 * (hcomAndPartyPort.query (i, x)).length + R + 39)
      (hs : slen s' ≤ slen s + 32 * (hcomAndPartyPort.query (i, x)).length + 192) :
      ((hcomMulSubRoutedNetPort 0).reply y.1).length ≤
          16 * (hcomAndPartyPort.query (i, x)).length + R + 40 ∧
        slen y.2 ≤ slen s + 32 * (hcomAndPartyPort.query (i, x)).length + 192 := by
    rw [WordInterface.eq_of_mem_lowerWith_pure hp]
    refine ⟨?_, hs⟩
    change (encSilentOption encHComAndOutput o).length + 1 ≤ _
    omega
  dsimp only [simSub0PartyWord] at hy
  rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
  · exact hok hy (by omega) (by omega)
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ =>
    rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      exact hok hret (by omega) (by omega)
    · exact hok hy (by omega) (by omega)
  | queryCommit _ | queryOpen _ =>
    rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · obtain ⟨o, ho, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      have hto := length_qIdealParty_toAnd_le hR ho
      exact hok hret (by omega) (by omega)
    · exact hok hy (by omega) (by omega)
  | queryAnd _ _ _ =>
    rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨o, ho, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
        have hto := length_qIdealParty_toAnd_le hR ho
        exact hok hret (by omega) (by omega)
      · obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
        rcases mem_low_ite hret with ⟨-, hret⟩ | ⟨-, hret⟩
        · exact hok hret (by omega) (by omega)
        · exact hok hret (by omega) (by omega)
    · exact hok hy (by omega) (by omega)

private theorem growth_sub0Back (c lim : ℕ) (C : Finset (Fin 2)) (bq : HComAndBackdoor)
    (s : HComMulSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimWordState}
    (hy : y ∈ OracleComp.support (low lim (simSub0BackWord c C bq s))) :
    ((hcomMulSubRoutedNetPort 0).reply y.1).length ≤
        slen s + 16 * (hcomAndBackPort.query bq).length + R + 40 ∧
      slen y.2 ≤ slen s + 32 * (hcomAndBackPort.query bq).length + 192 := by
  have hnone : (encSilentOption encHComAndOutput none).length ≤ 1 := by decide
  have hst := slen_setHCom_le s (by
    simpa only [Nat.add_assoc] using length_encHComAndWordState_stepBackdoor_le bq s.hcom)
  have hrp : (encSilentOption encHComAndOutput (s.hcom.stepBackdoor bq).1).length ≤
      (encHComAndWordState s.hcom).length + 16 * (hcomAndBackPort.query bq).length + 36 :=
    length_encHComAndWordState_reply_stepBackdoor_le bq s.hcom
  have hhc := slen_ge_hcom s
  have hok {o : Option HComAndOutput} {s'}
      (hp : y ∈ OracleComp.support (low lim (pure (.inr o, s'))))
      (hr : (encSilentOption encHComAndOutput o).length ≤
        slen s + 16 * (hcomAndBackPort.query bq).length + R + 39)
      (hs : slen s' ≤ slen s + 32 * (hcomAndBackPort.query bq).length + 192) :
      ((hcomMulSubRoutedNetPort 0).reply y.1).length ≤
          slen s + 16 * (hcomAndBackPort.query bq).length + R + 40 ∧
        slen y.2 ≤ slen s + 32 * (hcomAndBackPort.query bq).length + 192 := by
    rw [WordInterface.eq_of_mem_lowerWith_pure hp]
    refine ⟨?_, hs⟩
    change (encSilentOption encHComAndOutput o).length + 1 ≤ _
    omega
  have hmut {P : Prop} [Decidable P]
      (hp : y ∈ OracleComp.support (low lim (if P then do
          let _ ← qIdealBack (.hcomAnd bq)
          return (.inr none, { s with hcom := (s.hcom.stepBackdoor bq).2 })
        else pure (.inr none, { s with hcom := (s.hcom.stepBackdoor bq).2 })))) :
      ((hcomMulSubRoutedNetPort 0).reply y.1).length ≤
          slen s + 16 * (hcomAndBackPort.query bq).length + R + 40 ∧
        slen y.2 ≤ slen s + 32 * (hcomAndBackPort.query bq).length + 192 := by
    rcases mem_low_ite hp with ⟨-, hp⟩ | ⟨-, hp⟩
    · obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hp
      exact hok hret (by omega) (by omega)
    · exact hok hp (by omega) (by omega)
  have hqry {P : Prop} [Decidable P]
      (hp : y ∈ OracleComp.support (low lim (if P then do
          let o ← qIdealHComBack bq
          return (.inr o, s)
        else pure (.inr (s.hcom.stepBackdoor bq).1, s)))) :
      ((hcomMulSubRoutedNetPort 0).reply y.1).length ≤
          slen s + 16 * (hcomAndBackPort.query bq).length + R + 40 ∧
        slen y.2 ≤ slen s + 32 * (hcomAndBackPort.query bq).length + 192 := by
    rcases mem_low_ite hp with ⟨-, hp⟩ | ⟨-, hp⟩
    · obtain ⟨o, ho, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hp
      have hqo := length_qIdealHComBack_le hR ho
      exact hok hret (by omega) (by omega)
    · exact hok hp (by omega) (by omega)
  rcases bq with ⟨_, cmd⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · cases cmd with
    | queryCommit _ | queryOpen _ => exact hqry hy
    | deliverCommit _ | deliverOpen _ => exact hmut hy
    | abort =>
      obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      exact hok hret (by omega) (by omega)
  · exact hqry hy
  · exact hmut hy
  · exact hmut hy

private theorem growth_sub1Party (c κ lim : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (s : HComMulSimWordState)
    {y : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComMulSimWordState}
    (hy : y ∈ OracleComp.support (low lim (simSub1Word c κ C (.inl (i, req)) s))) :
    ((hcomMulSubRoutedNetPort 1).reply y.1).length ≤ mulOTLen κ + 20 ∧
      slen y.2 ≤ slen s + 24 * ((hcomMulSubRoutedNetPort 1).query (.inl (i, req))).length +
        24 * mulOTLen κ + 24 := by
  have hsid : (encMulOTSID req.ssid).length ≤
      ((hcomMulSubRoutedNetPort 1).query (.inl (i, req))).length := by
    change _ ≤ (false :: encProd (encFinEnum (Fin 2))
      (encSubSessionInput MulOTSID _ encMulOTSID encOTBitsInput) (i, req)).length
    enc_len [encSubSessionInput_apply, encSubSessionInputFields]
  have hnone : (mulOTPartyPort.reply none).length = 0 := rfl
  dsimp only [simSub1Word] at hy
  rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have hstep := length_ot_stepIn_le κ i req s.ot
    have hst := slen_setOT_le s (by omega :
      (encMulOTWordState (s.ot.stepIn κ i req).2).length ≤
        (encMulOTWordState s.ot).length +
          (8 * (encMulOTSID req.ssid).length + 12 * mulOTLen κ + 10))
    dsimp only
    refine ⟨?_, by omega⟩
    change (mulOTPartyPort.reply (s.ot.stepIn κ i req).1).length + 1 ≤ _
    have hrecv := length_otRecvOut_le κ s.ot req.ssid
    dsimp only [MulOTWordState.stepIn]
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      cases req.input <;> dsimp only
      · split_ifs <;> dsimp only <;> omega
      all_goals omega
    · rw [ite_eq_right hi]
      cases req.input <;> dsimp only
      · omega
      · split_ifs <;> dsimp only <;> omega
      · omega
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    dsimp only
    refine ⟨?_, by omega⟩
    change (mulOTPartyPort.reply none).length + 1 ≤ _
    omega

private theorem growth_sub1Back (c κ lim : ℕ) (C : Finset (Fin 2))
    (bq : SubSessionBackdoor MulOTSID OTBackdoor) (s : HComMulSimWordState)
    {y : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComMulSimWordState}
    (hy : y ∈ OracleComp.support (low lim (simSub1Word c κ C (.inr bq) s))) :
    ((hcomMulSubRoutedNetPort 1).reply y.1).length ≤ mulOTLen κ + 20 ∧
      slen y.2 ≤ slen s + 24 * ((hcomMulSubRoutedNetPort 1).query (.inr bq)).length +
        24 * mulOTLen κ + 24 := by
  have hsid : (encMulOTSID bq.ssid).length ≤
      ((hcomMulSubRoutedNetPort 1).query (.inr bq)).length := by
    change _ ≤ (true :: encSubSessionBackdoor MulOTSID _ encMulOTSID
      fotBoolBackPort.query bq).length
    enc_len [encSubSessionBackdoor_apply, encSubSessionBackdoorFields]
  have hrep (r : OTBackdoorReply) :
      ((hcomMulSubRoutedNetPort 1).reply (.inr r)).length ≤ mulOTLen κ + 20 := by
    have hr := length_otBackReply_le r
    change (mulOTBackPort.reply r).length + 1 ≤ _
    omega
  dsimp only [simSub1Word, simSub1BackWord] at hy
  rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
  · cases hc : s.ot.choice.lookup bq.ssid with
    | none =>
      simp only [hc] at hy
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      dsimp only
      exact ⟨hrep .ack, by omega⟩
    | some c' =>
      simp only [hc] at hy
      obtain ⟨v0, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨v1, hv1, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
      obtain ⟨v2, hv2, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h2
      have hmap (o : Option ChalTriple) :
          ∀ xs, o.map (deriveV (mulCheckReps κ) v0 c') = some xs → xs.length = mulCheckReps κ := by
        rintro xs hxs
        rcases Option.map_eq_some_iff.mp hxs with ⟨tr, -, rfl⟩
        exact length_deriveV _ _ _ _
      have hl1 := length_sampleOrPure_of_mem_low (hmap _) hv1
      have hl2 := length_sampleOrPure_of_mem_low (hmap _) hv2
      have hvs : (v0 :: (v1 ++ v2)).length = mulOTLen κ := by
        simp only [List.length_cons, List.length_append, hl1, hl2, mulOTLen]
        omega
      obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
      have hot : (encMulOTWordState { s.ot with
          msgs := (bq.ssid, ⟨v0 :: (v1 ++ v2), v0 :: (v1 ++ v2)⟩) :: s.ot.msgs
          deliv := bq.ssid :: s.ot.deliv }).length ≤
          (encMulOTWordState s.ot).length +
            (12 * (encMulOTSID bq.ssid).length + 12 * mulOTLen κ + 12) := by
        have hm : (encOTBitsMsgs ⟨v0 :: (v1 ++ v2), v0 :: (v1 ++ v2)⟩).length =
            3 * mulOTLen κ + 1 := by
          rw [length_encOTBitsMsgs]
          dsimp only
          omega
        rw [length_encMulOTWordState, length_encMulOTWordState]
        enc_len [encList_cons, hm]
      have hst := slen_setOT_le s hot
      dsimp only at hst ⊢
      exact ⟨hrep .ack, by omega⟩
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have hstep := length_ot_stepBack_le bq s.ot
    have hst := slen_setOT_le s (by omega :
      (encMulOTWordState (s.ot.stepBack bq).2).length ≤
        (encMulOTWordState s.ot).length + (4 * (encMulOTSID bq.ssid).length + 2))
    dsimp only
    exact ⟨hrep _, by omega⟩

/-! ### Outer `MulNetQ` growth bounds -/

private abbrev NetOK (c κ : ℕ) (s : HComMulSimWordState) (y : MulNetR × HComMulSimWordState) :
    Prop :=
  (encMulNetR y.1).length ≤ slen s + mulCheckReps κ + 2 ∧ slen y.2 ≤ slen s + netGrowth c κ

private theorem netOK_ack {c κ : ℕ} {s s' : HComMulSimWordState}
    (hs : slen s' ≤ slen s + netGrowth c κ) : NetOK c κ s (.ack, s') :=
  ⟨(length_encMulNetR_le .ack).trans (show 1 ≤ _ by omega), hs⟩

private theorem netOK_of_pure {c κ lim : ℕ} {s s' : HComMulSimWordState} {y}
    (hy : y ∈ OracleComp.support (low lim (pure (.ack, s'))))
    (hs : slen s' ≤ slen s + netGrowth c κ) : NetOK c κ s y :=
  WordInterface.eq_of_mem_lowerWith_pure hy ▸ netOK_ack hs

private theorem netOK_of_pure_self {c κ lim : ℕ} {s : HComMulSimWordState} {y}
    (hy : y ∈ OracleComp.support (low lim (pure (.ack, s)))) : NetOK c κ s y :=
  netOK_of_pure hy (Nat.le_add_right _ _)

private theorem netOK_of_bind_pure {α : Type} {c κ lim : ℕ} {s s' : HComMulSimWordState}
    {p : ProbOracleComp HComMulIdealNetSpec α} {y}
    (hy : y ∈ OracleComp.support (low lim (p >>= fun _ => pure (.ack, s'))))
    (hs : slen s' ≤ slen s + netGrowth c κ) : NetOK c κ s y := by
  obtain ⟨-, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  exact netOK_of_pure hret hs

private theorem netOK_of_chalNone {c κ lim : ℕ} {s : HComMulSimWordState} {y}
    (hy : y ∈ OracleComp.support (low lim (pure (.challenge none, s)))) : NetOK c κ s y :=
  WordInterface.eq_of_mem_lowerWith_pure hy ▸
    ⟨(length_encMulNetR_le (.challenge none)).trans (show 1 ≤ _ by omega), Nat.le_add_right _ _⟩

private theorem netOK_of_chalSome {c κ lim : ℕ} {s s' : HComMulSimWordState} {es : List Bool} {y}
    (hy : y ∈ OracleComp.support (low lim (pure (.challenge (some es), s'))))
    (hes : es.length ≤ slen s + mulCheckReps κ)
    (hs : slen s' ≤ slen s + netGrowth c κ) : NetOK c κ s y :=
  WordInterface.eq_of_mem_lowerWith_pure hy ▸
    ⟨(length_encMulNetR_le (.challenge (some es))).trans (Nat.add_le_add_right hes 2), hs⟩

private theorem slen_p0_abort_le {c κ mId : ℕ} (s : HComMulSimWordState) (hm : mId < c) :
    slen { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } } ≤
      slen s + netGrowth c κ := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hG := (netGrowth_ge_lin c κ).2.2
  rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
    length_encMulP0SimWord, length_encMulP0SimWord]
  enc_len [encList_cons, hmL, hG]

private theorem slen_p1_abort_le {c κ mId : ℕ} (s : HComMulSimWordState) (hm : mId < c) :
    slen { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } } ≤
      slen s + netGrowth c κ := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hG := (netGrowth_ge_lin c κ).2.2
  rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
    length_encMulP1SimWord, length_encMulP1SimWord]
  enc_len [encList_cons, hmL, hG]

private theorem growth_initR (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simInitRWord c κ C mId s))) :
    NetOK c κ s y := by
  dsimp only [simInitRWord] at hy
  split_ifs at hy with hg
  · have hm : mId < c := by simp_all
    obtain ⟨r, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    cases hr : extractMulReq r 0 with
    | none =>
      simp only [hr] at hret
      exact netOK_of_pure_self hret
    | some sp =>
      simp only [hr] at hret
      split_ifs at hret with hsp
      · rw [WordInterface.eq_of_mem_lowerWith_pure hret]
        refine netOK_ack ?_
        have hmL := length_lt_c_le_slotBits (κ := κ) hm
        have hspL := length_encMulSpec_of_inBounds (κ := κ) hsp
        have hRL := length_encNat_le_slotBits (slotR_lt (κ := κ) hm).le
        have hhc := length_stepInput_commit_le s.hcom 0 (slotR c κ mId) false
        have hG := (netGrowth_ge_lin c κ).2.2
        have hb := length_bool false
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP0SimWord, length_encMulP0SimWord]
        enc_len [encList_cons, hmL, hspL, hRL, hhc, hG, hb]
      · exact netOK_of_pure_self hret
  · exact netOK_of_pure_self hy

private theorem growth_startOT0 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) :
    slen (simStartOT0Pure c κ C mId j s) ≤ slen s + netGrowth c κ := by
  dsimp only [simStartOT0Pure]
  split_ifs with hg
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    cases hr : reqGet c s.p0.req mId with
    | none => exact Nat.le_add_right _ _
    | some sp =>
      have hsp := reqGet_inBounds hr
      have hmL := length_lt_c_le_slotBits (κ := κ) hm
      have hjL := length_rep_le_slotBits hm hj
      have hsid := length_encMulOTSID_of_bounds hsp hm hj
      have hh1 := length_commitZerosRangeWord_le 0 (slotMaskR c κ mId j 0) (2 * mulCheckReps κ)
        (B := slotBits c κ) (fun t ht => by
          simpa [slotMaskR] using length_encNat_le_slotBits (slotMaskR_lt hm hj ht).le) s.hcom
      have hh2 := length_commitZerosRangeWord_le 0 (slotMaskU c κ mId j 0) (mulOTLen κ)
        (B := slotBits c κ) (fun t ht => by
          simpa [slotMaskU] using length_encNat_le_slotBits (slotMaskU_lt hm hj ht).le)
        (commitZerosRangeWord 0 (slotMaskR c κ mId j 0) (2 * mulCheckReps κ) s.hcom)
      have hot := length_ot_stepIn_le κ 0
        ⟨⟨sp, mId, j⟩, .send ⟨List.replicate (mulOTLen κ) false,
          List.replicate (mulOTLen κ) false⟩⟩ s.ot
      have hG := (netGrowth_ge_lin c κ).1
      have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
      have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
      have hstep : slen { s with
          p0 := { s.p0 with otStarted := (mId, j) :: s.p0.otStarted }
          hcom := commitZerosRangeWord 0 (slotMaskU c κ mId j 0) (mulOTLen κ)
            (commitZerosRangeWord 0 (slotMaskR c κ mId j 0) (2 * mulCheckReps κ) s.hcom)
          ot := (s.ot.stepIn κ 0 ⟨⟨sp, mId, j⟩, .send ⟨List.replicate (mulOTLen κ) false,
            List.replicate (mulOTLen κ) false⟩⟩).2 } ≤
          slen s + (24 * slotBits c κ + 12) +
            (2 * mulCheckReps κ + mulOTLen κ) * (64 * slotBits c κ + 384) +
            2 * (8 * (17 * slotBits c κ + 8) + 12 * mulOTLen κ + 10) := by
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP0SimWord, length_encMulP0SimWord, Nat.add_mul]
        dsimp only at hot ⊢
        enc_len [encList_cons, hmL, hjL, hsid, hh1, hh2, hot]
      refine hstep.trans ?_
      rw [hL]
      nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)]
  · exact Nat.le_add_right _ _

private theorem growth_respondChal1 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simRespondChal1Word c κ C mId j es s))) :
    NetOK c κ s y := by
  dsimp only [simRespondChal1Word] at hy
  split_ifs at hy with hg
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    have hes : es.length = mulCheckReps κ := by simp_all
    cases hr : reqGet c s.p0.req mId with
    | none =>
      simp only [hr] at hy
      exact netOK_of_pure_self hy
    | some sp =>
      simp only [hr] at hy
      obtain ⟨ys, hys, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨as, has, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
      have hysL := length_uniformBits_of_mem_low hys
      have hasL := length_sampleOrPure_of_mem_low (fun _ h => length_deriveA? h) has
      rw [WordInterface.eq_of_mem_lowerWith_pure hret]
      refine netOK_ack ?_
      have hmL := length_lt_c_le_slotBits (κ := κ) hm
      have hjL := length_rep_le_slotBits hm hj
      have htr : (encChalTriple ⟨es, ys, as⟩).length = 5 * mulCheckReps κ + 2 := by
        rw [length_encChalTriple]
        dsimp only
        omega
      have hhc := length_setOpenedPairWord_le es ys as hm hj (Nat.zero_le _) s.hcom
      have hG := (netGrowth_ge_lin c κ).1
      have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
      have hB : slen { s with
          p0 := { s.p0 with chal1Done := (mId, j) :: s.p0.chal1Done }
          chal1Data := ((mId, j), ⟨es, ys, as⟩) :: s.chal1Data
          hcom := setOpenedPairWord c κ mId j 0 es ys as (mulCheckReps κ) s.hcom } ≤
          slen s + 48 * slotBits c κ + 20 * mulCheckReps κ + 64 +
            mulCheckReps κ * (256 * slotBits c κ + 208) := by
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP0SimWord, length_encMulP0SimWord]
        enc_len [encList_cons, hmL, hjL, htr, hhc]
      exact hB.trans (by nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)])
  · exact netOK_of_pure_self hy

private theorem growth_sendChal2 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simSendChal2Word c κ C mId j s))) :
    NetOK c κ s y := by
  dsimp only [simSendChal2Word] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    cases hc2 : s.p0.chal2.lookup (mId, j) with
    | some es =>
      simp only [hc2] at hy
      have h1 := length_lookup_bits_le s.p0.chal2 hc2
      have h2 := length_encHComMulSimWordState s
      have h3 := length_encMulP0SimWord s.p0
      exact netOK_of_chalSome hy (by omega) (Nat.le_add_right _ _)
    | none =>
      simp only [hc2] at hy
      rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · cases hr : reqGet c s.p0.req mId with
        | none =>
          simp only [hr] at hy
          exact netOK_of_chalNone hy
        | some sp =>
          simp only [hr] at hy
          rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
          · obtain ⟨es, hes, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
            obtain ⟨ys, hys, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
            obtain ⟨as, has, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h2
            have hesL := length_uniformBits_of_mem_low hes
            have hysL := length_uniformBits_of_mem_low hys
            have hasL := length_sampleOrPure_of_mem_low (fun _ h => length_deriveA? h) has
            refine netOK_of_chalSome hret (by omega) ?_
            have hmL := length_lt_c_le_slotBits (κ := κ) hm
            have hjL := length_rep_le_slotBits hm hj
            have htr : (encChalTriple ⟨es, ys, as⟩).length = 5 * mulCheckReps κ + 2 := by
              rw [length_encChalTriple]
              dsimp only
              omega
            have hhc := length_setOpenedPairWord_le es ys as hm hj le_rfl s.hcom
            have hG := (netGrowth_ge_lin c κ).1
            have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
            have hB : slen { s with
                p0 := { s.p0 with chal2 := ((mId, j), es) :: s.p0.chal2 }
                chal2Data := ((mId, j), ⟨es, ys, as⟩) :: s.chal2Data
                hcom := setOpenedPairWord c κ mId j (mulCheckReps κ) es ys as
                  (mulCheckReps κ) s.hcom } ≤
                slen s + 96 * slotBits c κ + 32 * mulCheckReps κ + 96 +
                  mulCheckReps κ * (256 * slotBits c κ + 208) := by
              rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
                length_encMulP0SimWord, length_encMulP0SimWord]
              enc_len [encList_cons, hmL, hjL, hesL, htr, hhc]
            exact hB.trans (by nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)])
          · exact netOK_of_chalNone hy
      · exact netOK_of_chalNone hy
  · exact netOK_of_chalNone hy

private theorem growth_verifyChal2 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simVerifyChal2Word c κ C mId j s))) :
    NetOK c κ s y := by
  dsimp only [simVerifyChal2Word] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    have hmL := length_lt_c_le_slotBits (κ := κ) hm
    have hjL := length_rep_le_slotBits hm hj
    have hG := (netGrowth_ge_lin c κ).2.2
    cases hcd : s.chal2Data.lookup (mId, j) with
    | none =>
      simp only [hcd] at hy
      exact netOK_of_pure_self hy
    | some tr =>
      simp only [hcd] at hy
      cases hv : verifyB2SimWord c κ mId j tr (mulCheckReps κ) s.hcom with
      | waiting =>
        simp only [hv] at hy
        exact netOK_of_pure_self hy
      | passed _ =>
        simp only [hv] at hy
        refine netOK_of_pure hy ?_
        have hb := length_bool true
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP0SimWord, length_encMulP0SimWord]
        enc_len [encList_cons, hmL, hjL, hG, hb]
      | failed =>
        simp only [hv] at hy
        refine netOK_of_bind_pure hy ?_
        have hb := length_bool false
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP0SimWord, length_encMulP0SimWord]
        enc_len [encList_cons, hmL, hjL, hG, hb]
  · exact netOK_of_pure_self hy

private theorem growth_openD (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simOpenDWord c κ C mId s))) :
    NetOK c κ s y := by
  dsimp only [simOpenDWord] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    cases hr : reqGet c s.p0.req mId with
    | none =>
      simp only [hr] at hy
      exact netOK_of_pure_self hy
    | some sp =>
      simp only [hr] at hy
      obtain ⟨_, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      rcases mem_low_ite h1 with ⟨-, h1⟩ | ⟨-, h1⟩
      · obtain ⟨d, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
        refine netOK_of_pure hret ?_
        have hmL := length_lt_c_le_slotBits (κ := κ) hm
        have hD := (length_linBeaver_le (κ := κ) hm (mulSpec_bounds (reqGet_inBounds hr)).1
          false).1
        have hhc := length_hcomSetOpened_le s.hcom 0 (linD c κ mId sp.idA) d
        have hb := length_bool d
        have hG0 := (netGrowth_ge_lin c κ).2.2
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP0SimWord, length_encMulP0SimWord]
        enc_len [encList_cons, hmL, hD, hhc, hb, hG0]
      · exact netOK_of_pure_self h1
  · exact netOK_of_pure_self hy

private theorem growth_commitU (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simCommitUWord c κ C mId s))) :
    NetOK c κ s y := by
  dsimp only [simCommitUWord] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    cases hr : reqGet c s.p0.req mId <;> cases hd : s.p0.beaverD.lookup mId <;>
      simp only [hr, hd] at hy
    case some.some sp d =>
      obtain ⟨_, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      rcases mem_low_ite h1 with ⟨-, h1⟩ | ⟨-, h1⟩
      · cases hco : classifyOpen (s.hcom.stepInput 0 (.queryOpen (linE c κ mId sp.idB))).1 with
        | waiting =>
          simp only [hco] at h1
          exact netOK_of_pure_self h1
        | aborted =>
          simp only [hco] at h1
          exact netOK_of_bind_pure h1 (slen_p0_abort_le s hm)
        | opened e =>
          simp only [hco] at h1
          have hok : slen { s with
              p0 := { s.p0 with beaverU := (mId, false) :: s.p0.beaverU }
              hcom := hcomSetOpened s.hcom 0 (linCheckU c κ mId sp.idU e) (d && e) } ≤
              slen s + netGrowth c κ := by
            obtain ⟨-, -, hU0, -⟩ := mulSpec_bounds (reqGet_inBounds hr)
            obtain ⟨-, -, hU, -⟩ := length_linBeaver_le (κ := κ) hm hU0 e
            have hmL := length_lt_c_le_slotBits (κ := κ) hm
            have hhc := length_hcomSetOpened_le s.hcom 0 (linCheckU c κ mId sp.idU e) (d && e)
            have hb := length_bool false
            have hG := (netGrowth_ge_lin c κ).1
            have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
            have hB : slen { s with
                p0 := { s.p0 with beaverU := (mId, false) :: s.p0.beaverU }
                hcom := hcomSetOpened s.hcom 0 (linCheckU c κ mId sp.idU e) (d && e) } ≤
                slen s + 16 * slotBits c κ + 64 +
                  32 * ((mulCheckReps κ + 2) * (2 * slotBits c κ + 1)) := by
              rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
                length_encMulP0SimWord, length_encMulP0SimWord]
              enc_len [encList_cons, hmL, hU, hhc, hb]
            exact hB.trans (by nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)])
          rcases mem_low_ite h1 with ⟨-, h1⟩ | ⟨-, h1⟩
          · obtain ⟨-, -, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
            obtain ⟨-, -, h3⟩ := WordInterface.mem_lowerWith_bind_iff.mp h2
            exact netOK_of_bind_pure h3 hok
          · obtain ⟨-, -, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
            exact netOK_of_bind_pure h2 hok
      · exact netOK_of_pure_self h1
    all_goals exact netOK_of_pure_self hy
  · exact netOK_of_pure_self hy

private theorem growth_finish0 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simFinish0Word c κ C mId s))) :
    NetOK c κ s y := by
  dsimp only [simFinish0Word] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    cases hr : reqGet c s.p0.req mId <;> cases hd : s.p0.beaverD.lookup mId <;>
      cases hu : s.p0.beaverU.lookup mId <;> simp only [hr, hd, hu] at hy
    case some.some.some sp d uSim =>
      cases hco : classifyOpen
          (s.hcom.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
      | waiting =>
        simp only [hco] at hy
        exact netOK_of_pure_self hy
      | aborted =>
        simp only [hco] at hy
        exact netOK_of_bind_pure hy (slen_p0_abort_le s hm)
      | opened b =>
        cases b with
        | true =>
          simp only [hco] at hy
          exact netOK_of_bind_pure hy (slen_p0_abort_le s hm)
        | false =>
          simp only [hco] at hy
          refine netOK_of_bind_pure hy ?_
          have hmL := length_lt_c_le_slotBits (κ := κ) hm
          have hb := length_bool uSim
          have hG0 := (netGrowth_ge_lin c κ).2.2
          rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
            length_encMulP0SimWord, length_encMulP0SimWord]
          enc_len [encList_cons, hmL, hb, hG0]
    all_goals exact netOK_of_pure_self hy
  · exact netOK_of_pure_self hy

private theorem growth_startOT1 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simStartOT1Word c κ C mId j s))) :
    NetOK c κ s y := by
  dsimp only [simStartOT1Word] at hy
  split_ifs at hy with hg
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    obtain ⟨r, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    cases hr : extractMulReq r 1 with
    | none =>
      simp only [hr] at hret
      exact netOK_of_pure_self hret
    | some sp =>
      simp only [hr] at hret
      split_ifs at hret with hsp
      · rw [WordInterface.eq_of_mem_lowerWith_pure hret]
        refine netOK_ack ?_
        have hmL := length_lt_c_le_slotBits (κ := κ) hm
        have hjL := length_rep_le_slotBits hm hj
        have hspL := length_encMulSpec_of_inBounds (κ := κ) hsp
        have hsid := length_encMulOTSID_of_bounds hsp hm hj
        have hot := length_ot_stepIn_le κ 1 ⟨⟨sp, mId, j⟩, .choose false⟩ s.ot
        have hG := (netGrowth_ge_lin c κ).2.2
        have hb := length_bool false
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP1SimWord, length_encMulP1SimWord]
        dsimp only at hot ⊢
        enc_len [encList_cons, hmL, hjL, hspL, hsid, hot, hG, hb]
      · exact netOK_of_pure_self hret
  · exact netOK_of_pure_self hy

private theorem growth_commitOT1 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simCommitOT1Word c κ C mId j s))) :
    NetOK c κ s y := by
  dsimp only [simCommitOT1Word] at hy
  split_ifs at hy with hg
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    cases hr : reqGet c s.p1.req mId with
    | none =>
      simp only [hr] at hy
      exact netOK_of_pure_self hy
    | some sp =>
      simp only [hr] at hy
      cases hco : classifyOT (mulOTLen κ) (s.ot.recvOut κ ⟨sp, mId, j⟩) with
      | waiting =>
        simp only [hco] at hy
        exact netOK_of_pure_self hy
      | aborted =>
        simp only [hco] at hy
        exact netOK_of_bind_pure hy (slen_p1_abort_le s hm)
      | opened b =>
        cases b with
        | false =>
          simp only [hco] at hy
          exact netOK_of_pure_self hy
        | true =>
          simp only [hco] at hy
          refine netOK_of_pure hy ?_
          have hmL := length_lt_c_le_slotBits (κ := κ) hm
          have hjL := length_rep_le_slotBits hm hj
          have hCL := length_encNat_le_slotBits (slotChoiceC_lt hm hj).le
          have hh1 := length_stepInput_commit_le s.hcom 1 (slotChoiceC c κ mId j) false
          have hh2 := length_commitZerosRangeWord_le 1 (slotRecvV c κ mId j 0) (mulOTLen κ)
            (B := slotBits c κ) (fun t ht => by
              simpa [slotRecvV] using length_encNat_le_slotBits (slotRecvV_lt hm hj ht).le)
            (s.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
          have hzs : (List.replicate (mulOTLen κ) false).length = mulOTLen κ :=
            List.length_replicate
          have hG := (netGrowth_ge_lin c κ).1
          have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
          have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
          have hB : slen { s with
              p1 := { s.p1 with
                recvV := ((mId, j), List.replicate (mulOTLen κ) false) :: s.p1.recvV }
              hcom := commitZerosRangeWord 1 (slotRecvV c κ mId j 0) (mulOTLen κ)
                (s.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2 } ≤
              slen s + 48 * slotBits c κ + 8 * mulOTLen κ + 32 +
                (mulOTLen κ + 1) * (64 * slotBits c κ + 384) := by
            rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
              length_encMulP1SimWord, length_encMulP1SimWord, Nat.succ_mul (mulOTLen κ)]
            enc_len [encList_cons, hmL, hjL, hCL, hh1, hh2, hzs]
          refine hB.trans ?_
          rw [hL]
          nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)]
  · exact netOK_of_pure_self hy

private theorem length_populateP1ChoicesWord_le {c κ mId : ℕ} (sp : MulSpec) (cs : List Bool)
    (ot : MulOTWordState) (p1a : MulP1SimWord) (h : HComAndWordState) (hm : mId < c) :
    let res := populateP1ChoicesWord c κ mId sp cs ot (mulCheckReps κ) (p1a, h)
    2 * (encMulP1SimWord res.1).length + (encHComAndWordState res.2).length ≤
      2 * (encMulP1SimWord p1a).length + (encHComAndWordState h).length +
        512 * mulCheckReps κ * mulCheckReps κ * (slotBits c κ + 1) := by
  have hmL := length_lt_c_le_slotBits (κ := κ) hm
  have hpop := foldl_range_growth
    (fun x : MulP1SimWord × HComAndWordState =>
      (encProd encMulP1SimWord encHComAndWordState x).length)
    (populateP1Step c κ mId sp cs ot)
    (k := mulCheckReps κ)
    (d := 96 * slotBits c κ + 8 * mulOTLen κ + 64 +
      (mulOTLen κ + 1) * (32 * slotBits c κ + 40))
    (fun acc j' hj' => by
      have hj'L := length_rep_le_slotBits hm hj'
      have hs := length_populateP1Step_prod_le c κ mId sp cs ot acc j'
        (B := slotBits c κ)
        (length_encNat_le_slotBits (slotChoiceC_lt hm hj').le)
        (fun t ht => by
          simpa [slotRecvV] using length_encNat_le_slotBits (slotRecvV_lt hm hj' ht).le)
      omega) (p1a, h)
  rw [length_encProd, length_encProd] at hpop
  have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hd : 96 * slotBits c κ + 8 * mulOTLen κ + 64 +
      (mulOTLen κ + 1) * (32 * slotBits c κ + 40) ≤
      512 * mulCheckReps κ * (slotBits c κ + 1) := by
    rw [hL]
    nlinarith only [hK, Nat.zero_le (slotBits c κ)]
  have hmul : mulCheckReps κ * (96 * slotBits c κ + 8 * mulOTLen κ + 64 +
      (mulOTLen κ + 1) * (32 * slotBits c κ + 40)) ≤
      512 * mulCheckReps κ * mulCheckReps κ * (slotBits c κ + 1) :=
    calc _ ≤ mulCheckReps κ * (512 * mulCheckReps κ * (slotBits c κ + 1)) :=
          Nat.mul_le_mul_left _ hd
      _ = _ := by ring
  dsimp only [populateP1ChoicesWord] at hpop ⊢
  linarith only [hpop, hmul]

private theorem growth_check0Com (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simCheck0ComWord c κ C mId j s))) :
    NetOK c κ s y := by
  dsimp only [simCheck0ComWord] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    have hmL := length_lt_c_le_slotBits (κ := κ) hm
    have hjL := length_rep_le_slotBits hm hj
    have hG0 := (netGrowth_ge_lin c κ).2.2
    let p1a := { s.p1 with ready0 := (mId, j) :: s.p1.ready0 }
    have hp1a : (encMulP1SimWord p1a).length ≤
        (encMulP1SimWord s.p1).length + 12 * slotBits c κ + 6 := by
      rw [length_encMulP1SimWord, length_encMulP1SimWord]
      enc_len [p1a, encList_cons, hmL, hjL]
    have hokA : slen { s with p1 := p1a } ≤ slen s + netGrowth c κ := by
      rw [length_encHComMulSimWordState, length_encHComMulSimWordState]
      dsimp only
      omega
    rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · cases hr : reqGet c s.p1.req mId with
        | none =>
          simp only [hr] at hy
          exact netOK_of_pure hy hokA
        | some sp =>
          simp only [hr] at hy
          obtain ⟨cs, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
          refine netOK_of_pure hret ?_
          have hpop := length_populateP1ChoicesWord_le (κ := κ) sp cs s.ot p1a s.hcom hm
          have hG2 := (netGrowth_ge_lin c κ).2.1
          have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
          have hKK : 1 ≤ mulCheckReps κ * mulCheckReps κ := hK.trans (Nat.le_mul_self _)
          have hsmall : 24 * (slotBits c κ + 1) ≤
              512 * (mulCheckReps κ * mulCheckReps κ) * (slotBits c κ + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [length_encHComMulSimWordState, length_encHComMulSimWordState]
          dsimp only [p1a] at hpop hp1a ⊢
          linarith only [hpop, hp1a, hG2, hsmall]
      · exact netOK_of_pure hy hokA
    · exact netOK_of_pure_self hy
  · exact netOK_of_pure_self hy

private theorem growth_sendChal1 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simSendChal1Word c κ C mId j s))) :
    NetOK c κ s y := by
  dsimp only [simSendChal1Word] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    cases hc1 : s.p1.chal1.lookup (mId, j) with
    | some es =>
      simp only [hc1] at hy
      have h1 := length_lookup_bits_le s.p1.chal1 hc1
      have h2 := length_encHComMulSimWordState s
      have h3 := length_encMulP1SimWord s.p1
      exact netOK_of_chalSome hy (by omega) (Nat.le_add_right _ _)
    | none =>
      simp only [hc1] at hy
      rcases mem_low_ite hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨es, hes, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
        have hesL := length_uniformBits_of_mem_low hes
        refine netOK_of_chalSome hret (by omega) ?_
        have hmL := length_lt_c_le_slotBits (κ := κ) hm
        have hjL := length_rep_le_slotBits hm hj
        have hG0 := (netGrowth_ge_lin c κ).2.2
        have hKL : mulCheckReps κ ≤ mulOTLen κ := by
          unfold mulOTLen
          omega
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP1SimWord, length_encMulP1SimWord]
        enc_len [encList_cons, hmL, hjL, hesL, hG0, hKL]
      · exact netOK_of_chalNone hy
  · exact netOK_of_chalNone hy

private theorem growth_verifyChal1 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simVerifyChal1Word c κ C mId j s))) :
    NetOK c κ s y := by
  dsimp only [simVerifyChal1Word] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    have hmL := length_lt_c_le_slotBits (κ := κ) hm
    have hjL := length_rep_le_slotBits hm hj
    have hG0 := (netGrowth_ge_lin c κ).2.2
    cases h1 : s.p1.choice.lookup (mId, j) <;> cases h2 : s.p1.recvV.lookup (mId, j) <;>
      cases h3 : s.p1.chal1.lookup (mId, j) <;> simp only [h1, h2, h3] at hy
    case some.some.some ch vs es =>
      cases hco : check1Outcome c κ C mId j ch vs es s.hcom with
      | waiting =>
        simp only [hco] at hy
        exact netOK_of_pure_self hy
      | opened _ =>
        simp only [hco] at hy
        refine netOK_of_pure hy ?_
        have hb := length_bool true
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP1SimWord, length_encMulP1SimWord]
        enc_len [encList_cons, hmL, hjL, hG0, hb]
      | aborted =>
        simp only [hco] at hy
        refine netOK_of_bind_pure hy ?_
        have hb := length_bool false
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP1SimWord, length_encMulP1SimWord]
        enc_len [encList_cons, hmL, hjL, hG0, hb]
    all_goals exact netOK_of_pure_self hy
  · exact netOK_of_pure_self hy

private theorem growth_respondChal2 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simRespondChal2Word c κ C mId j es s))) :
    NetOK c κ s y := by
  dsimp only [simRespondChal2Word] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    have hj : j < mulCheckReps κ := by simp_all
    have hmL := length_lt_c_le_slotBits (κ := κ) hm
    have hjL := length_rep_le_slotBits hm hj
    have hG := (netGrowth_ge_lin c κ).1
    have hG0 := (netGrowth_ge_lin c κ).2.2
    have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
    cases h1 : s.p1.choice.lookup (mId, j) <;> cases h2 : s.p1.recvV.lookup (mId, j) <;>
      simp only [h1, h2] at hy
    case some.some ch vs =>
      cases hco : (check2Outcome c κ C mId j ch vs es s.hcom).1 with
      | waiting =>
        simp only [hco] at hy
        exact netOK_of_pure_self hy
      | opened _ =>
        simp only [hco] at hy
        refine netOK_of_pure hy ?_
        have hhc := length_check2Outcome_le C ch vs es hm hj s.hcom
        have hb := length_bool true
        have hB : slen { s with
            p1 := { s.p1 with check2Ok := ((mId, j), true) :: s.p1.check2Ok }
            hcom := (check2Outcome c κ C mId j ch vs es s.hcom).2 } ≤
            slen s + 48 * slotBits c κ + 40 + mulCheckReps κ * (192 * slotBits c κ + 448) := by
          rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
            length_encMulP1SimWord, length_encMulP1SimWord]
          enc_len [encList_cons, hmL, hjL, hb, hhc]
        exact hB.trans (by nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)])
      | aborted =>
        simp only [hco] at hy
        refine netOK_of_bind_pure hy ?_
        have hb := length_bool false
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP1SimWord, length_encMulP1SimWord]
        enc_len [encList_cons, hmL, hjL, hG0, hb]
    all_goals exact netOK_of_pure_self hy
  · exact netOK_of_pure_self hy

private theorem growth_openE (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simOpenEWord c κ C mId s))) :
    NetOK c κ s y := by
  dsimp only [simOpenEWord] at hy
  split_ifs at hy with hg
  · have hm : mId < c := by simp_all
    cases hr : reqGet c s.p1.req mId with
    | none =>
      simp only [hr] at hy
      exact netOK_of_pure_self hy
    | some sp =>
      simp only [hr] at hy
      obtain ⟨_, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      split_ifs at h1
      · obtain ⟨e, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
        refine netOK_of_pure hret ?_
        have hmL := length_lt_c_le_slotBits (κ := κ) hm
        have hE := (length_linBeaver_le (κ := κ) hm
          (mulSpec_bounds (reqGet_inBounds hr)).2.1 false).2.1
        have hhc := length_hcomSetOpened_le s.hcom 1 (linE c κ mId sp.idB) e
        have hb := length_bool e
        have hG := (netGrowth_ge_lin c κ).1
        have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
        have hB : slen { s with
            p1 := { s.p1 with beaverE := (mId, e) :: s.p1.beaverE }
            hcom := hcomSetOpened s.hcom 1 (linE c κ mId sp.idB) e } ≤
            slen s + 16 * slotBits c κ + 64 +
              32 * ((mulCheckReps κ + 1) * (2 * slotBits c κ + 1)) := by
          rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
            length_encMulP1SimWord, length_encMulP1SimWord]
          enc_len [encList_cons, hmL, hE, hhc, hb]
        exact hB.trans (by nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)])
      · exact netOK_of_pure_self h1
  · exact netOK_of_pure_self hy

private theorem growth_commitV (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simCommitVWord c κ C mId s))) :
    NetOK c κ s y := by
  dsimp only [simCommitVWord] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    cases hr : reqGet c s.p1.req mId <;> cases he : s.p1.beaverE.lookup mId <;>
      simp only [hr, he] at hy
    case some.some sp e =>
      obtain ⟨_, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      rcases mem_low_ite h1 with ⟨-, h1⟩ | ⟨-, h1⟩
      · cases hco : classifyOpen (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
        | waiting =>
          simp only [hco] at h1
          exact netOK_of_pure_self h1
        | aborted =>
          simp only [hco] at h1
          exact netOK_of_bind_pure h1 (slen_p1_abort_le s hm)
        | opened d =>
          simp only [hco] at h1
          have hok : slen { s with
              p1 := { s.p1 with beaverV := (mId, false) :: s.p1.beaverV }
              hcom := hcomSetOpened s.hcom 1 (linCheckV c κ mId sp.idV d) false } ≤
              slen s + netGrowth c κ := by
            obtain ⟨-, -, -, hV0⟩ := mulSpec_bounds (reqGet_inBounds hr)
            obtain ⟨-, -, -, hV⟩ := length_linBeaver_le (κ := κ) hm hV0 d
            have hmL := length_lt_c_le_slotBits (κ := κ) hm
            have hhc := length_hcomSetOpened_le s.hcom 1 (linCheckV c κ mId sp.idV d) false
            have hb := length_bool false
            have hG := (netGrowth_ge_lin c κ).1
            have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
            have hB : slen { s with
                p1 := { s.p1 with beaverV := (mId, false) :: s.p1.beaverV }
                hcom := hcomSetOpened s.hcom 1 (linCheckV c κ mId sp.idV d) false } ≤
                slen s + 16 * slotBits c κ + 64 +
                  32 * ((2 * mulCheckReps κ + 1) * (2 * slotBits c κ + 1)) := by
              rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
                length_encMulP1SimWord, length_encMulP1SimWord]
              enc_len [encList_cons, hmL, hV, hhc, hb]
            exact hB.trans (by nlinarith only [hG, hK, Nat.zero_le (slotBits c κ)])
          rcases mem_low_ite h1 with ⟨-, h1⟩ | ⟨-, h1⟩
          · obtain ⟨-, -, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
            obtain ⟨-, -, h3⟩ := WordInterface.mem_lowerWith_bind_iff.mp h2
            exact netOK_of_bind_pure h3 hok
          · obtain ⟨-, -, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
            exact netOK_of_bind_pure h2 hok
      · exact netOK_of_pure_self h1
    all_goals exact netOK_of_pure_self hy
  · exact netOK_of_pure_self hy

private theorem growth_finish1 (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simFinish1Word c κ C mId s))) :
    NetOK c κ s y := by
  dsimp only [simFinish1Word] at hy
  rcases mem_low_ite hy with ⟨hg, hy⟩ | ⟨-, hy⟩
  · have hm : mId < c := by simp_all
    cases hr : reqGet c s.p1.req mId <;> cases he : s.p1.beaverE.lookup mId <;>
      cases hv : s.p1.beaverV.lookup mId <;> simp only [hr, he, hv] at hy
    case some.some.some sp e vSim =>
      cases hfp : finish1Poll
          (classifyOpen (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1)
          (classifyOpen (s.hcom.stepInput 1 (.queryOpen (linCheckU c κ mId sp.idU e))).1) e with
      | waiting =>
        simp only [hfp] at hy
        exact netOK_of_pure_self hy
      | aborted =>
        simp only [hfp] at hy
        exact netOK_of_bind_pure hy (slen_p1_abort_le s hm)
      | opened _ =>
        simp only [hfp] at hy
        refine netOK_of_bind_pure hy ?_
        have hmL := length_lt_c_le_slotBits (κ := κ) hm
        have hb := length_bool vSim
        have hG0 := (netGrowth_ge_lin c κ).2.2
        rw [length_encHComMulSimWordState, length_encHComMulSimWordState,
          length_encMulP1SimWord, length_encMulP1SimWord]
        enc_len [encList_cons, hmL, hb, hG0]
    all_goals exact netOK_of_pure_self hy
  · exact netOK_of_pure_self hy

private theorem growth_abortParty (c κ lim : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (p : Fin 2)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simAbortPartyWord c C mId p s))) :
    NetOK c κ s y := by
  dsimp only [simAbortPartyWord] at hy
  split_ifs at hy with hp hg hg
  · exact netOK_of_bind_pure hy (slen_p0_abort_le s (by simp_all))
  · exact netOK_of_pure_self hy
  · exact netOK_of_bind_pure hy (slen_p1_abort_le s (by simp_all))
  · exact netOK_of_pure_self hy

private theorem growth_simNetWord (c κ lim : ℕ) (C : Finset (Fin 2)) (nq : MulNetQ)
    (s : HComMulSimWordState) {y}
    (hy : y ∈ OracleComp.support (low lim (simNetWord c κ C nq s))) :
    NetOK c κ s y := by
  cases nq with
  | initR m => exact growth_initR c κ lim C m s hy
  | startOT0 m j => exact netOK_of_pure hy (growth_startOT0 c κ C m j s)
  | startOT1 m j => exact growth_startOT1 c κ lim C m j s hy
  | commitOT1 m j => exact growth_commitOT1 c κ lim C m j s hy
  | check0Com m j => exact growth_check0Com c κ lim C m j s hy
  | sendChal1 m j => exact growth_sendChal1 c κ lim C m j s hy
  | respondChal1 m j es => exact growth_respondChal1 c κ lim C m j es s hy
  | verifyChal1 m j => exact growth_verifyChal1 c κ lim C m j s hy
  | sendChal2 m j => exact growth_sendChal2 c κ lim C m j s hy
  | respondChal2 m j es => exact growth_respondChal2 c κ lim C m j es s hy
  | verifyChal2 m j => exact growth_verifyChal2 c κ lim C m j s hy
  | openD m => exact growth_openD c κ lim C m s hy
  | openE m => exact growth_openE c κ lim C m s hy
  | commitU m => exact growth_commitU c κ lim C m s hy
  | commitV m => exact growth_commitV c κ lim C m s hy
  | finish0 m => exact growth_finish0 c κ lim C m s hy
  | finish1 m => exact growth_finish1 c κ lim C m s hy
  | abortParty m p => exact growth_abortParty c κ lim C m p s hy

/-- Single-activation reply and steady (reply-bound-independent) state-growth bounds for
`simHandleWord`. -/
theorem growth_simHandleWord (cap : ℕ → ℕ) (p : PPTParam 2)
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulIdealNetPort)
      p.replyBound (simHandleWord cap p.secParam p.corrupted q s))) :
    (hcomMulRealNetPort.reply y.1).length ≤
        slen s + 64 * (hcomMulRealNetPort.query q).length + R +
          netGrowth (cap p.secParam) p.secParam ∧
      slen y.2 ≤ slen s + 64 * (hcomMulRealNetPort.query q).length +
        netGrowth (cap p.secParam) p.secParam := by
  have hG0 := (netGrowth_ge_lin (cap p.secParam) p.secParam).2.2
  have hKL : mulCheckReps p.secParam ≤ mulOTLen p.secParam := by
    unfold mulOTLen
    omega
  match q, hy with
  | .inl _, hy =>
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    have h0 : (hcomMulRealNetPort.reply (.inl none)).length = 1 := rfl
    dsimp only
    exact ⟨by omega, by omega⟩
  | .inr (.outer nq), hy =>
    obtain ⟨⟨r, s'⟩, hz, rfl⟩ := exists_of_mem_low_map hy
    obtain ⟨hr, hs⟩ := growth_simNetWord (cap p.secParam) p.secParam p.replyBound p.corrupted
      nq s hz
    dsimp only at hr hs ⊢
    rw [length_realReply_outer]
    exact ⟨by omega, by omega⟩
  | .inr (.sub 0 subQ), hy =>
    obtain ⟨⟨r, s'⟩, hz, rfl⟩ := exists_of_mem_low_map hy
    have hq := length_realQuery_sub_ge 0 subQ
    have hrep := length_realReply_sub_le 0 r
    rcases subQ with ⟨i, x⟩ | bq
    · have hq0 : (hcomAndPartyPort.query (i, x)).length ≤
          ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length := by
        change _ ≤ (false :: hcomAndPartyPort.query (i, x)).length
        simp
      obtain ⟨hr, hs⟩ := growth_sub0Party (cap p.secParam) p.replyBound p.corrupted i x s hR hz
      dsimp only at hr hs ⊢
      exact ⟨by omega, by omega⟩
    · have hq0 : (hcomAndBackPort.query bq).length ≤
          ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length := by
        change _ ≤ (true :: hcomAndBackPort.query bq).length
        simp
      obtain ⟨hr, hs⟩ := growth_sub0Back (cap p.secParam) p.replyBound p.corrupted bq s hR hz
      dsimp only at hr hs ⊢
      exact ⟨by omega, by omega⟩
  | .inr (.sub 1 subQ), hy =>
    obtain ⟨⟨r, s'⟩, hz, rfl⟩ := exists_of_mem_low_map hy
    have hq := length_realQuery_sub_ge 1 subQ
    have hrep := length_realReply_sub_le 1 r
    have h1 : ((hcomMulSubRoutedNetPort 1).reply r).length ≤ mulOTLen p.secParam + 20 ∧
        slen s' ≤ slen s + 24 * ((hcomMulSubRoutedNetPort 1).query subQ).length +
          24 * mulOTLen p.secParam + 24 := by
      rcases subQ with ⟨i, req⟩ | bq
      · exact growth_sub1Party (cap p.secParam) p.secParam p.replyBound p.corrupted i req s hz
      · exact growth_sub1Back (cap p.secParam) p.secParam p.replyBound p.corrupted bq s hz
    dsimp only
    exact ⟨by omega, by omega⟩

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
