/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerEncoding
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Native local computation of the uniform raw controller

All counters and arithmetic parameters are binary and runtime values. The bank updates use the
streamed checked native operations. Gate points use cyclic bank slices, so zero register width
never materializes a list of fan-in-many empty registers. The executable padding guard rejects
malformed storage before requesting data or transforming the bank.

## Main results

* `need_inSpace`: construct one request in native linear space.
* `step_inSpace`: apply one returned reply and retain the runtime parameter header.
* `halted_inSpace`: test completion or reject malformed storage.
* `point_getD`, `length_point`: the cyclic slices contain exactly the designated child registers.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.RawController

open Turing MultiTapeTM ComputableInSpace Reader

/-- An external node or gate-vector reply. -/
abbrev encReply : Reply ↪ List Bool := encProd encNat (encList encNat)

/-- Request tag, path, child-register point and first output chunk. -/
abbrev encNeed : Need ↪ List Bool :=
  encProd encNat (encProd (encList encNat) (encProd (encList encNat) encNat))

/-- Runtime parameters and state, together with one returned reply. -/
abbrev encStepArgs : ((Params × State) × Reply) ↪ List Bool :=
  encProd encFullState encReply

/-- The bank point is computed with binary slicing counters and linear retained output. -/
theorem point_inSpace :
    ComputableInSpace (fun q : (ℕ × ℕ × ℕ) × List ℕ =>
      point q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd encNat3 (encList encNat)) (encList encNat)
      (fun q => (encProd encNat3 (encList encNat) q).length) := by
  have hdrop := budget_comp_linear (listDrop encNat)
    (by space : ComputableInSpace (fun q : (ℕ × ℕ × ℕ) × List ℕ =>
      (q.2, (q.1.2.2 % (q.1.1 + 1) + 1) * q.1.2.1))
      (encProd encNat3 (encList encNat)) (encProd (encList encNat) encNat) _)
  have htake := budget_comp_linear (listTake encNat)
    (by space : ComputableInSpace (fun q : (ℕ × ℕ × ℕ) × List ℕ =>
      (q.2, q.1.2.2 % (q.1.1 + 1) * q.1.2.1))
      (encProd encNat3 (encList encNat)) (encProd (encList encNat) encNat) _)
  exact (budget_comp_linear (of_inO (ComputableInDegree.listAppend encNat).inO_one)
    (budget_prod hdrop htake)).of_enc_eq fun _ => rfl

private theorem path_encoding_le (st : List Frame) :
    (encList encNat (path st)).length ≤ (encList encFrame st).length := by
  induction st with
  | nil => simp [path]
  | cons fr st ih =>
    have hc : (encNat fr.2.1).length ≤ (encFrame fr).length := by
      enc_len [encFrame]
    have hp : path (fr :: st) = path st ++ [fr.2.1] := by simp [path]
    rw [hp, encList_append, List.length_append]
    enc_len [encList_cons, encList_nil, List.append_nil] at ih ⊢

private theorem path_inSpace :
    ComputableInSpace path (encList encFrame) (encList encNat)
      (fun st => (encList encFrame st).length) := by
  have hid : ComputableInSpace (fun st : List Frame => st) (encList encFrame) (encList encFrame)
      (fun st => (encList encFrame st).length) := of_inO ComputableInDegree.id'.inO_one
  have hinit : ComputableInSpace (fun _ : List Frame => ([] : List ℕ))
      (encList encFrame) (encList encNat) (fun st => (encList encFrame st).length) :=
    budget_const []
  have hstep : ComputableInSpace (fun q : List ℕ × Frame => q.2.2.1 :: q.1)
      (encProd (encList encNat) encFrame) (encList encNat)
      (fun q => (encProd (encList encNat) encFrame q).length) := by
    have hfr := snd (encList encNat) encFrame
    exact budget_cons (fst' (snd' hfr)) (fst (encList encNat) encFrame)
  have hstate (st : List Frame) (i : ℕ) (_hi : i ≤ st.length) :
      (encList encNat ((st.take i).foldl (fun acc fr => fr.2.1 :: acc) [])).length ≤
        (encList encFrame st).length := by
    have hpath := path_encoding_le (st.take i)
    simp only [List.foldl_flip_cons_eq_append, List.append_nil,
      ← List.map_reverse] at ⊢
    exact hpath.trans (length_encList_take_le encFrame st i)
  have hspace (st : List Frame) (i : ℕ) (hi : i < st.length) :
      (encProd (encList encNat) encFrame
        ((st.take i).foldl (fun acc fr => fr.2.1 :: acc) [], st[i])).length ≤
          4 * ((encList encFrame st).length + 1) := by
    have hf := length_le_encList_of_mem encFrame (List.getElem_mem hi)
    have hs := hstate st i hi.le
    enc_len [encFrame] at hf hs ⊢
  have hfold := ComputableInSpace.foldl hid hinit hstep hspace hstate
  refine hfold.weaken (.of_le_linear 8 8 fun _ => by omega) |>.of_enc_eq ?_
  intro st
  simp [List.foldl_flip_cons_eq_append, path, List.map_reverse]

/-- The executable shape and padding guard has a uniform native certificate. -/
theorem validBank_inSpace :
    ComputableInSpace (fun q : Params × State => validBank q.1.1 q.1.2.1 q.1.2.2 q.2.1)
      encFullState encBool (fun q => (encFullState q).length) := by
  have := budget_comp_linear bankPadding_inSpace
    (by space : ComputableInSpace (fun q : Params × State => (q.1.1, q.2.1))
      encFullState (encProd encNat (encList encNat)) _)
  space [validBank]

private theorem needCore_inSpace :
    ComputableInSpace (fun q : Params × State => needCore q.1.2.1 q.1.2.2 q.2)
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length) := by
  have := path_inSpace
  have := budget_comp_linear point_inSpace
    (by space : ComputableInSpace (fun q : Params × State =>
      ((q.1.2.1, q.1.2.2, (q.2.2.1.headD (0, 0, false, 0, 0)).2.2.2.2), q.2.1))
      encFullState (encProd encNat3 (encList encNat)) _)
  refine (?_ : ComputableInSpace (fun q : Params × State =>
    if q.2.2.2.isSome then some (0, path q.2.2.1, [], 0)
    else if q.2.2.1.isEmpty then none
    else if (q.2.2.1.headD (0, 0, false, 0, 0)).2.2.1 ||
        decide ((q.2.2.1.headD (0, 0, false, 0, 0)).2.1 + 1 < q.1.2.1) then none
    else some (1, path q.2.2.1.tail,
      point q.1.2.1 q.1.2.2 (q.2.2.1.headD (0, 0, false, 0, 0)).2.2.2.2 q.2.1, 0))
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length)).of_enc_eq ?_
  · space
  · rintro ⟨⟨p, d, r⟩, bank, _ | ⟨fr, st⟩, _ | ct⟩ <;> rfl

/-- Requests have a native certificate linear in the actual encoded runtime state. -/
theorem need_inSpace :
    ComputableInSpace (fun q : Params × State => need q.1.1 q.1.2.1 q.1.2.2 q.2)
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length) :=
  (budget_ite validBank_inSpace needCore_inSpace
    (budget_const none)).of_enc_eq fun _ => rfl

attribute [local fun_prop] checkedScaleBank_inSpace checkedAddBank_inSpace checkedSubBank_inSpace
  unitInv_inSpace

private def checkedBeginRound (p d r round c t : ℕ) (bank : List ℕ)
    (stack : List Frame) : State :=
  (checkedScaleBank ⟨⟨p, r, reg d t 0, round + 1⟩, bank⟩,
    (round, 0, false, c, t) :: stack, some (1, reg d t 0))

@[local fun_prop]
private theorem beginRound_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r round c t : α → ℕ} {bank : α → List ℕ} {stack : α → List Frame}
    (hp : ComputableInSpace p encIn encNat S) (hd : ComputableInSpace d encIn encNat S)
    (hr : ComputableInSpace r encIn encNat S) (hi : ComputableInSpace round encIn encNat S)
    (hc : ComputableInSpace c encIn encNat S) (ht : ComputableInSpace t encIn encNat S)
    (hb : ComputableInSpace bank encIn (encList encNat) S)
    (hs : ComputableInSpace stack encIn (encList encFrame) S) :
    ComputableInSpace (fun a => checkedBeginRound (p a) (d a) (r a) (round a) (c a) (t a)
      (bank a) (stack a)) encIn encState S := by
  space [checkedBeginRound, reg]

private def checkedCall (p d r : ℕ) (reply : Reply) (bank : List ℕ) (stack : List Frame)
    (ct : ℕ × ℕ) : State :=
  if reply.1 = 1 then (checkedAddBank ⟨⟨p, r, ct.2, ct.1⟩, reply.2, bank⟩, stack, none)
  else if reply.1 = 2 then
    if p - 1 = 0 then (bank, stack, none) else checkedBeginRound p d r 0 ct.1 ct.2 bank stack
  else (bank, stack, none)

private theorem call_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r c t tag : α → ℕ} {bank values : α → List ℕ} {stack : α → List Frame}
    (hp : ComputableInSpace p encIn encNat S) (hd : ComputableInSpace d encIn encNat S)
    (hr : ComputableInSpace r encIn encNat S) (hc : ComputableInSpace c encIn encNat S)
    (ht : ComputableInSpace t encIn encNat S) (htag : ComputableInSpace tag encIn encNat S)
    (hb : ComputableInSpace bank encIn (encList encNat) S)
    (hv : ComputableInSpace values encIn (encList encNat) S)
    (hs : ComputableInSpace stack encIn (encList encFrame) S) :
    ComputableInSpace (fun a => checkedCall (p a) (d a) (r a) (tag a, values a)
      (bank a) (stack a) (c a, t a)) encIn encState S := by
  space [checkedCall]

private def checkedReturn (p d r : ℕ) (reply : Reply) (bank : List ℕ) (fr : Frame)
    (st : List Frame) : State :=
  if fr.2.2.1 then
    let scaled := checkedScaleBank ⟨⟨p, r, reg d fr.2.2.2.2 fr.2.1,
      unitInv p fr.1⟩, bank⟩
    if fr.2.1 + 1 < d then
      (scaled, (fr.1, fr.2.1 + 1, true, fr.2.2.2.1, fr.2.2.2.2) :: st,
        some (p - 1, reg d fr.2.2.2.2 (fr.2.1 + 1)))
    else if fr.1 + 1 < p - 1 then
      checkedBeginRound p d r (fr.1 + 1) fr.2.2.2.1 fr.2.2.2.2 scaled st
    else (scaled, st, none)
  else
    if fr.2.1 + 1 < d then
      (checkedScaleBank ⟨⟨p, r, reg d fr.2.2.2.2 (fr.2.1 + 1), fr.1 + 1⟩, bank⟩,
        (fr.1, fr.2.1 + 1, false, fr.2.2.2.1, fr.2.2.2.2) :: st,
        some (1, reg d fr.2.2.2.2 (fr.2.1 + 1)))
    else
      (checkedSubBank ⟨⟨p, r, fr.2.2.2.2, fr.2.2.2.1⟩, reply.2, bank⟩,
        (fr.1, 0, true, fr.2.2.2.1, fr.2.2.2.2) :: st,
        some (p - 1, reg d fr.2.2.2.2 0))

private theorem return_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r : α → ℕ} {bank values : α → List ℕ}
    {fr : α → Frame} {st : α → List Frame}
    (hp : ComputableInSpace p encIn encNat S) (hd : ComputableInSpace d encIn encNat S)
    (hr : ComputableInSpace r encIn encNat S)
    (hb : ComputableInSpace bank encIn (encList encNat) S)
    (hv : ComputableInSpace values encIn (encList encNat) S)
    (hf : ComputableInSpace fr encIn encFrame S)
    (hs : ComputableInSpace st encIn (encList encFrame) S) :
    ComputableInSpace (fun a => checkedReturn (p a) (d a) (r a) (0, values a)
      (bank a) (fr a) (st a)) encIn encState S := by
  space [checkedReturn, reg]

private def checkedStepCore (par : Params) (reply : Reply) (q : State) : State :=
  q.2.2.elim
    (if q.2.1.isEmpty then q else
      checkedReturn par.1 par.2.1 par.2.2 reply q.1
        (q.2.1.headD (0, 0, false, 0, 0)) q.2.1.tail)
    (fun ct => checkedCall par.1 par.2.1 par.2.2 reply q.1 q.2.1 ct)

private theorem checkedStepCore_inSpace :
    ComputableInSpace (fun a : (Params × State) × Reply => checkedStepCore a.1.1 a.2 a.1.2)
      encStepArgs encState (fun a => (encStepArgs a).length) := by
  have hret := return_budget
    (encIn := encStepArgs) (S := fun a => (encStepArgs a).length)
    (p := fun a => a.1.1.1) (d := fun a => a.1.1.2.1) (r := fun a => a.1.1.2.2)
    (bank := fun a => a.1.2.1) (values := fun a => a.2.2)
    (fr := fun a => a.1.2.2.1.headD (0, 0, false, 0, 0)) (st := fun a => a.1.2.2.1.tail)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space)
  have hstop : ComputableInSpace (fun a : (Params × State) × Reply =>
      if a.1.2.2.1.isEmpty then a.1.2
      else checkedReturn a.1.1.1 a.1.1.2.1 a.1.1.2.2 (0, a.2.2) a.1.2.1
        (a.1.2.2.1.headD (0, 0, false, 0, 0)) a.1.2.2.1.tail)
      encStepArgs encState (fun a => (encStepArgs a).length) := by space
  have hcall := call_budget
    (encIn := encProd encStepArgs (encProd encNat encNat))
    (S := fun a => (encProd encStepArgs (encProd encNat encNat) a).length)
    (p := fun a => a.1.1.1.1) (d := fun a => a.1.1.1.2.1) (r := fun a => a.1.1.1.2.2)
    (c := fun a => a.2.1) (t := fun a => a.2.2) (tag := fun a => a.1.2.1)
    (bank := fun a => a.1.1.2.1) (values := fun a => a.1.2.2) (stack := fun a => a.1.1.2.2.1)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space) (by space)
    (by space)
  have harg : ComputableInSpace (fun a : (Params × State) × Reply => (a, a.1.2.2.2))
      encStepArgs (encProd encStepArgs (encSilentOption (encProd encNat encNat)))
      (fun a => (encStepArgs a).length) :=
    budget_prod (budget_id (.refl _)) (snd' (snd' (snd' (fst encFullState encReply))))
  refine (budget_comp_linear (optionElimSnd hstop hcall) harg).of_enc_eq ?_
  intro a
  cases hm : a.1.2.2.2 with
  | none => simp [checkedStepCore, hm, checkedReturn]
  | some ct => simp [checkedStepCore, hm]

private theorem checkedBeginRound_eq (p d r round c t : ℕ) (bank : List ℕ)
    (st : List Frame) (hbank : validBank p d r bank = true) :
    checkedBeginRound p d r round c t bank st = beginRound p d r round c t bank st := by
  rw [checkedBeginRound, checkedScaleBank_eq p d r _ _ bank hbank]
  rfl

private theorem checkedStepCore_eq (p d r : ℕ) (reply : Reply) (q : State)
    (hbank : validBank p d r q.1 = true) : checkedStepCore (p, d, r) reply q =
      stepCore p d r reply q := by
  rcases q with ⟨bank, stack, mode⟩
  rcases mode with _ | ⟨c, t⟩
  · rcases stack with _ | ⟨⟨round, child, undo, c, t⟩, st⟩
    · rfl
    · simp only [checkedStepCore, Option.elim_none, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, checkedReturn, stepCore]
      cases undo
      · by_cases hj : child + 1 < d <;>
          simp [hj, checkedScaleBank_eq p d r _ _ bank hbank,
            checkedSubBank_eq p d r _ _ _ bank hbank]
      · rw [checkedScaleBank_eq p d r _ _ bank hbank]
        have hscaled := validBank_scaleBank p d r (reg d t child) (unitInv p round) bank hbank
        by_cases hj : child + 1 < d <;> by_cases hi : round + 1 < p - 1 <;>
          simp [hj, hi, checkedBeginRound_eq p d r _ _ _ _ st hscaled]
  · simp only [checkedStepCore, Option.elim_some, checkedCall, stepCore]
    split_ifs <;>
      simp [checkedAddBank_eq p d r _ _ _ bank hbank,
        checkedBeginRound_eq p d r _ _ _ bank stack hbank]

/-- One returned reply advances the actual raw controller in native linear work space. -/
theorem stepState_inSpace :
    ComputableInSpace (fun a : (Params × State) × Reply =>
      step a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.2 a.1.2)
      encStepArgs encState (fun a => (encStepArgs a).length) := by
  have hfull := fst encFullState encReply
  have hq := snd' hfull
  have hguard := budget_comp_linear validBank_inSpace hfull
  refine (budget_ite hguard checkedStepCore_inSpace hq).of_enc_eq ?_
  rintro ⟨⟨⟨p, d, r⟩, q⟩, reply⟩
  by_cases h : validBank p d r q.1 = true <;> simp [step, h, checkedStepCore_eq]

/-- The runtime parameter header is retained beside the updated raw state. -/
theorem step_inSpace :
    ComputableInSpace (fun a : (Params × State) × Reply =>
      (a.1.1, step a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.2 a.1.2))
      encStepArgs encFullState (fun a => (encStepArgs a).length) :=
  budget_prod (fst' (fst encFullState encReply)) stepState_inSpace

/-- The caller halts at an empty-stack return, and rejects malformed storage immediately. -/
theorem halted_inSpace :
    ComputableInSpace (fun q : Params × State =>
      !validBank q.1.1 q.1.2.1 q.1.2.2 q.2.1 || (q.2.2.2.isNone && q.2.2.1.isEmpty))
      encFullState encBool (fun q => (encFullState q).length) := by
  have := validBank_inSpace
  space

/-- A valid bank request retains exactly the child registers and omits the target. -/
theorem length_point {d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) : (point d r t bank).length = d * r := by
  simp only [point, Nat.mod_eq_of_lt t.isLt, List.length_append, List.length_drop,
    List.length_take, hlen]
  rw [Nat.min_eq_left (Nat.mul_le_mul_right r t.isLt.le), ← Nat.sub_mul, ← Nat.add_mul]
  exact congrArg (· * r) (by omega)

/-- Every coordinate of a cyclic bank slice is the existing child's designated register. -/
theorem point_getD {d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) (j : Fin d) (i : Fin r) :
    (point d r t bank).getD (index r j i) 0 =
      bank.getD (index r (reg d t j) i) 0 := by
  have htail : (bank.drop ((t.val + 1) * r)).length = (d - t.val) * r := by
    rw [List.length_drop, hlen, ← Nat.sub_mul]
    exact congrArg (· * r) (by omega)
  rw [point, Nat.mod_eq_of_lt t.isLt]
  by_cases hj : j.val < d - t.val
  · have hpos : index r j i < (bank.drop ((t.val + 1) * r)).length := by
      rw [htail]
      calc
        index r j i < (j.val + 1) * r := by unfold index; nlinarith [i.isLt]
        _ ≤ (d - t.val) * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj)
    have hreg : reg d t j = t.val + (j.val + 1) := Nat.mod_eq_of_lt (by omega)
    have hindex : (t.val + 1) * r + index r j i = index r (reg d t j) i := by
      unfold index
      rw [hreg]; ring
    rw [List.getD_append _ _ 0 _ hpos]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, hindex]
  · have hjsmall : j.val - (d - t.val) < t.val := by omega
    have hpos : index r (j.val - (d - t.val)) i < t.val * r := by
      calc
        index r (j.val - (d - t.val)) i < (j.val - (d - t.val) + 1) * r := by
          unfold index
          nlinarith [i.isLt]
        _ ≤ t.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjsmall)
    have hindex : index r j i = (d - t.val) * r + index r (j.val - (d - t.val)) i := by
      have hsplit : j.val = (d - t.val) + (j.val - (d - t.val)) := by omega
      calc
        index r j i = i.val + r * ((d - t.val) + (j.val - (d - t.val))) := by rw [← hsplit]; rfl
        _ = _ := by unfold index; ring
    have hright : (bank.drop ((t.val + 1) * r)).length ≤ index r j i := by
      rw [htail, hindex]; omega
    have hreg : reg d t j = j.val - (d - t.val) := by
      have hsum : t.val + (j.val + 1) = (d + 1) + (j.val - (d - t.val)) := by omega
      rw [reg, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [List.getD_append_right _ _ 0 _ hright, htail, hindex, Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpos, hreg]

/-- The requested raw point has exactly the field coordinates consumed by the existing gate
extension. Modulus-offset padding contributes zero in the field. -/
theorem point_toRegs {p d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) (j : Fin d) (i : Fin r) :
    ((point d r t bank).getD (index r j i) 0 : ZMod p) =
      toRegs p d r bank (Ary.reg t j) i := by
  rw [point_getD bank hlen, reg_eq]
  rfl

end Cslib.TreeEval.Ary.Packed.RawController
