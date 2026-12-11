/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Computability.PolyTime.GreedySlotScore.ClearedScore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Schedule encodings, polynomial-time scoring, and streaming single-slot selection

Structured records, bit-length bounds, polynomial-time evaluation of `clearedJointScore`, and the
streaming `IndexFold.run` candidate selector `streamBestSlotLabel` for
`CslibFrontier.Computability.PolyTime.GreedySlotScore`:

* `encPartialWord`, `PartialSchedules` (`encPartialSchedules`), `ScoreDims` (`encScoreDims`),
  `LabelBounds` (`encLabelBounds`), `ScoreParams` (`encScoreParams`): structured records and
  machine encodings, together with `length_encEdges_le_of_lt` and `length_encPartialSchedules_le`.
* `computableInPolyTime_clearedJointScore`: polynomial-time evaluation of `clearedJointScore`.
* `updateSlotSchedules`, `readSlotSchedule`, `SlotSelectAcc`, `selectSlotStep`,
  `streamBestSlotLabel`, `candidateSlotScore`: single-slot candidate streaming and exact bridges
  to `bestVariableLabel` and `bestFactorLabel`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §4.4, Lemma 4.5, pp. 30–32.
-/

public section

namespace Cslib.BalancedSchedules

open Finset Cslib.GenericRAM Turing.MultiTapeTM
open scoped BigOperators

/-! ### Section 1: Schedule encodings, bit-length bounds, and `clearedJointScore` certificate -/

@[local fun_prop]
private theorem computableInPolyTime_clearedPartialCollision {α γ : Type} [DecidableEq α]
    {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {cardL i j : γ → ℕ} {assigned : γ → List (Option α)}
    (hc : ComputableInPolyTime cardL encIn encNat)
    (ha : ComputableInPolyTime assigned encIn (encList (encSilentOption encA)))
    (hi : ComputableInPolyTime i encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime
      (fun g => clearedPartialCollision (cardL g) (assigned g) (i g) (j g)) encIn encNat := by
  have _ := ComputableInPolyTime.listGetD_binary (encA := encSilentOption encA) none ha hi
  have _ := ComputableInPolyTime.listGetD_binary (encA := encSilentOption encA) none ha hj
  refine (by polytime : ComputableInPolyTime (fun g =>
    if i g = j g then cardL g
    else if ((assigned g).getD (i g) none).isSome && ((assigned g).getD (j g) none).isSome then
      if (assigned g).getD (i g) none = (assigned g).getD (j g) none then cardL g else 0
    else 1) encIn encNat).of_enc_eq fun g => congrArg encNat ?_
  dsimp only [clearedPartialCollision]; by_cases hij : i g = j g
  · simp only [hij, ↓reduceIte]
  · simp only [hij, ↓reduceIte]
    rcases (assigned g).getD (i g) none with _ | x <;>
      rcases (assigned g).getD (j g) none with _ | y <;>
      first | rfl | simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq]

@[local fun_prop]
private theorem computableInPolyTime_binary_max1 {γ : Type} {encIn : γ ↪ List Bool} {x : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun g => max (x g) 1) encIn encNat := by
  refine (by polytime : ComputableInPolyTime
    (fun g => if x g = 0 then 1 else x g) encIn encNat).of_enc_eq fun g => congrArg encNat ?_
  rcases Nat.eq_zero_or_pos (x g) with h0 | hpos
  · simp only [h0, ↓reduceIte]; omega
  · simp only [hpos.ne', ↓reduceIte]; omega

/-- Encoding of an optional binary-digit schedule word: empty word for `none`, or a leading `true`
tag bit followed by `encList encNat` (the concatenation of framed binary digits) for `some`. -/
abbrev encPartialWord : Option (List ℕ) ↪ List Bool :=
  encSilentOption (encList encNat)

/-- Partial variable and factor schedule tables, with `none` at unassigned slots. -/
structure PartialSchedules where
  /-- Partial schedule table for variable slots. -/
  varSched : List (Option (List ℕ))
  /-- Partial schedule table for factor slots. -/
  facSched : List (Option (List ℕ))
  deriving DecidableEq

/-- Encoding of `PartialSchedules`: framed partial variable schedules, then partial factor
schedules, each entry encoded by `encPartialWord`. -/
enc_structure encPartialSchedules : PartialSchedules where
  varSched : (encList encPartialWord),
  facSched : (encList encPartialWord)

/-- Unary dimension parameters `(numVars, wordLen)` for `ScoreParams`. -/
structure ScoreDims where
  /-- Number of variable slots `n` (encoded in unary). -/
  numVars : ℕ
  /-- Schedule word length `Q` (encoded in unary). -/
  wordLen : ℕ
  deriving DecidableEq

/-- Encoding of `ScoreDims`: framed unary `numVars`, then unary `wordLen`. -/
enc_structure encScoreDims : ScoreDims where
  numVars : encUnary,
  wordLen : encUnary

/-- Binary label-space and degree-cap parameters `(alphabetSize, degreeCap)` shared by
`ScoreParams` and `ScheduleParams`. -/
structure LabelBounds where
  /-- Label alphabet size `r` (encoded in binary). -/
  alphabetSize : ℕ
  /-- Degree normalization cap `C` (encoded in binary). -/
  degreeCap : ℕ
  deriving DecidableEq

/-- Encoding of `LabelBounds`: framed binary `alphabetSize`, then binary `degreeCap`. -/
enc_structure encLabelBounds : LabelBounds where
  alphabetSize : encNat,
  degreeCap : encNat

/-- Scoring parameters `(numVars, wordLen, alphabetSize, degreeCap, edges)` for
`clearedJointScore` and `streamBestSlotLabel`. -/
structure ScoreParams extends ScoreDims, LabelBounds where
  /-- Variable-factor incidence list `(factor, variable)` (encoded in binary). -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq

/-- Encoding of `ScoreParams`: framed `encScoreDims` (`(numVars, wordLen)` in unary), framed
`encLabelBounds` (`(alphabetSize, degreeCap)` in binary), then binary incidence list `edges`. -/
enc_structure encScoreParams : ScoreParams where
  toScoreDims : encScoreDims,
  toLabelBounds : encLabelBounds,
  edges : (encList (encProd encNat encNat))

/-- Encoded bit-length bound for an incidence list `edges` with endpoints `< m` and `< n`. -/
theorem length_encEdges_le_of_lt {n m : ℕ} {edges : List (ℕ × ℕ)}
    (h : ∀ e ∈ edges, e.1 < m ∧ e.2 < n) :
    (encList (encProd encNat encNat) edges).length ≤
      edges.length * (6 * (encNat (n + m)).length + 3) := by
  rw [length_encList]
  have hle : ∀ x ∈ edges.map (fun e => 2 * (encProd encNat encNat e).length + 1),
      x ≤ 6 * (encNat (n + m)).length + 3 := by
    intro x hx; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; obtain ⟨hf, hv⟩ := h e he
    have h1 := length_encNat_mono (by omega : e.1 ≤ n + m)
    have h2 := length_encNat_mono (by omega : e.2 ≤ n + m)
    enc_len
  simpa only [List.length_map, smul_eq_mul] using
    List.sum_le_length_nsmul _ (6 * (encNat (n + m)).length + 3) hle

/-- Encoded bit-length bound for partial schedule tables `scheds` of lengths `n, m`
whose assigned words have length `Q` and digits `< max r 1`. -/
theorem length_encPartialSchedules_le {n m Q r : ℕ} {scheds : PartialSchedules}
    (h1 : scheds.varSched.length = n) (h2 : scheds.facSched.length = m)
    (hw1 : ∀ o ∈ scheds.varSched, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1)
    (hw2 : ∀ o ∈ scheds.facSched, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) :
    (encPartialSchedules scheds).length ≤
      2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1 := by
  have hlist {L : List (Option (List ℕ))} {N : ℕ} (hN : L.length = N)
      (hw : ∀ o ∈ L, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) :
      (encList encPartialWord L).length ≤
        N * (2 * Q * (2 * (encNat r).length + 1) + 3) := by
    rw [length_encList, ← hN]
    have hle : ∀ x ∈ L.map (fun o => 2 * (encPartialWord o).length + 1),
        x ≤ 2 * Q * (2 * (encNat r).length + 1) + 3 := by
      intro x hx; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx; cases o with
      | none => enc_len
      | some w =>
        obtain ⟨hlw, hmw⟩ := hw (some w) ho w rfl
        have hwl := length_encList_word_le hlw hmw
        enc_len [Nat.mul_assoc 2 Q]
    simpa only [List.length_map, smul_eq_mul] using
      List.sum_le_length_nsmul _ (2 * Q * (2 * (encNat r).length + 1) + 3) hle
  rw [encPartialSchedules_apply, encPartialSchedulesFields, length_encProd]
  have hb1 := hlist h1 hw1; have hb2 := hlist h2 hw2
  calc 2 * (encList encPartialWord scheds.varSched).length + 1 +
        (encList encPartialWord scheds.facSched).length
      ≤ 2 * (n * (2 * Q * (2 * (encNat r).length + 1) + 3)) + 1 +
          m * (2 * Q * (2 * (encNat r).length + 1) + 3) := by omega
    _ = (2 * n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1 := by ring
    _ ≤ 2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1

private theorem computableInPolyTime_coordProject :
    ComputableInPolyTime
      (fun q : List (Option (List ℕ)) × ℕ => q.1.map (Option.map fun w => w.getD q.2 0))
      (encProd (encList encPartialWord) encUnary)
      (encList (encSilentOption encNat)) := by
  have h : ComputableInPolyTime
      (fun q : List (Option (List ℕ)) × ℕ =>
        q.1.map fun o => o.elim none fun w => some (w.getD q.2 0))
      (encProd (encList encPartialWord) encUnary)
      (encList (encSilentOption encNat)) := by polytime
  exact h.of_enc_eq fun q => by
    congr 1; apply List.map_congr_left; intro o _; cases o <;> rfl

/-- `clearedJointScore` is computable in polynomial time in its encoded inputs. -/
@[fun_prop] theorem computableInPolyTime_clearedJointScore :
    ComputableInPolyTime
      (fun p : ScoreParams × PartialSchedules =>
        clearedJointScore p.1.numVars p.1.wordLen p.1.alphabetSize p.1.degreeCap p.1.edges
          p.2.varSched p.2.facSched)
      (encProd encScoreParams encPartialSchedules) encNat := by
  let eIn := encProd encScoreParams encPartialSchedules
  have hinc : ComputableInPolyTime (fun p : ScoreParams × PartialSchedules =>
      clearedIncidenceCollisions (p.1.alphabetSize ^ p.1.wordLen) p.1.edges p.2.varSched
        p.2.facSched) eIn encNat := by
    unfold clearedIncidenceCollisions
    exact ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput
      (by polytime [eIn])
      (ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput
        (by polytime [eIn]) (by polytime [eIn]))))
  have hgrp : ComputableInPolyTime (fun p : ScoreParams × PartialSchedules =>
      clearedGroupCollisions p.1.numVars p.1.wordLen p.1.alphabetSize p.2.varSched) eIn encNat := by
    unfold clearedGroupCollisions
    have _ := computableInPolyTime_coordProject.comp
      ((encPartialSchedules_varSched_polyTime
          (ComputableInPolyTime.fst eIn encUnary).snd').prod
        (ComputableInPolyTime.snd eIn encUnary))
    refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput
      (by polytime [eIn])
      (ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput
        (by polytime [eIn])
        (ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput
          (by polytime [eIn]) ?_)))))
    have _ : ComputableInPolyTime
        (fun ((_, v), _) => v : (((ScoreParams × PartialSchedules) × ℕ) × ℕ) × ℕ → ℕ)
        (encProd (encProd (encProd eIn encUnary) encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have _ : ComputableInPolyTime
        (fun (_, v') => v' : (((ScoreParams × PartialSchedules) × ℕ) × ℕ) × ℕ → ℕ)
        (encProd (encProd (encProd eIn encUnary) encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    polytime [eIn]
  have heLen : ComputableInPolyTime (fun p : ScoreParams × PartialSchedules => p.1.edges.length)
      eIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime [eIn])
  have hnBin : ComputableInPolyTime (fun p : ScoreParams × PartialSchedules => p.1.numVars)
      eIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime [eIn])
  have hQBin : ComputableInPolyTime (fun p : ScoreParams × PartialSchedules => p.1.wordLen)
      eIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime [eIn])
  have hterm {cond body : ScoreParams × PartialSchedules → ℕ}
      (hc : ComputableInPolyTime cond (encProd encScoreParams encPartialSchedules) encNat)
      (hb : ComputableInPolyTime body (encProd encScoreParams encPartialSchedules) encNat) :
      ComputableInPolyTime (fun p => if cond p = 0 then 0 else body p)
        (encProd encScoreParams encPartialSchedules) encNat :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hc (.const (encOut := encNat) 0)) (.const 0) hb
  unfold eIn at hinc hgrp heLen hnBin hQBin
  unfold clearedJointScore clearedIncidencePotential clearedGroupPotential
  exact ComputableInPolyTime.binary_add' (hterm (by polytime) (by polytime))
    (hterm (by polytime) (by polytime))

/-! ### Section 2: Streaming `IndexFold` slot selector and rational minimizer bridges -/

/-- Update a variable (`(false, v)`) or factor (`(true, f)`) slot in `scheds`. -/
@[expose] def updateSlotSchedules (slot : Bool × ℕ) (val : Option (List ℕ))
    (scheds : PartialSchedules) : PartialSchedules :=
  if slot.1 then ⟨scheds.varSched, scheds.facSched.set slot.2 val⟩
  else ⟨scheds.varSched.set slot.2 val, scheds.facSched⟩

@[simp] theorem updateSlotSchedules_false (v : ℕ) (val : Option (List ℕ))
    (scheds : PartialSchedules) :
    updateSlotSchedules (false, v) val scheds = ⟨scheds.varSched.set v val, scheds.facSched⟩ := rfl

@[simp] theorem updateSlotSchedules_true (f : ℕ) (val : Option (List ℕ))
    (scheds : PartialSchedules) :
    updateSlotSchedules (true, f) val scheds = ⟨scheds.varSched, scheds.facSched.set f val⟩ := rfl

/-- Read a variable (`(false, v)`) or factor (`(true, f)`) slot from `scheds`. -/
@[expose] def readSlotSchedule (slot : Bool × ℕ) (scheds : PartialSchedules) : Option (List ℕ) :=
  if slot.1 then scheds.facSched.getD slot.2 none else scheds.varSched.getD slot.2 none

@[simp] theorem readSlotSchedule_false_partialScheduleListOfFin {n m Q r : ℕ}
    (v : Fin n → Option (Fin Q → Fin r)) (f : Fin m → Option (Fin Q → Fin r)) (i : Fin n) :
    readSlotSchedule (false, i.val) ⟨partialScheduleListOfFin v, partialScheduleListOfFin f⟩ =
      (v i).map scheduleToWord := by
  simp only [readSlotSchedule, Bool.false_eq_true, ↓reduceIte, partialScheduleListOfFin,
    List.getD_ofFn]

@[simp] theorem readSlotSchedule_true_partialScheduleListOfFin {n m Q r : ℕ}
    (v : Fin n → Option (Fin Q → Fin r)) (f : Fin m → Option (Fin Q → Fin r)) (i : Fin m) :
    readSlotSchedule (true, i.val) ⟨partialScheduleListOfFin v, partialScheduleListOfFin f⟩ =
      (f i).map scheduleToWord := by
  simp only [readSlotSchedule, ↓reduceIte, partialScheduleListOfFin, List.getD_ofFn]

/-- Live accumulator for inner `IndexFold.run` candidate streaming over `j ∈ 0 .. r ^ Q - 1`. -/
structure SlotSelectAcc where
  /-- Fixed scoring parameters for the current slot selection. -/
  params : ScoreParams
  /-- Target slot `(isFactor, slotIdx)` being optimized. -/
  slot : Bool × ℕ
  /-- Current partial variable and factor schedules before updating `slot`. -/
  scheds : PartialSchedules
  /-- Best candidate `(word, score)` seen so far, or `none` before iteration `0`. -/
  best : Option (List ℕ × ℕ)
  deriving DecidableEq

/-- Inner `IndexFold.run` callback evaluating candidate `decodeLabelWord r Q j` under
`clearedJointScore` and retaining the first strict minimizer (`candScore < best.2`). -/
@[expose] def selectSlotStep (state : ℕ × SlotSelectAcc) : SlotSelectAcc :=
  let (j, acc) := state
  let p := acc.params
  let candWord := decodeLabelWord p.alphabetSize p.wordLen j
  let candScheds := updateSlotSchedules acc.slot (some candWord) acc.scheds
  let candScore := clearedJointScore p.numVars p.wordLen p.alphabetSize p.degreeCap p.edges
    candScheds.varSched candScheds.facSched
  let nextBest := acc.best.elim (some (candWord, candScore)) fun best =>
    if decide (candScore < best.2) then some (candWord, candScore) else some best
  ⟨p, acc.slot, acc.scheds, nextBest⟩

/-- Stream `j ∈ 0 .. r ^ Q - 1` via `Cslib.GenericRAM.IndexFold.run` to select the first candidate
word minimizing `clearedJointScore` for `slot`, falling back to `List.replicate Q 0` if `r ^ Q = 0`
([OpenAI2026ETH], Lemma 4.5, p. 31). -/
@[expose] def streamBestSlotLabel (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ) : List ℕ :=
  let init : SlotSelectAcc := ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds, none⟩
  (IndexFold.run selectSlotStep (r ^ Q) init).2.best.elim (List.replicate Q 0) Prod.fst

/-- `IndexFold.run selectSlotStep` preserves its immutable `params`, `slot`, and `scheds` fields. -/
theorem run_selectSlotStep_params (sparams : ScoreParams)
    (slot : Bool × ℕ) (scheds : PartialSchedules) (k : ℕ) :
    let r := IndexFold.run selectSlotStep k ⟨sparams, slot, scheds, none⟩
    r.2.params = sparams ∧ r.2.slot = slot ∧ r.2.scheds = scheds := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [IndexFold.run_succ]; simp only [IndexFold.step, selectSlotStep, ih.1, ih.2.1, ih.2.2,
      and_self]

/-- Cleared-integer score of candidate `decodeLabelWord r Q j` placed in `slot`. -/
@[expose] def candidateSlotScore (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ) (j : ℕ) : ℕ :=
  let candScheds := updateSlotSchedules slot (some (decodeLabelWord r Q j)) scheds
  clearedJointScore n Q r C edges candScheds.varSched candScheds.facSched

/-- Prefix invariant of `IndexFold.run selectSlotStep`: after `k > 0` candidates, `best` records
the first minimizer `jStar < k` of `candidateSlotScore` and agrees with `List.argmin` for any
order-equivalent rational objective. -/
theorem run_selectSlotStep_spec (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ) :
    ∀ {k : ℕ}, 0 < k →
      ∃ jStar < k,
        (IndexFold.run selectSlotStep k ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds, none⟩).2.best =
          some (decodeLabelWord r Q jStar, candidateSlotScore n Q r C edges scheds slot jStar) ∧
        (∀ j < k, candidateSlotScore n Q r C edges scheds slot jStar ≤
          candidateSlotScore n Q r C edges scheds slot j) ∧
        (∀ j < jStar, candidateSlotScore n Q r C edges scheds slot jStar <
          candidateSlotScore n Q r C edges scheds slot j) ∧
        (∀ {α : Type} (g : ℕ → α) (f : α → ℚ),
          (∀ i < k, ∀ j < k,
            candidateSlotScore n Q r C edges scheds slot i <
              candidateSlotScore n Q r C edges scheds slot j ↔ f (g i) < f (g j)) →
          ((List.range k).map g).argmin f = some (g jStar)) := by
  intro k hk; let init : SlotSelectAcc := ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds, none⟩
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine ⟨0, Nat.zero_lt_one, by rw [IndexFold.run_succ, IndexFold.run_zero]; rfl,
        fun j hj => by rw [show j = 0 by omega], fun _ hj => by omega, fun _ _ _ => rfl⟩
    · obtain ⟨jStar, hjStar_lt, hopt, hle, hlt, harg⟩ := ih hkpos
      have hp := run_selectSlotStep_params ⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩ slot scheds k
      have hidx := IndexFold.run_index selectSlotStep k init
      let sc := candidateSlotScore n Q r C edges scheds slot
      have hbest : (IndexFold.run selectSlotStep (k + 1) init).2.best =
          if sc k < sc jStar then some (decodeLabelWord r Q k, sc k)
          else some (decodeLabelWord r Q jStar, sc jStar) := by
        rw [IndexFold.run_succ]
        simp only [IndexFold.step, selectSlotStep, init, hidx, hp.1, hp.2.1, hp.2.2, hopt,
          Option.elim_some, sc, candidateSlotScore, decide_eq_true_eq]
      have harg' : ∀ {α : Type} (g : ℕ → α) (f : α → ℚ),
          (∀ i < k + 1, ∀ j < k + 1, sc i < sc j ↔ f (g i) < f (g j)) →
          ((List.range (k + 1)).map g).argmin f =
            some (if sc k < sc jStar then g k else g jStar) := by
        intro α g f hiff
        rw [List.range_succ, List.map_append, List.map_singleton, List.argmin_concat,
          harg g f (fun i hi j hj => hiff i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))]
        have hlt_iff := hiff k (Nat.lt_succ_self k) jStar (Nat.lt_succ_of_lt hjStar_lt)
        by_cases hcmp : sc k < sc jStar
        · simp only [hcmp, hlt_iff.mp hcmp, ↓reduceIte]
        · simp only [hcmp, mt hlt_iff.mpr hcmp, ↓reduceIte]
      by_cases hcmp : sc k < sc jStar
      · refine ⟨k, Nat.lt_succ_self k, by simpa only [hcmp, ↓reduceIte] using hbest,
          fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun h => hcmp.le.trans (hle j h))
            (· ▸ le_rfl),
          fun j hj => lt_of_lt_of_le hcmp (hle j hj),
          fun g f hiff => by simpa only [hcmp, ↓reduceIte] using harg' g f hiff⟩
      · refine ⟨jStar, Nat.lt_succ_of_lt hjStar_lt, by simpa only [hcmp, ↓reduceIte] using hbest,
          fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hle j) (· ▸ Nat.le_of_not_lt hcmp),
          hlt,
          fun g f hiff => by simpa only [hcmp, ↓reduceIte] using harg' g f hiff⟩

/-- First-minimizer characterization of `streamBestSlotLabel` when `0 < r ^ Q`. -/
theorem exists_min_index_streamBestSlotLabel (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ) (hpos : 0 < r ^ Q) :
    ∃ jStar < r ^ Q, streamBestSlotLabel n Q r C edges scheds slot = decodeLabelWord r Q jStar ∧
      (∀ j < r ^ Q, candidateSlotScore n Q r C edges scheds slot jStar ≤
        candidateSlotScore n Q r C edges scheds slot j) ∧
      (∀ j < jStar, candidateSlotScore n Q r C edges scheds slot jStar <
        candidateSlotScore n Q r C edges scheds slot j) := by
  obtain ⟨jStar, hj, hopt, hle, hlt, _⟩ := run_selectSlotStep_spec n Q r C edges scheds slot hpos
  exact ⟨jStar, hj, by simp only [streamBestSlotLabel, hopt, Option.elim_some], hle, hlt⟩

@[simp] theorem length_streamBestSlotLabel (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ) :
    (streamBestSlotLabel n Q r C edges scheds slot).length = Q := by
  rcases Nat.eq_zero_or_pos (r ^ Q) with h0 | hpos
  · simp only [streamBestSlotLabel, h0, IndexFold.run_zero, Option.elim_none, List.length_replicate]
  · obtain ⟨_, _, hw, _, _⟩ := exists_min_index_streamBestSlotLabel n Q r C edges scheds slot hpos
    rw [hw, length_decodeLabelWord]

theorem mem_streamBestSlotLabel_lt_max (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ)
    {x : ℕ} (hx : x ∈ streamBestSlotLabel n Q r C edges scheds slot) : x < max r 1 := by
  rcases Nat.eq_zero_or_pos (r ^ Q) with h0 | hpos
  · simp only [streamBestSlotLabel, h0, IndexFold.run_zero, Option.elim_none,
      List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩; omega
  · obtain ⟨_, hj, hw, _, _⟩ := exists_min_index_streamBestSlotLabel n Q r C edges scheds slot hpos
    rw [hw] at hx; exact mem_decodeLabelWord_lt_max hj hx

theorem mem_streamBestSlotLabel_lt {r : ℕ} (hr : 1 ≤ r) (n Q C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ)
    {x : ℕ} (hx : x ∈ streamBestSlotLabel n Q r C edges scheds slot) : x < r := by
  simpa only [max_eq_left hr] using mem_streamBestSlotLabel_lt_max n Q r C edges scheds slot hx

/-- Updating `partialScheduleListOfFin` at index `k.val` with a valid length-`Q` word `w` commutes
with `Function.update` via `wordToSchedule`. -/
theorem set_partialScheduleListOfFin {N Q r : ℕ} {hr : 1 ≤ r}
    (assigned : Fin N → Option (Fin Q → Fin r)) (k : Fin N) (w : List ℕ)
    (hlen : w.length = Q) (hw : ∀ x ∈ w, x < r) :
    (partialScheduleListOfFin assigned).set k.val (some w) =
      partialScheduleListOfFin (Function.update assigned k (some (wordToSchedule hr Q w))) := by
  apply List.ext_getElem (by simp only [List.length_set, length_partialScheduleListOfFin])
  intro i hi _
  have hiN : i < N := by simpa only [List.length_set, length_partialScheduleListOfFin] using hi
  rw [List.getElem_set]; simp only [partialScheduleListOfFin, List.getElem_ofFn]
  by_cases hki : k.val = i
  · have hfin : (⟨i, hiN⟩ : Fin N) = k := Fin.ext hki.symm
    simp only [hki, ↓reduceIte, hfin, Function.update_self, Option.map_some,
      scheduleToWord_wordToSchedule hr hlen hw]
  · have hfin : (⟨i, hiN⟩ : Fin N) ≠ k := fun h => hki (congrArg Fin.val h).symm
    simp only [hki, ↓reduceIte, Function.update_of_ne hfin]

/-- Exact agreement between `streamBestSlotLabel` at variable slot `(false, v.val)` and
`bestVariableLabel` over `candidateScheduleList hr Q`. -/
theorem streamBestSlotLabel_false_eq_bestVariableLabel {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (varLabels : Fin n → Option (Fin Q → Fin r))
    (factorLabels : Fin m → Option (Fin Q → Fin r)) (C : ℕ) (v : Fin n) :
    some (wordToSchedule hr Q (streamBestSlotLabel n Q r C (edgesOfFin edge)
      ⟨partialScheduleListOfFin varLabels, partialScheduleListOfFin factorLabels⟩ (false, v.val))) =
      bestVariableLabel edge varLabels factorLabels C v (candidateScheduleList hr Q) := by
  obtain ⟨jStar, _, hopt, _, _, harg⟩ := run_selectSlotStep_spec n Q r C (edgesOfFin edge)
    ⟨partialScheduleListOfFin varLabels, partialScheduleListOfFin factorLabels⟩
    (false, v.val) (Nat.pow_pos (n := Q) hr)
  simp only [streamBestSlotLabel, hopt, Option.elim_some, bestVariableLabel, candidateScheduleList]
  refine (harg (fun j => wordToSchedule hr Q (decodeLabelWord r Q j))
    (fun word => normalizedPartialScore edge (Function.update varLabels v (some word))
      factorLabels C) fun i _ j _ => ?_).symm
  have hset (k : ℕ) := set_partialScheduleListOfFin (hr := hr) varLabels v (decodeLabelWord r Q k)
    (length_decodeLabelWord r Q k) (fun _ hx => mem_decodeLabelWord_lt hr hx)
  simp only [candidateSlotScore, updateSlotSchedules_false, hset i, hset j]
  exact clearedJointScore_lt_iff_normalizedPartialScore_lt hr edge _ _ _ _ C

/-- Exact agreement between `streamBestSlotLabel` at factor slot `(true, f.val)` and
`bestFactorLabel` over `candidateScheduleList hr Q`. -/
theorem streamBestSlotLabel_true_eq_bestFactorLabel {E m n Q r : ℕ} (hr : 1 ≤ r)
    (edge : Fin E → Fin m × Fin n) (varLabels : Fin n → Option (Fin Q → Fin r))
    (factorLabels : Fin m → Option (Fin Q → Fin r)) (C : ℕ) (f : Fin m) :
    some (wordToSchedule hr Q (streamBestSlotLabel n Q r C (edgesOfFin edge)
      ⟨partialScheduleListOfFin varLabels, partialScheduleListOfFin factorLabels⟩ (true, f.val))) =
      bestFactorLabel edge varLabels factorLabels C f (candidateScheduleList hr Q) := by
  obtain ⟨jStar, _, hopt, _, _, harg⟩ := run_selectSlotStep_spec n Q r C (edgesOfFin edge)
    ⟨partialScheduleListOfFin varLabels, partialScheduleListOfFin factorLabels⟩
    (true, f.val) (Nat.pow_pos (n := Q) hr)
  simp only [streamBestSlotLabel, hopt, Option.elim_some, bestFactorLabel, candidateScheduleList]
  refine (harg (fun j => wordToSchedule hr Q (decodeLabelWord r Q j))
    (fun word => normalizedPartialScore edge varLabels
      (Function.update factorLabels f (some word)) C) fun i _ j _ => ?_).symm
  have hset (k : ℕ) := set_partialScheduleListOfFin (hr := hr) factorLabels f
    (decodeLabelWord r Q k) (length_decodeLabelWord r Q k)
    (fun _ hx => mem_decodeLabelWord_lt hr hx)
  simp only [candidateSlotScore, updateSlotSchedules_true, hset i, hset j]
  exact clearedJointScore_lt_iff_normalizedPartialScore_lt hr edge _ _ _ _ C

end Cslib.BalancedSchedules
