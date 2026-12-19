/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.Transparency.SCITT
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificates for RFC 9942 SCITT MMR Collision Extractors

This module defines canonical encodings (`encMMRPeak`, `encMMRInclusionReceipt`, `encMMRPeakAscent`,
`encMMRConsistencyReceipt`) and certifies uniform polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for the SCITT MMR deterministic collision extractors of
`CslibFrontier.Crypto.Protocols.Transparency.SCITT`:

* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrPeaks`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRBagCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRAscentCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRInclusionCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRConsistencyCollision`

Mountain sizes and offsets are evaluated via a capped doubling iterator (`cappedTwoPow`) bounded by
the leaf count, and perfect binary mountain roots and sibling paths are computed bottom-up level by
level (`mmrPairLevel`, `mmrLevelStep`), avoiding any exponential unary blowup on untrusted heights.

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.encMMRPeak`
* `Cslib.Crypto.Protocols.Transparency.encMMRInclusionReceipt`
* `Cslib.Crypto.Protocols.Transparency.encMMRPeakAscent`
* `Cslib.Crypto.Protocols.Transparency.encMMRConsistencyReceipt`

## Main results

* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_mmrPeaks`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRBagCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRAscentCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRInclusionCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRConsistencyCollision`
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Turing.MultiTapeTM

/-! ### Canonical encodings for SCITT MMR structures -/

/-- Encoding of `MMRPeak D` (height in unary, digest via `encD`). -/
enc_structure encMMRPeak (D : Type) (encD : D ↪ List Bool) : MMRPeak D where
  height : encUnary, digest : encD

/-- Encoding of `MMRInclusionReceipt D`. -/
enc_structure encMMRInclusionReceipt (D : Type) (encD : D ↪ List Bool) :
    MMRInclusionReceipt D where
  peakIndex : encUnary, mountainPath : (encList encD), peaks : (encList (encMMRPeak D encD))

/-- Encoding of `MMRPeakAscent D`. -/
enc_structure encMMRPeakAscent (D : Type) (encD : D ↪ List Bool) : MMRPeakAscent D where
  targetPeakIndex : encUnary, path : (encList encD)

/-- Encoding of `MMRConsistencyReceipt D`. -/
enc_structure encMMRConsistencyReceipt (D : Type) (encD : D ↪ List Bool) :
    MMRConsistencyReceipt D where
  oldPeaks : (encList (encMMRPeak D encD)),
  newPeaks : (encList (encMMRPeak D encD)),
  ascentPaths : (encList (encMMRPeakAscent D encD))

/-! ### Core byte-length and hashing certificates -/

private theorem length_encUInt8List_encNatBytes_le (n : ℕ) :
    (encUInt8List (encNatBytes n)).length ≤ 8 * (n + 1) := by
  rw [length_encUInt8List]
  have := length_encNatBytes_le n
  omega

private theorem computableInPolyTime_mmrNodeInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {h : γ → ℕ} {l r : γ → D}
    (hh : ComputableInPolyTime h encIn encUnary)
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => mmrNodeInput toBytes (h x) (l x) (r x)) encIn encUInt8List :=
  ComputableInPolyTime.uint8List_cons' (.const (0x01 : UInt8))
    (ComputableInPolyTime.uint8List_append'
      (ComputableInPolyTime.uint8List_append' (computableInPolyTime_encNatBytes.comp hh)
        (htoBytes.comp hl))
      (htoBytes.comp hr))

private theorem computableInPolyTime_mmrNodeHash {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {h : γ → ℕ} {l r : γ → D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hh : ComputableInPolyTime h encIn encUnary)
    (hl : ComputableInPolyTime l encIn encD)
    (hr : ComputableInPolyTime r encIn encD) :
    ComputableInPolyTime (fun x => mmrNodeHash (byteHash H (d x)) toBytes (h x) (l x) (r x))
      encIn encD :=
  computableInPolyTime_byteHash hH hd (computableInPolyTime_mmrNodeInput htoBytes hh hl hr)

private theorem computableInPolyTime_mmrBagNodeInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {h : γ → ℕ} {pk acc : γ → D}
    (hh : ComputableInPolyTime h encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encD)
    (hacc : ComputableInPolyTime acc encIn encD) :
    ComputableInPolyTime (fun x => mmrBagNodeInput toBytes (h x) (pk x) (acc x))
      encIn encUInt8List :=
  ComputableInPolyTime.uint8List_cons' (.const (0x02 : UInt8))
    (ComputableInPolyTime.uint8List_append'
      (ComputableInPolyTime.uint8List_append' (computableInPolyTime_encNatBytes.comp hh)
        (htoBytes.comp hpk))
      (htoBytes.comp hacc))

private theorem computableInPolyTime_mmrBagTailInput {γ D : Type} {encIn : γ ↪ List Bool}
    {encD : D ↪ List Bool} {toBytes : D → List UInt8}
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {h : γ → ℕ} {pk : γ → D}
    (hh : ComputableInPolyTime h encIn encUnary)
    (hpk : ComputableInPolyTime pk encIn encD) :
    ComputableInPolyTime (fun x => mmrBagTailInput toBytes (h x) (pk x)) encIn encUInt8List :=
  ComputableInPolyTime.uint8List_cons' (.const (0x03 : UInt8))
    (ComputableInPolyTime.uint8List_append' (computableInPolyTime_encNatBytes.comp hh)
      (htoBytes.comp hpk))

private theorem length_encSum_opt_le {S : Type} (encS : S ↪ List Bool)
    {opt : Option (List UInt8 × List UInt8)} {U : ℕ}
    (h : match opt with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U) :
    (encSum encByteCollisionOption encS (Sum.inl opt)).length ≤ 3 * U + 4 := by
  cases opt with
  | none => simp [encSum_inl, encByteCollisionOption, encSilentOption_none]
  | some uv =>
    dsimp only at h
    have ⟨h1, h2⟩ := h
    enc_len

/-! ### Capped power-of-two helper and peak-offset certificate -/

private def cappedTwoPowStep (bound k : ℕ) : ℕ :=
  if 2 * k ≤ bound then 2 * k else bound

private def cappedTwoPow (h bound : ℕ) : ℕ :=
  (cappedTwoPowStep bound)^[h] (min 1 bound)

private theorem cappedTwoPow_le (h bound : ℕ) : cappedTwoPow h bound ≤ bound := by
  unfold cappedTwoPow
  induction h with
  | zero => exact Nat.min_le_right 1 bound
  | succ h ih =>
    rw [Function.iterate_succ_apply', cappedTwoPowStep]
    split_ifs <;> omega

private theorem cappedTwoPow_eq {h bound : ℕ} (hle : 2 ^ h ≤ bound) :
    cappedTwoPow h bound = 2 ^ h := by
  unfold cappedTwoPow
  induction h with
  | zero =>
    have h1 : 1 ≤ bound := by simpa using hle
    simp [Nat.min_eq_left h1]
  | succ h ih =>
    have hprev : 2 ^ h ≤ bound := le_trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ h)) hle
    rw [Function.iterate_succ_apply', ih hprev, cappedTwoPowStep, ← Nat.pow_succ', ite_eq_left hle]

private theorem computableInPolyTime_cappedTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedTwoPow p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  refine (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encUnary encUnary) (encPar := encUnary) (encState := encUnary)
    (par := fun p => p.2) (count := fun p => p.1) (init := fun p => min 1 p.2)
    (step := cappedTwoPowStep)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt [cappedTwoPowStep])
    (fun p _ k => k ≤ p.2) (fun p => Nat.min_le_right 1 p.2)
    (fun p _ k _ _ => by unfold cappedTwoPowStep; split_ifs <;> omega)
    (size := fun p => p.2) (by growth_poly)
    (fun p _ k _ hk => by simp only [encUnary_apply, List.length_replicate]; omega)).1

private def cappedPeakOffset {D : Type} (peaks : List (MMRPeak D)) (j bound : ℕ) : ℕ :=
  (peaks.take j).foldl (fun acc pk => acc + cappedTwoPow pk.height bound) 0

private theorem cappedPeakOffset_eq_mmrPeakOffset {D : Type} {peaks : List (MMRPeak D)}
    {j bound : ℕ} (hbound : ∀ pk ∈ peaks, 2 ^ pk.height ≤ bound) :
    cappedPeakOffset peaks j bound = mmrPeakOffset peaks j := by
  have htake : ∀ pk ∈ peaks.take j, 2 ^ pk.height ≤ bound :=
    fun pk hpk => hbound pk (List.mem_of_mem_take hpk)
  unfold cappedPeakOffset mmrPeakOffset mmrPeakSize
  have hgen : ∀ (l : List (MMRPeak D)) (acc : ℕ),
      (∀ pk ∈ l, 2 ^ pk.height ≤ bound) →
      l.foldl (fun a pk => a + cappedTwoPow pk.height bound) acc =
        l.foldl (fun a pk => a + 2 ^ pk.height) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons p rest ih =>
      intro acc h
      simp only [List.foldl_cons, cappedTwoPow_eq (h p (by simp))]
      exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))
  exact hgen (peaks.take j) 0 htake

private def cappedSumStep (bound : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  if st.2.isEmpty then st
  else (st.1 + cappedTwoPow (st.2.headD 0) bound, st.2.tail)

private theorem cappedSumStep_iter_eq (bound : ℕ) :
    ∀ (k : ℕ) (acc : ℕ) (hs : List ℕ), hs.length ≤ k →
      ((cappedSumStep bound)^[k] (acc, hs)).1 =
        hs.foldl (fun a h => a + cappedTwoPow h bound) acc
  | 0, acc, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | k + 1, acc, [], _ => by
    rw [Function.iterate_succ_apply, cappedSumStep]
    simpa using cappedSumStep_iter_eq bound k acc [] (Nat.zero_le k)
  | k + 1, acc, h :: rest, hlen => by
    rw [Function.iterate_succ_apply, cappedSumStep]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
      List.foldl_cons]
    exact cappedSumStep_iter_eq bound k (acc + cappedTwoPow h bound) rest (by simpa using hlen)

private theorem computableInPolyTime_cappedPeakOffset {D : Type} {encD : D ↪ List Bool} :
    ComputableInPolyTime
      (fun p : (List (MMRPeak D) × ℕ) × ℕ => cappedPeakOffset p.1.1 p.1.2 p.2)
      (encProd (encProd (encList (encMMRPeak D encD)) encUnary) encUnary) encUnary := by
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List ℕ) => cappedSumStep q.1 q.2)
      (encProd encUnary (encProd encUnary (encList encUnary)))
      (encProd encUnary (encList encUnary)) := by
    have hc : ComputableInPolyTime
        (fun q : ℕ × (ℕ × List ℕ) => cappedTwoPow (q.2.2.headD 0) q.1)
        (encProd encUnary (encProd encUnary (encList encUnary))) encUnary :=
      computableInPolyTime_cappedTwoPow.comp
        (encIn := encProd encUnary (encProd encUnary (encList encUnary)))
        (g := fun q : ℕ × (ℕ × List ℕ) => (q.2.2.headD 0, q.1)) (by realize_ppt)
    have _ := hc
    realize_ppt [cappedSumStep]
  have hhs : ComputableInPolyTime
      (fun p : (List (MMRPeak D) × ℕ) × ℕ => (p.1.1.take p.1.2).map MMRPeak.height)
      (encProd (encProd (encList (encMMRPeak D encD)) encUnary) encUnary) (encList encUnary) := by
    have hmh : ComputableInPolyTime MMRPeak.height (encMMRPeak D encD) encUnary := by realize_ppt
    have _ := hmh
    realize_ppt
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd (encProd (encList (encMMRPeak D encD)) encUnary) encUnary)
    (encPar := encUnary) (encState := encProd encUnary (encList encUnary))
    (par := fun p => p.2) (count := fun p => p.1.1.length)
    (init := fun p => (0, (p.1.1.take p.1.2).map MMRPeak.height))
    (step := cappedSumStep)
    (by realize_ppt) (by realize_ppt) (by have _ := hhs; realize_ppt) hstep
    (fun p _ st =>
      st.1 + st.2.length * p.2 ≤ p.1.1.length * p.2 ∧
      (encList encUnary st.2).length ≤
        (encList encUnary ((p.1.1.take p.1.2).map MMRPeak.height)).length)
    (fun p => ⟨by simp only [Nat.zero_add, List.length_map, List.length_take]
                  exact Nat.mul_le_mul_right p.2 (Nat.min_le_right _ _), le_rfl⟩)
    (fun p _ st _ hinv => by
      unfold cappedSumStep
      split_ifs with hemp
      · exact hinv
      · cases h2 : st.2 with
        | nil => simp [h2] at hemp
        | cons h tl =>
          have hsub : List.Sublist tl st.2 := by rw [h2]; exact List.sublist_cons_self h tl
          have hcl := cappedTwoPow_le h p.2
          refine ⟨?_, (length_encList_sublist encUnary hsub).trans hinv.2⟩
          simp only [List.headD_cons, List.tail_cons]
          have hlen_st : st.2.length = tl.length + 1 := by simp [h2]
          rw [hlen_st, Nat.add_mul, Nat.one_mul] at hinv
          omega)
    (size := fun p => 2 * (p.1.1.length * p.2) + 1 +
      (encList encUnary ((p.1.1.take p.1.2).map MMRPeak.height)).length)
    (by
      have hhl := hhs.polyBounded_length
      growth_poly [hhl])
    (fun p _ st _ hinv => by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega)).1
  exact ((ComputableInPolyTime.fst encUnary (encList encUnary)).comp hiter).of_enc_eq fun p => by
    apply congrArg encUnary
    dsimp only [Function.comp_apply]
    have hlen : ((p.1.1.take p.1.2).map MMRPeak.height).length ≤ p.1.1.length := by
      simp only [List.length_map, List.length_take]
      exact Nat.min_le_right _ _
    rw [cappedSumStep_iter_eq p.2 p.1.1.length 0 _ hlen]
    simp only [cappedPeakOffset, List.foldl_map]

/-! ### Polynomial-time certificate for `mmrPeaks` -/

private structure MMRMergeState (D : Type) where
  done : Bool
  cur : MMRPeak D
  stack : List (MMRPeak D)

private enc_structure encMMRMergeState (D : Type) (encD : D ↪ List Bool) :
    MMRMergeState D where
  done : encBool, cur : (encMMRPeak D encD), stack : (encList (encMMRPeak D encD))

private def mmrMergeStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (st : MMRMergeState D) : MMRMergeState D :=
  if st.done then st
  else if st.stack.isEmpty then ⟨true, st.cur, [st.cur]⟩
  else
    let top := st.stack.headD st.cur
    if top.height = st.cur.height then
      let merged : MMRPeak D :=
        ⟨st.cur.height + 1, mmrNodeHash H toBytes (st.cur.height + 1) top.digest st.cur.digest⟩
      ⟨false, merged, st.stack.tail⟩
    else ⟨true, st.cur, st.cur :: st.stack⟩

private theorem mmrMergeStep_iter_done {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (k : ℕ) (st : MMRMergeState D) (hd : st.done = true) :
    (mmrMergeStep H toBytes)^[k] st = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, mmrMergeStep, ite_eq_left hd]
    exact ih

private theorem mmrMergeStep_iter_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (k : ℕ) (stack : List (MMRPeak D)) (p : MMRPeak D),
      stack.length + 1 ≤ k →
      ((mmrMergeStep H toBytes)^[k] ⟨false, p, stack⟩).stack = mmrMerge H toBytes stack p
  | 0, _, _, hk => by omega
  | k + 1, [], p, _ => by
    rw [Function.iterate_succ_apply, mmrMergeStep]
    simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
    rw [mmrMergeStep_iter_done H toBytes k _ rfl]
    rfl
  | k + 1, top :: rest, p, hk => by
    rw [Function.iterate_succ_apply, mmrMergeStep]
    simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons, List.tail_cons]
    by_cases heq : top.height = p.height
    · simp only [heq, ↓reduceIte, mmrMerge]
      exact mmrMergeStep_iter_eq H toBytes k rest _ (by simpa using hk)
    · simp only [heq, ↓reduceIte, mmrMerge]
      rw [mmrMergeStep_iter_done H toBytes k _ rfl]

private theorem mmrPeakSize_mmrMerge {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (stack : List (MMRPeak D)) (p : MMRPeak D),
      mmrPeakSize (mmrMerge H toBytes stack p) = mmrPeakSize stack + 2 ^ p.height
  | [], p => by simp [mmrMerge]
  | top :: rest, p => by
    unfold mmrMerge
    by_cases heq : top.height = p.height
    · rw [ite_eq_left heq, mmrPeakSize_mmrMerge H toBytes rest, mmrPeakSize_cons, heq,
        Nat.pow_succ']
      omega
    · rw [ite_eq_right heq, mmrPeakSize_cons, mmrPeakSize_cons]
      omega

private theorem mem_mmrMerge_digest_bound {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8}
    {encD : D ↪ List Bool} {B : ℕ} (hB : ∀ w, (encD (H w)).length ≤ B) :
    ∀ (stack : List (MMRPeak D)) (p : MMRPeak D),
      (∀ q ∈ stack, (encD q.digest).length ≤ B) →
      (encD p.digest).length ≤ B →
      ∀ q ∈ mmrMerge H toBytes stack p, (encD q.digest).length ≤ B
  | [], p, _, hp, q, hq => by
    simp only [mmrMerge, List.mem_singleton] at hq
    exact hq ▸ hp
  | top :: rest, p, hst, hp, q, hq => by
    unfold mmrMerge at hq
    by_cases heq : top.height = p.height
    · rw [ite_eq_left heq] at hq
      exact mem_mmrMerge_digest_bound hB rest _ (fun r hr => hst r (List.mem_cons_of_mem _ hr))
        (hB _) q hq
    · rw [ite_eq_right heq] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hp
      · exact hst q hq'

private theorem length_le_mmrPeakSize {D : Type} (peaks : List (MMRPeak D)) :
    peaks.length ≤ mmrPeakSize peaks := by
  induction peaks with
  | nil => simp
  | cons p rest ih =>
    simp only [List.length_cons, mmrPeakSize_cons]
    have := Nat.two_pow_pos p.height
    omega

private theorem height_le_mmrPeakSize {D : Type} {peaks : List (MMRPeak D)} {p : MMRPeak D}
    (hp : p ∈ peaks) : p.height ≤ mmrPeakSize peaks := by
  induction peaks with
  | nil => simp at hp
  | cons a rest ih =>
    simp only [mmrPeakSize_cons]
    have ha := Nat.two_pow_pos a.height
    rcases List.mem_cons.mp hp with rfl | hp'
    · have := Nat.lt_two_pow_self (n := p.height)
      omega
    · have := ih hp'
      omega

private theorem computableInPolyTime_mmrMergeStep {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : Param × MMRMergeState D => mmrMergeStep (byteHash H q.1) toBytes q.2)
      (encProd encParam (encMMRMergeState D encD)) (encMMRMergeState D encD) := by
  have htop : ComputableInPolyTime
      (fun q : Param × MMRMergeState D => q.2.stack.headD q.2.cur)
      (encProd encParam (encMMRMergeState D encD)) (encMMRPeak D encD) :=
    ComputableInPolyTime.listHeadDWithInput (by realize_ppt) (by realize_ppt)
  have hnode := computableInPolyTime_mmrNodeHash hH htoBytes
    (encIn := encProd encParam (encMMRMergeState D encD))
    (d := fun q => q.1) (h := fun q => q.2.cur.height + 1)
    (l := fun q => (q.2.stack.headD q.2.cur).digest) (r := fun q => q.2.cur.digest)
    (by realize_ppt) (by realize_ppt)
    ((encMMRPeak_digest_polyTime D encD .id').comp htop) (by realize_ppt)
  have _ := htop; have _ := hnode
  realize_ppt [mmrMergeStep]

private theorem mmrMergeStep_inv {Param D : Type} {encParam : Param ↪ List Bool}
    {encD : D ↪ List Bool} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly : Polynomial ℕ} (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (p : Param × List (MMRPeak D) × MMRPeak D) (i : ℕ) (st : MMRMergeState D)
    (hi : i < p.2.1.length + 1)
    (hinv :
      let B := max (poly.eval (encParam p.1).length)
        ((encList (encMMRPeak D encD) p.2.1).length + (encMMRPeak D encD p.2.2).length)
      let Hmax := (encList (encMMRPeak D encD) p.2.1).length + p.2.2.height + p.2.1.length + 1
      st.stack.length ≤ p.2.1.length + 1 ∧
      (st.done = false → st.stack.length ≤ p.2.1.length) ∧
      st.cur.height ≤ p.2.2.height + i ∧
      (encD st.cur.digest).length ≤ B ∧
      (∀ q ∈ st.stack, q.height ≤ Hmax ∧ (encD q.digest).length ≤ B)) :
    let B := max (poly.eval (encParam p.1).length)
      ((encList (encMMRPeak D encD) p.2.1).length + (encMMRPeak D encD p.2.2).length)
    let Hmax := (encList (encMMRPeak D encD) p.2.1).length + p.2.2.height + p.2.1.length + 1
    let st' := mmrMergeStep (byteHash H p.1) toBytes st
    st'.stack.length ≤ p.2.1.length + 1 ∧
    (st'.done = false → st'.stack.length ≤ p.2.1.length) ∧
    st'.cur.height ≤ p.2.2.height + (i + 1) ∧
    (encD st'.cur.digest).length ≤ B ∧
    (∀ q ∈ st'.stack, q.height ≤ Hmax ∧ (encD q.digest).length ≤ B) := by
  dsimp only at hinv ⊢
  obtain ⟨hlen, hnd, hch, hcd, hall⟩ := hinv
  unfold mmrMergeStep
  by_cases hd : st.done = true
  · rw [ite_eq_left hd]
    exact ⟨hlen, hnd, by omega, hcd, hall⟩
  · rw [ite_eq_right hd]
    have hst_le : st.stack.length ≤ p.2.1.length := hnd (Bool.eq_false_iff.mpr hd)
    by_cases hemp : st.stack.isEmpty = true
    · rw [ite_eq_left hemp]
      dsimp only
      refine ⟨by simp, by simp, by omega, hcd, fun q hq => ?_⟩
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨by omega, hcd⟩
    · rw [ite_eq_right hemp]
      dsimp only
      by_cases heq : (st.stack.headD st.cur).height = st.cur.height
      · rw [ite_eq_left heq]
        cases hst : st.stack with
        | nil => simp [hst] at hemp
        | cons top rest =>
          simp only [List.tail_cons]
          have hrl : rest.length ≤ p.2.1.length := by simp [hst] at hst_le; omega
          refine ⟨by omega, fun _ => hrl, by omega, (hpoly p.1 _).trans (le_max_left _ _),
            fun q hq => hall q (by rw [hst]; exact List.mem_cons_of_mem _ hq)⟩
      · rw [ite_eq_right heq]
        dsimp only
        refine ⟨by simp; omega, by simp, by omega, hcd, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨by omega, hcd⟩
        · exact hall q hq'

private theorem computableInPolyTime_mmrMerge_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) × MMRPeak D =>
        mmrMerge (byteHash H p.1) toBytes p.2.1 p.2.2)
      (encProd encParam (encProd (encList (encMMRPeak D encD)) (encMMRPeak D encD)))
      (encList (encMMRPeak D encD)) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  let B := fun p : Param × List (MMRPeak D) × MMRPeak D =>
    max (poly.eval (encParam p.1).length)
      ((encList (encMMRPeak D encD) p.2.1).length + (encMMRPeak D encD p.2.2).length)
  let Hmax := fun p : Param × List (MMRPeak D) × MMRPeak D =>
    (encList (encMMRPeak D encD) p.2.1).length + p.2.2.height + p.2.1.length + 1
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encParam (encProd (encList (encMMRPeak D encD)) (encMMRPeak D encD)))
    (encPar := encParam) (encState := encMMRMergeState D encD)
    (par := fun p => p.1) (count := fun p => p.2.1.length + 1)
    (init := fun p => ⟨false, p.2.2, p.2.1⟩)
    (step := fun d st => mmrMergeStep (byteHash H d) toBytes st)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_mmrMergeStep hH htoBytes)
    (fun p i st =>
      st.stack.length ≤ p.2.1.length + 1 ∧
      (st.done = false → st.stack.length ≤ p.2.1.length) ∧
      st.cur.height ≤ p.2.2.height + i ∧
      (encD st.cur.digest).length ≤ B p ∧
      (∀ q ∈ st.stack, q.height ≤ Hmax p ∧ (encD q.digest).length ≤ B p))
    (fun p => by
      have hpD : (encD p.2.2.digest).length ≤ B p := by
        have h1 : (encD p.2.2.digest).length ≤ (encMMRPeak D encD p.2.2).length := by
          simp only [encMMRPeak_apply, length_encProd]; omega
        exact h1.trans ((Nat.le_add_left _ _).trans (le_max_right _ _))
      refine ⟨Nat.le_succ _, fun _ => le_rfl, le_rfl, hpD, fun q hq => ?_⟩
      have hle := SizedListEncoding.length_elem_le (encA := encMMRPeak D encD)
        (encL := encList (encMMRPeak D encD)) p.2.1 q hq
      simp only [encMMRPeak_apply, length_encProd, encUnary_apply, List.length_replicate] at hle
      exact ⟨by dsimp only [Hmax]; omega,
        (by omega : (encD q.digest).length ≤ (encList (encMMRPeak D encD) p.2.1).length).trans
          ((Nat.le_add_right _ _).trans (le_max_right _ _))⟩)
    (fun p i st hi hinv => mmrMergeStep_inv hpoly p i st hi hinv)
    (size := fun p => 2 * (p.2.1.length + 1) * (2 * (2 * Hmax p + 1 + B p) + 1) +
      4 * Hmax p + 2 * B p + 10)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (by growth_poly : PolyBounded
          (fun p : Param × List (MMRPeak D) × MMRPeak D =>
            (encProd encParam (encProd (encList (encMMRPeak D encD)) (encMMRPeak D encD)) p).length)
          (fun p => (encParam p.1).length))
      have hB : PolyBounded
          (fun p : Param × List (MMRPeak D) × MMRPeak D =>
            (encProd encParam (encProd (encList (encMMRPeak D encD)) (encMMRPeak D encD)) p).length)
          B := by dsimp only [B]; growth_poly [hpolyB]
      have hH : PolyBounded
          (fun p : Param × List (MMRPeak D) × MMRPeak D =>
            (encProd encParam (encProd (encList (encMMRPeak D encD)) (encMMRPeak D encD)) p).length)
          Hmax := by dsimp only [Hmax]; growth_poly
      growth_poly [hB, hH])
    (fun p i st hi hinv => by
      obtain ⟨hlen, _, hch, hcd, hall⟩ := hinv
      have hstack := length_encList_le_mul (encMMRPeak D encD) (b := 2 * Hmax p + 1 + B p) hlen
        (fun q hq => by
          obtain ⟨hh, hd⟩ := hall q hq
          simp only [encMMRPeak_apply, length_encProd, encUnary_apply, List.length_replicate]
          omega)
      have hcur_le : st.cur.height ≤ Hmax p := by dsimp only [Hmax]; omega
      have hmul : 2 * (p.2.1.length + 1) * (2 * (2 * Hmax p + 1 + B p) + 1) =
          2 * ((p.2.1.length + 1) * (2 * (2 * Hmax p + 1 + B p) + 1)) := Nat.mul_assoc ..
      simp only [encMMRMergeState_apply, length_encProd, encBool_apply, List.length_singleton,
        encMMRPeak_apply, encUnary_apply, List.length_replicate]
      omega)).1
  exact ((encMMRMergeState_stack_polyTime D encD .id').comp hiter).of_enc_eq fun p =>
    congrArg (encList (encMMRPeak D encD))
      (mmrMergeStep_iter_eq (byteHash H p.1) toBytes (p.2.1.length + 1) p.2.1 p.2.2 le_rfl).symm

/-- `mmrPeaks` is computable in polynomial time whenever `H` and `toBytes` are computable in
polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_mmrPeaks {γ Param D : Type} {encIn : γ ↪ List Bool}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {leaves : γ → List (List UInt8)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encUInt8List)) :
    ComputableInPolyTime (fun x => mmrPeaks (byteHash H (d x)) toBytes (leaves x))
      encIn (encList (encMMRPeak D encD)) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have hmerge := computableInPolyTime_mmrMerge_pair hH ⟨poly, hpoly⟩ htoBytes
  have hstep : ComputableInPolyTime
      (fun q : (Param × List (List UInt8)) × (ℕ × List (MMRPeak D)) =>
        (q.2.1 + 1, mmrMerge (byteHash H q.1.1) toBytes q.2.2
          ⟨0, leafHash (byteHash H q.1.1) (q.1.2.getD q.2.1 [])⟩))
      (encProd (encProd encParam (encList encUInt8List))
        (encProd encUnary (encList (encMMRPeak D encD))))
      (encProd encUnary (encList (encMMRPeak D encD))) := by
    have hleaf : ComputableInPolyTime
        (fun q : (Param × List (List UInt8)) × (ℕ × List (MMRPeak D)) =>
          leafHash (byteHash H q.1.1) (q.1.2.getD q.2.1 []))
        (encProd (encProd encParam (encList encUInt8List))
          (encProd encUnary (encList (encMMRPeak D encD)))) encD :=
      computableInPolyTime_byteHash hH (by realize_ppt)
        (computableInPolyTime_leafHashInput (by realize_ppt))
    have hpk := encMMRPeak_mk_polyTime D encD (.const 0) hleaf
    have hm := hmerge.comp
      (g := fun q : (Param × List (List UInt8)) × (ℕ × List (MMRPeak D)) =>
        (q.1.1, q.2.2, ⟨0, leafHash (byteHash H q.1.1) (q.1.2.getD q.2.1 [])⟩))
      (by have _ := hpk; realize_ppt)
    have _ := hm
    realize_ppt
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encParam (encList encUInt8List))
    (encPar := encProd encParam (encList encUInt8List))
    (encState := encProd encUnary (encList (encMMRPeak D encD)))
    (par := id) (count := fun p => p.2.length) (init := fun _ => (0, []))
    (step := fun p st =>
      (st.1 + 1, mmrMerge (byteHash H p.1) toBytes st.2
        ⟨0, leafHash (byteHash H p.1) (p.2.getD st.1 [])⟩))
    .id' (by realize_ppt) (.const (0, [])) hstep
    (fun p i st => st.1 = i ∧ mmrPeakSize st.2 = i ∧
      ∀ q ∈ st.2, (encD q.digest).length ≤ poly.eval (encParam p.1).length)
    (fun _ => ⟨rfl, rfl, by simp⟩)
    (fun p i st _ hinv => ⟨by omega,
      by rw [mmrPeakSize_mmrMerge, hinv.2.1]; simp,
      mem_mmrMerge_digest_bound (fun w => hpoly p.1 _) st.2 _ hinv.2.2 (hpoly p.1 _)⟩)
    (size := fun p => 2 * p.2.length + 1 +
      p.2.length * (2 * (2 * p.2.length + 1 + poly.eval (encParam p.1).length) + 1))
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (by growth_poly : PolyBounded
          (fun p : Param × List (List UInt8) =>
            (encProd encParam (encList encUInt8List) p).length)
          (fun p => (encParam p.1).length))
      growth_poly [hpolyB])
    (fun p i st hi hinv => by
      have hlen : st.2.length ≤ p.2.length := (length_le_mmrPeakSize st.2).trans (by omega)
      have hlist := length_encList_le_mul (encMMRPeak D encD)
        (b := 2 * p.2.length + 1 + poly.eval (encParam p.1).length) hlen (fun q hq => by
          have hqh := (height_le_mmrPeakSize hq).trans (by omega : mmrPeakSize st.2 ≤ p.2.length)
          have hqd := hinv.2.2 q hq
          simp only [encMMRPeak_apply, length_encProd, encUnary_apply, List.length_replicate]
          omega)
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega)).1
  have hrev_eq : ∀ (d0 : Param) (L : List (List UInt8)) (k : ℕ), k ≤ L.length →
      ((fun st : ℕ × List (MMRPeak D) =>
        (st.1 + 1, mmrMerge (byteHash H d0) toBytes st.2
          ⟨0, leafHash (byteHash H d0) (L.getD st.1 [])⟩))^[k] (0, [])).2 =
      mmrPeaksRev (byteHash H d0) toBytes (L.take k) := by
    intro d0 L k
    induction k with
    | zero => intro _; simp [mmrPeaksRev]
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      have hfst : ((fun st : ℕ × List (MMRPeak D) =>
          (st.1 + 1, mmrMerge (byteHash H d0) toBytes st.2
            ⟨0, leafHash (byteHash H d0) (L.getD st.1 [])⟩))^[k] (0, [])).1 = k := by
        clear ih hk
        induction k with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply']; dsimp only; omega
      dsimp only
      rw [hfst, ih (by omega), List.take_succ_eq_append_getElem (by omega : k < L.length),
        List.getD_eq_getElem L [] (by omega : k < L.length)]
      simp only [mmrPeaksRev, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hrev : ComputableInPolyTime (List.reverse (α := MMRPeak D))
      (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)) := by realize_ppt
  have hpeaksPair : ComputableInPolyTime
      (fun p : Param × List (List UInt8) => mmrPeaks (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList encUInt8List)) (encList (encMMRPeak D encD)) :=
    (hrev.comp ((ComputableInPolyTime.snd encUnary (encList (encMMRPeak D encD))).comp
      hiter)).of_enc_eq fun p => by
      apply congrArg (encList (encMMRPeak D encD))
      dsimp only [Function.comp_apply, id_eq]
      rw [hrev_eq p.1 p.2 p.2.length le_rfl, List.take_length]
      rfl
  exact hpeaksPair.comp (hd.prod hleaves)

/-! ### Polynomial-time certificates for `mmrBagPeaks` and `extractMMRBagCollision` -/

private def mmrBagFoldStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (acc : Option D) (p : MMRPeak D) : Option D :=
  match acc with
  | none => some (mmrBagTailHash H toBytes p.height p.digest)
  | some d => some (mmrBagNodeHash H toBytes p.height p.digest d)

private theorem mmrBagPeaks_eq_foldl {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peaks : List (MMRPeak D)) :
    mmrBagPeaks H toBytes peaks =
      (peaks.reverse.foldl (mmrBagFoldStep H toBytes) none).getD (H []) := by
  have hcons : ∀ (rest : List (MMRPeak D)), rest ≠ [] →
      rest.reverse.foldl (mmrBagFoldStep H toBytes) none =
        some (mmrBagPeaks H toBytes rest) := by
    intro rest
    induction rest with
    | nil => intro h; exact absurd rfl h
    | cons a tl ih =>
      intro _
      cases tl with
      | nil => simp [mmrBagFoldStep, mmrBagPeaks]
      | cons b tl' =>
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (List.cons_ne_nil b tl')]
        rfl
  cases peaks with
  | nil => rfl
  | cons a tl =>
    rw [hcons (a :: tl) (List.cons_ne_nil a tl)]
    rfl

private theorem computableInPolyTime_mmrBagPeaks_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => mmrBagPeaks (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList (encMMRPeak D encD))) encD := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have hstep : ComputableInPolyTime
      (fun q : (Param × Option D) × MMRPeak D =>
        mmrBagFoldStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD))
      (encSilentOption encD) := by
    have hnil : ComputableInPolyTime (fun q : (Param × Option D) × MMRPeak D => byteHash H q.1.1 [])
        (encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD)) encD :=
      computableInPolyTime_byteHash hH (by realize_ppt) (.const [])
    have htail := computableInPolyTime_byteHash hH
      (encIn := encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD))
      (d := fun q => q.1.1) (by realize_ppt)
      (computableInPolyTime_mmrBagTailInput htoBytes
        (encIn := encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD))
        (h := fun q => q.2.height) (pk := fun q => q.2.digest) (by realize_ppt) (by realize_ppt))
    have hget : ComputableInPolyTime
        (fun q : (Param × Option D) × MMRPeak D => q.1.2.getD (byteHash H q.1.1 []))
        (encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD)) encD := by
      have _ := hnil; realize_ppt
    have hnode := computableInPolyTime_byteHash hH
      (encIn := encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD))
      (d := fun q => q.1.1) (by realize_ppt)
      (computableInPolyTime_mmrBagNodeInput htoBytes
        (encIn := encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD))
        (h := fun q => q.2.height) (pk := fun q => q.2.digest) (by realize_ppt) (by realize_ppt)
        hget)
    have hbr : ComputableInPolyTime
        (fun q : (Param × Option D) × MMRPeak D =>
          if q.1.2.isNone then
            some (mmrBagTailHash (byteHash H q.1.1) toBytes q.2.height q.2.digest)
          else
            some (mmrBagNodeHash (byteHash H q.1.1) toBytes q.2.height q.2.digest
              (q.1.2.getD (byteHash H q.1.1 []))))
        (encProd (encProd encParam (encSilentOption encD)) (encMMRPeak D encD))
        (encSilentOption encD) := by
      have _ := htail; have _ := hnode; realize_ppt [mmrBagTailHash, mmrBagNodeHash]
    exact hbr.of_enc_eq fun q => by cases q.1.2 <;> rfl
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encIn := encProd encParam (encList (encMMRPeak D encD)))
    (encA := encMMRPeak D encD) (encL := encList (encMMRPeak D encD))
    (encP := encParam) (encB := encSilentOption encD)
    (par := fun p => p.1) (list := fun p => p.2.reverse) (init := fun _ => none)
    (step := fun d acc pk => mmrBagFoldStep (byteHash H d) toBytes acc pk)
    (by realize_ppt) (by realize_ppt) (.const none) hstep
    (fun p acc => match acc with
      | none => True
      | some d => (encD d).length ≤ poly.eval (encParam p.1).length)
    (fun _ => trivial)
    (fun p acc _ _ _ => by cases acc <;> exact hpoly p.1 _)
    (size := fun p => poly.eval (encParam p.1).length + 1)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (by growth_poly : PolyBounded
          (fun p : Param × List (MMRPeak D) =>
            (encProd encParam (encList (encMMRPeak D encD)) p).length)
          (fun p => (encParam p.1).length))
      growth_poly [hpolyB])
    (fun p acc hinv => by
      cases acc with
      | none => simp [encSilentOption_none]
      | some d =>
        simp only [encSilentOption_some, List.length_cons]
        dsimp only at hinv
        omega)
  have hnil0 : ComputableInPolyTime (fun p : Param × List (MMRPeak D) => byteHash H p.1 [])
      (encProd encParam (encList (encMMRPeak D encD))) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt) (.const [])
  have hres : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) =>
        (p.2.reverse.foldl (mmrBagFoldStep (byteHash H p.1) toBytes) none).getD (byteHash H p.1 []))
      (encProd encParam (encList (encMMRPeak D encD))) encD := by
    have _ := hfold; have _ := hnil0; realize_ppt
  exact hres.of_enc_eq fun p => congrArg encD (mmrBagPeaks_eq_foldl (byteHash H p.1) toBytes p.2)

private theorem computableInPolyTime_mmrBagInput_pair {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => mmrBagInput (byteHash H p.1) toBytes p.2)
      (encProd encParam (encList (encMMRPeak D encD))) encUInt8List := by
  have hbag := computableInPolyTime_mmrBagPeaks_pair hH hDlen htoBytes
  have hdef : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) =>
        ({ height := 0, digest := byteHash H p.1 [] } : MMRPeak D))
      (encProd encParam (encList (encMMRPeak D encD))) (encMMRPeak D encD) :=
    encMMRPeak_mk_polyTime D encD (.const 0)
      (computableInPolyTime_byteHash hH (by realize_ppt) (.const []))
  have hhd : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => p.2.headD ⟨0, byteHash H p.1 []⟩)
      (encProd encParam (encList (encMMRPeak D encD))) (encMMRPeak D encD) :=
    ComputableInPolyTime.listHeadDWithInput (by realize_ppt) hdef
  have htailBag : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) => mmrBagPeaks (byteHash H p.1) toBytes p.2.tail)
      (encProd encParam (encList (encMMRPeak D encD))) encD :=
    hbag.comp (encIn := encProd encParam (encList (encMMRPeak D encD)))
      (g := fun p : Param × List (MMRPeak D) => (p.1, p.2.tail)) (by realize_ppt)
  have hhdH := (encMMRPeak_height_polyTime D encD .id').comp hhd
  have hhdD := (encMMRPeak_digest_polyTime D encD .id').comp hhd
  have hnode := computableInPolyTime_mmrBagNodeInput htoBytes
    (encIn := encProd encParam (encList (encMMRPeak D encD))) hhdH hhdD htailBag
  have hsing := computableInPolyTime_mmrBagTailInput htoBytes
    (encIn := encProd encParam (encList (encMMRPeak D encD))) hhdH hhdD
  have hbr : ComputableInPolyTime
      (fun p : Param × List (MMRPeak D) =>
        if p.2.isEmpty then []
        else if p.2.tail.isEmpty then
          mmrBagTailInput toBytes (p.2.headD ⟨0, byteHash H p.1 []⟩).height
            (p.2.headD ⟨0, byteHash H p.1 []⟩).digest
        else
          mmrBagNodeInput toBytes (p.2.headD ⟨0, byteHash H p.1 []⟩).height
            (p.2.headD ⟨0, byteHash H p.1 []⟩).digest
            (mmrBagPeaks (byteHash H p.1) toBytes p.2.tail))
      (encProd encParam (encList (encMMRPeak D encD))) encUInt8List := by
    have _ := hsing; have _ := hnode; realize_ppt
  exact hbr.of_enc_eq fun p => by
    rcases p with ⟨d, l⟩
    cases l with
    | nil => rfl
    | cons a tl => cases tl <;> rfl

private def bagColStep {D : Type} [DecidableEq D] (H : List UInt8 → D) (toBytes : D → List UInt8)
    (st : Option (List UInt8 × List UInt8) ⊕ (List (MMRPeak D) × List (MMRPeak D))) :
    Option (List UInt8 × List UInt8) ⊕ (List (MMRPeak D) × List (MMRPeak D)) :=
  st.elim Sum.inl fun ls =>
    let u := mmrBagInput H toBytes ls.1
    let v := mmrBagInput H toBytes ls.2
    if u ≠ v then
      if H u = H v then Sum.inl (some (u, v)) else Sum.inl none
    else if 2 ≤ ls.1.length ∧ 2 ≤ ls.2.length then
      Sum.inr (ls.1.tail, ls.2.tail)
    else Sum.inl none

private theorem bagColStep_iter_inl {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (k : ℕ) (opt : Option (List UInt8 × List UInt8)) :
    (bagColStep H toBytes)^[k] (Sum.inl opt) = Sum.inl opt := by
  induction k with
  | zero => rfl
  | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm

private theorem bagColStep_iter_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (k : ℕ) (l₁ l₂ : List (MMRPeak D)), l₁.length + 1 ≤ k →
      (bagColStep H toBytes)^[k] (Sum.inr (l₁, l₂)) =
        Sum.inl (extractMMRBagCollision H toBytes l₁ l₂)
  | 0, _, _, hk => by omega
  | k + 1, l₁, l₂, hk => by
    rw [Function.iterate_succ_apply, bagColStep]
    unfold extractMMRBagCollision
    simp only [Sum.elim_inr]
    by_cases hbag : mmrBagPeaks H toBytes l₁ ≠ mmrBagPeaks H toBytes l₂
    · have hHne : H (mmrBagInput H toBytes l₁) ≠ H (mmrBagInput H toBytes l₂) := by
        simpa only [hash_mmrBagInput] using hbag
      have huv : mmrBagInput H toBytes l₁ ≠ mmrBagInput H toBytes l₂ := fun e => hHne (congrArg H e)
      rw [ite_eq_left hbag, ite_eq_left huv, ite_eq_right hHne, bagColStep_iter_inl]
    · rw [ite_eq_right hbag]
      have hHeq : H (mmrBagInput H toBytes l₁) = H (mmrBagInput H toBytes l₂) := by
        simpa only [hash_mmrBagInput] using not_not.mp hbag
      by_cases huv : mmrBagInput H toBytes l₁ ≠ mmrBagInput H toBytes l₂
      · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left hHeq, bagColStep_iter_inl]
      · rw [ite_eq_right huv, ite_eq_right huv]
        match l₁, l₂ with
        | _ :: q₁ :: r₁, _ :: q₂ :: r₂ =>
          simp only [List.length_cons, List.tail_cons]
          rw [ite_eq_left (by omega : 2 ≤ r₁.length + 1 + 1 ∧ 2 ≤ r₂.length + 1 + 1)]
          exact bagColStep_iter_eq H toBytes k (q₁ :: r₁) (q₂ :: r₂)
            (by simp only [List.length_cons] at hk ⊢; omega)
        | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] =>
          simp [bagColStep_iter_inl]

private theorem computableInPolyTime_bagColStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : Param × (Option (List UInt8 × List UInt8) ⊕ (List (MMRPeak D) × List (MMRPeak D))) =>
        bagColStep (byteHash H q.1) toBytes q.2)
      (encProd encParam (encSum encByteCollisionOption
        (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)))))
      (encSum encByteCollisionOption
        (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)))) := by
  have hbagIn := computableInPolyTime_mmrBagInput_pair hH hDlen htoBytes
  have hbranch : ComputableInPolyTime
      (fun q : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
        let u := mmrBagInput (byteHash H q.1) toBytes q.2.1
        let v := mmrBagInput (byteHash H q.1) toBytes q.2.2
        if u ≠ v then
          if byteHash H q.1 u = byteHash H q.1 v then Sum.inl (some (u, v)) else Sum.inl none
        else if 2 ≤ q.2.1.length ∧ 2 ≤ q.2.2.length then
          Sum.inr (q.2.1.tail, q.2.2.tail)
        else Sum.inl none)
      (encProd encParam (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD))))
      (encSum encByteCollisionOption
        (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)))) := by
    have hu := hbagIn.comp
      (encIn := encProd encParam (encProd (encList (encMMRPeak D encD))
        (encList (encMMRPeak D encD))))
      (g := fun q : Param × (List (MMRPeak D) × List (MMRPeak D)) => (q.1, q.2.1)) (by realize_ppt)
    have hv := hbagIn.comp
      (encIn := encProd encParam (encProd (encList (encMMRPeak D encD))
        (encList (encMMRPeak D encD))))
      (g := fun q : Param × (List (MMRPeak D) × List (MMRPeak D)) => (q.1, q.2.2)) (by realize_ppt)
    have hHu := computableInPolyTime_byteHash hH
      (d := fun q : Param × (List (MMRPeak D) × List (MMRPeak D)) => q.1) (by realize_ppt) hu
    have hHv := computableInPolyTime_byteHash hH
      (d := fun q : Param × (List (MMRPeak D) × List (MMRPeak D)) => q.1) (by realize_ppt) hv
    have _ := hu; have _ := hv; have _ := hHu; have _ := hHv
    realize_ppt
  have _ := hbranch
  realize_ppt [bagColStep]

/-- `extractMMRBagCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRBagCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {p₁ p₂ : γ → List (MMRPeak D)}
    (hd : ComputableInPolyTime d encIn encParam)
    (hp₁ : ComputableInPolyTime p₁ encIn (encList (encMMRPeak D encD)))
    (hp₂ : ComputableInPolyTime p₂ encIn (encList (encMMRPeak D encD))) :
    ComputableInPolyTime
      (fun x => extractMMRBagCollision (byteHash H (d x)) toBytes (p₁ x) (p₂ x))
      encIn encByteCollisionOption := by
  have hbagIn := computableInPolyTime_mmrBagInput_pair hH hDlen htoBytes
  obtain ⟨qBag, hqBag⟩ := hbagIn.polyBounded_length.exists_polynomial
  let L := fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
    (encList (encMMRPeak D encD) x.2.1).length + (encList (encMMRPeak D encD) x.2.2).length
  let U := fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
    qBag.eval (2 * (encParam x.1).length + 1 + L x)
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encParam (encProd (encList (encMMRPeak D encD))
      (encList (encMMRPeak D encD))))
    (encPar := encParam)
    (encState := encSum encByteCollisionOption
      (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD))))
    (par := fun x => x.1) (count := fun x => x.2.1.length + 1)
    (init := fun x => Sum.inr x.2)
    (step := fun d st => bagColStep (byteHash H d) toBytes st)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_bagColStep hH hDlen htoBytes)
    (fun x _ st => match st with
      | Sum.inl none => True
      | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x
      | Sum.inr (l₁, l₂) =>
        (encList (encMMRPeak D encD) l₁).length ≤ (encList (encMMRPeak D encD) x.2.1).length ∧
        (encList (encMMRPeak D encD) l₂).length ≤ (encList (encMMRPeak D encD) x.2.2).length)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => by
      cases st with
      | inl opt => exact hinv
      | inr ls =>
        rcases ls with ⟨l₁, l₂⟩
        unfold bagColStep
        simp only [Sum.elim_inr]
        dsimp only at hinv ⊢
        split_ifs
        · exact ⟨(hqBag (x.1, l₁)).trans (Polynomial.eval_mono qBag
            (by simp only [length_encProd, L]; omega)),
            (hqBag (x.1, l₂)).trans (Polynomial.eval_mono qBag
            (by simp only [length_encProd, L]; omega))⟩
        · trivial
        · exact ⟨(length_encList_sublist _ (List.tail_sublist l₁)).trans hinv.1,
            (length_encList_sublist _ (List.tail_sublist l₂)).trans hinv.2⟩
        · trivial)
    (size := fun x => 3 * U x + 3 * L x + 8)
    (by
      have hL : PolyBounded
          (fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
            (encProd encParam (encProd (encList (encMMRPeak D encD))
              (encList (encMMRPeak D encD))) x).length) L := by dsimp only [L]; growth_poly
      have hU : PolyBounded
          (fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
            (encProd encParam (encProd (encList (encMMRPeak D encD))
              (encList (encMMRPeak D encD))) x).length) U := by
        dsimp only [U]
        exact PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval qBag) (by growth_poly [hL])
      growth_poly [hL, hU])
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        cases opt with
        | none => simp [encSum_inl, encByteCollisionOption, encSilentOption_none]
        | some uv => exact (length_encSum_opt_le _ (U := U x) hinv).trans (by omega)
      | inr ls =>
        rcases ls with ⟨l₁, l₂⟩
        dsimp only at hinv
        simp only [encSum_inr, List.length_cons, length_encProd]
        dsimp only [L]
        omega)).1
  have hproj : ComputableInPolyTime
      (fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
        extractMMRBagCollision (byteHash H x.1) toBytes x.2.1 x.2.2)
      (encProd encParam (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD))))
      encByteCollisionOption := by
    have helim : ComputableInPolyTime
        (fun x : Param × (List (MMRPeak D) × List (MMRPeak D)) =>
          ((bagColStep (byteHash H x.1) toBytes)^[x.2.1.length + 1] (Sum.inr x.2)).elim
            id (fun _ => none))
        (encProd encParam (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD))))
        encByteCollisionOption := by
      have _ := hiter
      realize_ppt
    exact helim.of_enc_eq fun x => by
      rw [bagColStep_iter_eq (byteHash H x.1) toBytes (x.2.1.length + 1) x.2.1 x.2.2 le_rfl]
      rfl
  exact hproj.comp (hd.prod (hp₁.prod hp₂))

/-! ### Bottom-up perfect binary mountain roots and subtree paths -/

private def mmrPairLevel {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (level : ℕ) (hs : List D) : List D :=
  (List.range (hs.length / 2)).map fun i =>
    mmrNodeHash H toBytes level (hs.getD (2 * i) (H [])) (hs.getD (2 * i + 1) (H []))

private theorem length_mmrPairLevel {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (level : ℕ) (hs : List D) : (mmrPairLevel H toBytes level hs).length = hs.length / 2 := by
  simp [mmrPairLevel]

private def mmrLevelHashes {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (xs : List (List UInt8)) : ℕ → List D
  | 0 => xs.map (leafHash H)
  | ℓ + 1 => mmrPairLevel H toBytes (ℓ + 1) (mmrLevelHashes H toBytes xs ℓ)

private theorem mmrLevelHashes_spec {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH : ℕ} {xs : List (List UInt8)} (hx : xs.length = 2 ^ peakH) :
    ∀ ℓ ≤ peakH,
      ∃ hlen : (mmrLevelHashes H toBytes xs ℓ).length = 2 ^ (peakH - ℓ),
        ∀ i (hi : i < 2 ^ (peakH - ℓ)),
          (mmrLevelHashes H toBytes xs ℓ)[i]'(hlen.symm ▸ hi) =
            mmrPerfectRoot H toBytes ℓ ((xs.drop (i * 2 ^ ℓ)).take (2 ^ ℓ))
  | 0, _ => by
    have hlen : (mmrLevelHashes H toBytes xs 0).length = 2 ^ (peakH - 0) := by
      simp [mmrLevelHashes, hx]
    refine ⟨hlen, fun i hi => ?_⟩
    simp only [Nat.sub_zero] at hi
    simp only [mmrLevelHashes, List.getElem_map, Nat.pow_zero, Nat.mul_one, mmrPerfectRoot]
    rw [List.drop_eq_getElem_cons (by omega : i < xs.length), List.take_succ_cons, List.take_zero]
    rfl
  | ℓ + 1, hle => by
    obtain ⟨hlen_prev, hget_prev⟩ := mmrLevelHashes_spec H toBytes hx ℓ (by omega)
    have hdiv : 2 ^ (peakH - ℓ) / 2 = 2 ^ (peakH - (ℓ + 1)) := by
      have hexp : peakH - ℓ = (peakH - (ℓ + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ']
      omega
    have hlen : (mmrLevelHashes H toBytes xs (ℓ + 1)).length = 2 ^ (peakH - (ℓ + 1)) := by
      simp [mmrLevelHashes, length_mmrPairLevel, hlen_prev, hdiv]
    refine ⟨hlen, fun i hi => ?_⟩
    simp only [mmrLevelHashes, mmrPairLevel, List.getElem_map, List.getElem_range]
    have h2i : 2 * i < 2 ^ (peakH - ℓ) := by
      have hexp : peakH - ℓ = (peakH - (ℓ + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ']; omega
    have h2i1 : 2 * i + 1 < 2 ^ (peakH - ℓ) := by
      have hexp : peakH - ℓ = (peakH - (ℓ + 1)) + 1 := by omega
      rw [hexp, Nat.pow_succ']; omega
    rw [List.getD_eq_getElem _ _ (hlen_prev.symm ▸ h2i),
      List.getD_eq_getElem _ _ (hlen_prev.symm ▸ h2i1),
      hget_prev (2 * i) h2i, hget_prev (2 * i + 1) h2i1]
    simp only [mmrPerfectRoot, List.take_take, List.drop_take, List.drop_drop]
    have hmin : min (2 ^ ℓ) (2 ^ (ℓ + 1)) = 2 ^ ℓ :=
      Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ ℓ))
    have hsub : 2 ^ (ℓ + 1) - 2 ^ ℓ = 2 ^ ℓ := by rw [Nat.pow_succ']; omega
    have hm1 : 2 * i * 2 ^ ℓ = i * 2 ^ (ℓ + 1) := by rw [Nat.pow_succ']; ring
    have hm2 : (2 * i + 1) * 2 ^ ℓ = i * 2 ^ (ℓ + 1) + 2 ^ ℓ := by
      rw [Nat.add_mul, Nat.one_mul, hm1]
    rw [hmin, hsub, hm1, hm2]

private theorem mmrLevelHashes_headD {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH : ℕ} {xs : List (List UInt8)} (hx : xs.length = 2 ^ peakH) :
    (mmrLevelHashes H toBytes xs peakH).headD (H []) = mmrPerfectRoot H toBytes peakH xs := by
  obtain ⟨hlen, hget⟩ := mmrLevelHashes_spec H toBytes hx peakH le_rfl
  simp only [Nat.sub_self, Nat.pow_zero] at hlen hget
  match hcur : mmrLevelHashes H toBytes xs peakH with
  | [] => simp [hcur] at hlen
  | d :: _ =>
    have h0 := hget 0 Nat.zero_lt_one
    simp only [hcur, List.getElem_cons_zero, Nat.zero_mul, List.drop_zero,
      List.take_of_length_le hx.le] at h0
    simpa [List.headD_cons] using h0

private structure MMRLevelState (D : Type) where
  curH : ℕ
  curIdx : ℕ
  hs : List D
  path : List D

private enc_structure encMMRLevelState (D : Type) (encD : D ↪ List Bool) :
    MMRLevelState D where
  curH : encUnary, curIdx : encUnary, hs : (encList encD), path : (encList encD)

private def mmrLevelStep {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (targetH : ℕ) (st : MMRLevelState D) : MMRLevelState D :=
  let nextHs := mmrPairLevel H toBytes (st.curH + 1) st.hs
  if st.curH < targetH then
    ⟨st.curH + 1, st.curIdx, nextHs, st.path⟩
  else
    let sibIdx := if st.curIdx % 2 = 0 then st.curIdx + 1 else st.curIdx - 1
    let sib := st.hs.getD sibIdx (H [])
    ⟨st.curH + 1, st.curIdx / 2, nextHs, st.path ++ [sib]⟩

private theorem mmrLevelStep_iter_invariants {D : Type} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (targetH subIdx : ℕ) (xs : List (List UInt8)) :
    ∀ k,
      let st := (mmrLevelStep H toBytes targetH)^[k] ⟨0, subIdx, xs.map (leafHash H), []⟩
      st.curH = k ∧
      st.curIdx = (if k ≤ targetH then subIdx else subIdx / 2 ^ (k - targetH)) ∧
      st.hs = mmrLevelHashes H toBytes xs k ∧
      ∃ hlen : st.path.length = k - targetH,
        ∀ m (hm : m < k - targetH),
          st.path[m]'(hlen.symm ▸ hm) =
            (mmrLevelHashes H toBytes xs (targetH + m)).getD
              (let c := subIdx / 2 ^ m; if c % 2 = 0 then c + 1 else c - 1) (H [])
  | 0 => by simp [mmrLevelHashes]
  | k + 1 => by
    obtain ⟨hH, hIdx, hHs, hPlen, hPget⟩ :=
      mmrLevelStep_iter_invariants H toBytes targetH subIdx xs k
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := (mmrLevelStep H toBytes targetH)^[k] ⟨0, subIdx, xs.map (leafHash H), []⟩
    unfold mmrLevelStep
    dsimp only
    rw [hH, hHs]
    by_cases hlt : k < targetH
    · rw [ite_eq_left hlt]
      refine ⟨rfl, ?_, rfl, by dsimp only; omega, fun m hm => by omega⟩
      rw [ite_eq_left (by omega : k + 1 ≤ targetH), hIdx, ite_eq_left (by omega : k ≤ targetH)]
    · rw [ite_eq_right hlt]
      have hidx_eq : st.curIdx = subIdx / 2 ^ (k - targetH) := by
        rw [hIdx]
        by_cases hle : k ≤ targetH
        · rw [ite_eq_left hle, show k - targetH = 0 by omega]; simp
        · rw [ite_eq_right hle]
      have hlen_next : ∀ d : D, (st.path ++ [d]).length = k + 1 - targetH := fun _ => by
        simp only [List.length_append, List.length_singleton, hPlen]; omega
      refine ⟨rfl, ?_, rfl, hlen_next _, fun m hm => ?_⟩
      · rw [ite_eq_right (by omega : ¬ k + 1 ≤ targetH), hidx_eq, Nat.div_div_eq_div_mul,
          ← Nat.pow_succ, show k + 1 - targetH = (k - targetH) + 1 by omega]
      · by_cases hmk : m < k - targetH
        · rw [List.getElem_append_left (by omega)]
          exact hPget m hmk
        · have hmeq : m = k - targetH := by omega
          subst hmeq
          rw [List.getElem_append_right (by omega)]
          simp only [hPlen, Nat.sub_self, List.getElem_cons_zero, hidx_eq,
            show targetH + (k - targetH) = k by omega]

private theorem sibIdx_lt_two_pow {c k : ℕ} (hk : 1 ≤ k) (hc : c < 2 ^ k) :
    (if c % 2 = 0 then c + 1 else c - 1) < 2 ^ k := by
  have hev : 2 ^ k % 2 = 0 := by
    rw [show k = (k - 1) + 1 by omega, Nat.pow_succ']
    omega
  split_ifs <;> omega

private theorem mmrPerfectSubtreePath_getElem {D : Type} (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (peakH targetH subIdx : ℕ) (xs : List (List UInt8)),
      targetH ≤ peakH → subIdx < 2 ^ (peakH - targetH) → xs.length = 2 ^ peakH →
      ∀ m (hm : m < peakH - targetH),
        (mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs)[m]'(by
          rw [length_mmrPerfectSubtreePath]; exact hm) =
          let c := subIdx / 2 ^ m
          let sibIdx := if c % 2 = 0 then c + 1 else c - 1
          mmrPerfectRoot H toBytes (targetH + m)
            ((xs.drop (sibIdx * 2 ^ (targetH + m))).take (2 ^ (targetH + m)))
  | 0, _, _, _, _, _, _, _, hm => by omega
  | peakH + 1, targetH, subIdx, xs, hle, hsub, hlen, m, hm => by
    have hnot : ¬ peakH + 1 ≤ targetH := by omega
    have hlt : targetH ≤ peakH := by omega
    have hsub2 : subIdx < 2 * 2 ^ (peakH - targetH) := by
      rw [show peakH + 1 - targetH = (peakH - targetH) + 1 by omega, Nat.pow_succ'] at hsub
      exact hsub
    have htakeLen : (xs.take (2 ^ peakH)).length = 2 ^ peakH := by
      rw [List.length_take, hlen, Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (by omega))]
    have hdropLen : (xs.drop (2 ^ peakH)).length = 2 ^ peakH := by
      rw [List.length_drop, hlen, Nat.pow_succ']; omega
    unfold mmrPerfectSubtreePath
    simp only [hnot, ↓reduceIte]
    by_cases hside : subIdx < 2 ^ (peakH - targetH)
    · simp only [hside, ↓reduceIte]
      by_cases hmlt : m < peakH - targetH
      · rw [List.getElem_append_left (by rw [length_mmrPerfectSubtreePath]; exact hmlt)]
        rw [mmrPerfectSubtreePath_getElem H toBytes peakH targetH subIdx (xs.take (2 ^ peakH))
          hlt hside htakeLen m hmlt]
        dsimp only
        have hc_lt : subIdx / 2 ^ m < 2 ^ (peakH - targetH - m) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.sub_add_cancel (by omega : m ≤ peakH - targetH)]
          exact hside
        have hsib_lt := sibIdx_lt_two_pow (by omega : 1 ≤ peakH - targetH - m) hc_lt
        have hbound : (if (subIdx / 2 ^ m) % 2 = 0 then subIdx / 2 ^ m + 1
              else subIdx / 2 ^ m - 1) * 2 ^ (targetH + m) + 2 ^ (targetH + m) ≤ 2 ^ peakH := by
          have h1 := Nat.mul_le_mul_right (2 ^ (targetH + m)) (Nat.succ_le_of_lt hsib_lt)
          rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, ← Nat.pow_add,
            show peakH - targetH - m + (targetH + m) = peakH by omega] at h1
          exact h1
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      · have hmeq : m = peakH - targetH := by omega
        subst hmeq
        rw [List.getElem_append_right (by rw [length_mmrPerfectSubtreePath])]
        simp only [length_mmrPerfectSubtreePath, Nat.sub_self, List.getElem_cons_zero]
        have hc0 : subIdx / 2 ^ (peakH - targetH) = 0 := Nat.div_eq_of_lt hside
        simp only [hc0, Nat.zero_mod, ↓reduceIte, Nat.zero_add, Nat.one_mul,
          show targetH + (peakH - targetH) = peakH by omega, List.take_of_length_le hdropLen.le]
    · simp only [hside, ↓reduceIte]
      by_cases hmlt : m < peakH - targetH
      · rw [List.getElem_append_left (by rw [length_mmrPerfectSubtreePath]; exact hmlt)]
        rw [mmrPerfectSubtreePath_getElem H toBytes peakH targetH (subIdx - 2 ^ (peakH - targetH))
          (xs.drop (2 ^ peakH)) hlt (by omega) hdropLen m hmlt]
        dsimp only
        have hpow_fac : 2 ^ (peakH - targetH) = 2 ^ (peakH - targetH - m) * 2 ^ m := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega : m ≤ peakH - targetH)]
        have hq_shift : subIdx / 2 ^ m =
            (subIdx - 2 ^ (peakH - targetH)) / 2 ^ m + 2 ^ (peakH - targetH - m) := by
          conv_lhs =>
            rw [show subIdx = (subIdx - 2 ^ (peakH - targetH)) +
              2 ^ (peakH - targetH - m) * 2 ^ m by rw [← hpow_fac]; omega]
          exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)
        have heven : 2 ^ (peakH - targetH - m) % 2 = 0 := by
          rw [show peakH - targetH - m = (peakH - targetH - m - 1) + 1 by omega, Nat.pow_succ']
          omega
        have hpar : (subIdx / 2 ^ m) % 2 = ((subIdx - 2 ^ (peakH - targetH)) / 2 ^ m) % 2 := by
          rw [hq_shift]; omega
        rw [List.drop_drop]
        congr 2
        have hshift_mul : 2 ^ peakH = 2 ^ (peakH - targetH - m) * 2 ^ (targetH + m) := by
          rw [← Nat.pow_add, show peakH - targetH - m + (targetH + m) = peakH by omega]
        rw [hpar]
        set q := (subIdx - 2 ^ (peakH - targetH)) / 2 ^ m
        by_cases hp0 : q % 2 = 0
        · rw [ite_eq_left hp0, ite_eq_left hp0, hq_shift, hshift_mul, ← Nat.add_mul]
          congr 1; exact congrArg (· * 2 ^ (targetH + m)) (by omega)
        · rw [ite_eq_right hp0, ite_eq_right hp0, hq_shift, hshift_mul, ← Nat.add_mul]
          have hpos_q : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => hp0 (by simp [hq0])
          congr 1
          exact congrArg (· * 2 ^ (targetH + m))
            (by rw [Nat.add_comm q _, Nat.add_sub_assoc hpos_q])
      · have hmeq : m = peakH - targetH := by omega
        subst hmeq
        rw [List.getElem_append_right (by rw [length_mmrPerfectSubtreePath])]
        simp only [length_mmrPerfectSubtreePath, Nat.sub_self, List.getElem_cons_zero]
        have hc1 : subIdx / 2 ^ (peakH - targetH) = 1 := by
          have hpos := Nat.two_pow_pos (peakH - targetH)
          exact le_antisymm
            (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega)))
            ((Nat.le_div_iff_mul_le hpos).mpr (by omega))
        simp only [hc1, show (1 : ℕ) % 2 = 0 ↔ False by decide, ↓reduceIte, Nat.sub_self,
          Nat.zero_mul, List.drop_zero, show targetH + (peakH - targetH) = peakH by omega]

private theorem mmrLevelStep_path_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH targetH subIdx : ℕ} {xs : List (List UInt8)}
    (hle : targetH ≤ peakH) (hsub : subIdx < 2 ^ (peakH - targetH)) (hx : xs.length = 2 ^ peakH) :
    ((mmrLevelStep H toBytes targetH)^[peakH] ⟨0, subIdx, xs.map (leafHash H), []⟩).path =
      mmrPerfectSubtreePath H toBytes peakH targetH subIdx xs := by
  obtain ⟨_, _, _, hPlen, hPget⟩ :=
    mmrLevelStep_iter_invariants H toBytes targetH subIdx xs peakH
  apply List.ext_getElem
  · rw [hPlen, length_mmrPerfectSubtreePath]
  · intro m h1 h2
    have hm : m < peakH - targetH := by omega
    rw [hPget m hm,
      mmrPerfectSubtreePath_getElem H toBytes peakH targetH subIdx xs hle hsub hx m hm]
    obtain ⟨hlen_m, hget_m⟩ := mmrLevelHashes_spec H toBytes hx (targetH + m) (by omega)
    have hc_lt : subIdx / 2 ^ m < 2 ^ (peakH - (targetH + m)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show peakH - (targetH + m) + m = peakH - targetH by omega]
      exact hsub
    have hsib_lt := sibIdx_lt_two_pow (by omega : 1 ≤ peakH - (targetH + m)) hc_lt
    rw [List.getD_eq_getElem _ _ (hlen_m.symm ▸ hsib_lt), hget_m _ hsib_lt]

private theorem computableInPolyTime_mmrPairLevel {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : (Param × ℕ) × List D => mmrPairLevel (byteHash H p.1.1) toBytes p.1.2 p.2)
      (encProd (encProd encParam encUnary) (encList encD)) (encList encD) := by
  have hlen : ComputableInPolyTime (fun p : (Param × ℕ) × List D => p.2.length / 2)
      (encProd (encProd encParam encUnary) (encList encD)) encUnary := by realize_ppt
  have hnil : ComputableInPolyTime (fun q : ((Param × ℕ) × List D) × ℕ => byteHash H q.1.1.1 [])
      (encProd (encProd (encProd encParam encUnary) (encList encD)) encUnary) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt) (.const [])
  have hl : ComputableInPolyTime
      (fun q : ((Param × ℕ) × List D) × ℕ => q.1.2.getD (2 * q.2) (byteHash H q.1.1.1 []))
      (encProd (encProd (encProd encParam encUnary) (encList encD)) encUnary) encD :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) hnil
  have hr : ComputableInPolyTime
      (fun q : ((Param × ℕ) × List D) × ℕ => q.1.2.getD (2 * q.2 + 1) (byteHash H q.1.1.1 []))
      (encProd (encProd (encProd encParam encUnary) (encList encD)) encUnary) encD :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) hnil
  have hbody := computableInPolyTime_mmrNodeHash hH htoBytes
    (encIn := encProd (encProd (encProd encParam encUnary) (encList encD)) encUnary)
    (d := fun q => q.1.1.1) (h := fun q => q.1.1.2) (by realize_ppt) (by realize_ppt) hl hr
  exact ComputableInPolyTime.listTabulate hlen hbody

private structure MMRLevelIn (Param : Type) where
  param : Param
  peakH : ℕ
  targetH : ℕ
  subIdx : ℕ
  xs : List (List UInt8)

private enc_structure encMMRLevelIn (Param : Type) (encParam : Param ↪ List Bool) :
    MMRLevelIn Param where
  param : encParam, peakH : encUnary, targetH : encUnary, subIdx : encUnary,
  xs : (encList encUInt8List)

private theorem computableInPolyTime_mmrLevelStep {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × ℕ) × MMRLevelState D =>
        mmrLevelStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam encUnary) (encMMRLevelState D encD))
      (encMMRLevelState D encD) := by
  have hpair := computableInPolyTime_mmrPairLevel hH htoBytes
  have hnext := hpair.comp
    (encIn := encProd (encProd encParam encUnary) (encMMRLevelState D encD))
    (g := fun q : (Param × ℕ) × MMRLevelState D => ((q.1.1, q.2.curH + 1), q.2.hs))
    (by realize_ppt)
  have hnil : ComputableInPolyTime
      (fun q : (Param × ℕ) × MMRLevelState D => byteHash H q.1.1 [])
      (encProd (encProd encParam encUnary) (encMMRLevelState D encD)) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt) (.const [])
  have hsib : ComputableInPolyTime
      (fun q : (Param × ℕ) × MMRLevelState D =>
        q.2.hs.getD (if q.2.curIdx % 2 = 0 then q.2.curIdx + 1 else q.2.curIdx - 1)
          (byteHash H q.1.1 []))
      (encProd (encProd encParam encUnary) (encMMRLevelState D encD)) encD :=
    ComputableInPolyTime.listGetD_dyn (by realize_ppt) (by realize_ppt) hnil
  have _ := hnext; have _ := hsib
  realize_ppt [mmrLevelStep]

private theorem computableInPolyTime_mmrLevelIter {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : MMRLevelIn Param =>
        (mmrLevelStep (byteHash H x.param) toBytes x.targetH)^[x.peakH]
          ⟨0, x.subIdx, x.xs.map (leafHash (byteHash H x.param)), []⟩)
      (encMMRLevelIn Param encParam) (encMMRLevelState D encD) := by
  obtain ⟨poly, hpoly⟩ := hDlen
  have hleaf : ComputableInPolyTime
      (fun p : Param × List UInt8 => leafHash (byteHash H p.1) p.2)
      (encProd encParam encUInt8List) encD :=
    computableInPolyTime_byteHash hH (.fst _ _) (computableInPolyTime_leafHashInput (.snd _ _))
  have hinitHs : ComputableInPolyTime
      (fun x : MMRLevelIn Param => x.xs.map (leafHash (byteHash H x.param)))
      (encMMRLevelIn Param encParam) (encList encD) := by
    have _ := hleaf; realize_ppt
  have hinit := encMMRLevelState_mk_polyTime D encD
    (encIn := encMMRLevelIn Param encParam)
    (x0 := fun _ => 0) (x1 := fun x => x.subIdx)
    (x2 := fun x => x.xs.map (leafHash (byteHash H x.param))) (x3 := fun _ => [])
    (.const 0) (by realize_ppt) hinitHs (.const [])
  refine (ComputableInPolyTime.iterateWith_spec
    (encIn := encMMRLevelIn Param encParam) (encPar := encProd encParam encUnary)
    (encState := encMMRLevelState D encD)
    (par := fun x => (x.param, x.targetH)) (count := fun x => x.peakH)
    (init := fun x => ⟨0, x.subIdx, x.xs.map (leafHash (byteHash H x.param)), []⟩)
    (step := fun p st => mmrLevelStep (byteHash H p.1) toBytes p.2 st)
    (by realize_ppt) (by realize_ppt) hinit (computableInPolyTime_mmrLevelStep hH htoBytes)
    (fun x i st =>
      st.curH = i ∧ st.curIdx ≤ x.subIdx ∧ st.hs.length ≤ x.xs.length ∧ st.path.length ≤ i ∧
      (∀ d ∈ st.hs, (encD d).length ≤ poly.eval (encParam x.param).length) ∧
      (∀ d ∈ st.path, (encD d).length ≤ poly.eval (encParam x.param).length))
    (fun x => ⟨rfl, le_rfl, by simp, Nat.zero_le _,
      fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hpoly x.param _, by simp⟩)
    (fun x i st hi hinv => by
      obtain ⟨hH, hIdx, hHs, hPl, hD1, hD2⟩ := hinv
      have hpairMem : ∀ d ∈ mmrPairLevel (byteHash H x.param) toBytes (st.curH + 1) st.hs,
          (encD d).length ≤ poly.eval (encParam x.param).length := by
        intro d hd
        simp only [mmrPairLevel, List.mem_map] at hd
        obtain ⟨_, _, rfl⟩ := hd
        exact hpoly x.param _
      unfold mmrLevelStep
      dsimp only
      by_cases hlt : st.curH < x.targetH
      · rw [ite_eq_left hlt]
        dsimp only
        exact ⟨by omega, hIdx, by rw [length_mmrPairLevel]; omega, by omega, hpairMem, hD2⟩
      · rw [ite_eq_right hlt]
        dsimp only
        refine ⟨by omega, (Nat.div_le_self _ _).trans hIdx,
          by rw [length_mmrPairLevel]; omega, by simp; omega, hpairMem, fun d hd => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd' | rfl
        · exact hD2 d hd'
        · set sIdx := if st.curIdx % 2 = 0 then st.curIdx + 1 else st.curIdx - 1
          by_cases hltS : sIdx < st.hs.length
          · rw [List.getD_eq_getElem _ _ hltS]
            exact hD1 _ (List.getElem_mem hltS)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hltS)]
            exact hpoly x.param _)
    (size := fun x => 2 * x.peakH + 2 * x.subIdx + 4 +
      (2 * x.xs.length + x.peakH) * (2 * poly.eval (encParam x.param).length + 1))
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (encMMRLevelIn_param_polyTime Param encParam .id').polyBounded_length
      growth_poly [hpolyB])
    (fun x i st hi hinv => by
      obtain ⟨hH, hIdx, hHs, hPl, hD1, hD2⟩ := hinv
      have h1 := length_encList_le_mul encD hHs hD1
      have h2 := length_encList_le_mul encD (hPl.trans hi) hD2
      have hmul : (2 * x.xs.length + x.peakH) * (2 * poly.eval (encParam x.param).length + 1) =
          2 * (x.xs.length * (2 * poly.eval (encParam x.param).length + 1)) +
            x.peakH * (2 * poly.eval (encParam x.param).length + 1) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      simp only [encMMRLevelState_apply, length_encProd, encUnary_apply, List.length_replicate]
      omega)).1

private def mmrPerfectRootFast {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peakH : ℕ) (xs : List (List UInt8)) : D :=
  ((mmrLevelStep H toBytes peakH)^[peakH] ⟨0, 0, xs.map (leafHash H), []⟩).hs.headD (H [])

private theorem mmrPerfectRootFast_eq {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    {peakH : ℕ} {xs : List (List UInt8)} (hx : xs.length = 2 ^ peakH) :
    mmrPerfectRootFast H toBytes peakH xs = mmrPerfectRoot H toBytes peakH xs := by
  unfold mmrPerfectRootFast
  obtain ⟨_, _, hHs, _, _⟩ := mmrLevelStep_iter_invariants H toBytes peakH 0 xs peakH
  rw [hHs, mmrLevelHashes_headD H toBytes hx]

private theorem computableInPolyTime_mmrPerfectRootFast {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun p : (Param × ℕ) × List (List UInt8) =>
        mmrPerfectRootFast (byteHash H p.1.1) toBytes p.1.2 p.2)
      (encProd (encProd encParam encUnary) (encList encUInt8List)) encD := by
  have hiter := (computableInPolyTime_mmrLevelIter hH hDlen htoBytes).comp
    (encMMRLevelIn_mk_polyTime Param encParam
      (encIn := encProd (encProd encParam encUnary) (encList encUInt8List))
      (x0 := fun p => p.1.1) (x1 := fun p => p.1.2) (x2 := fun p => p.1.2)
      (x3 := fun _ => 0) (x4 := fun p => p.2)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (.const 0) (by realize_ppt))
  have hhs := (encMMRLevelState_hs_polyTime D encD .id').comp hiter
  have hnil : ComputableInPolyTime (fun p : (Param × ℕ) × List (List UInt8) => byteHash H p.1.1 [])
      (encProd (encProd encParam encUnary) (encList encUInt8List)) encD :=
    computableInPolyTime_byteHash hH (by realize_ppt) (.const [])
  exact ComputableInPolyTime.listHeadDWithInput hhs hnil

private def mmrSubtreePathFast {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (peakH targetH subIdx : ℕ) (xs : List (List UInt8)) : List D :=
  ((mmrLevelStep H toBytes targetH)^[peakH] ⟨0, subIdx, xs.map (leafHash H), []⟩).path

private theorem computableInPolyTime_mmrSubtreePathFast {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : MMRLevelIn Param =>
        mmrSubtreePathFast (byteHash H x.param) toBytes x.peakH x.targetH x.subIdx x.xs)
      (encMMRLevelIn Param encParam) (encList encD) :=
  (encMMRLevelState_path_polyTime D encD .id').comp
    (computableInPolyTime_mmrLevelIter hH hDlen htoBytes)

/-! ### Polynomial-time certificate for `extractMMRAscentCollision` -/

private enc_structure encAscColState (D : Type) (encD : D ↪ List Bool) :
    MMRAscentColState D where
  height : encUnary, idx : encUnary, d₁ : encD, d₂ : encD, found : encByteCollisionOption

private structure AscColIn (Param D : Type) where
  param : Param
  startH : ℕ
  idx : ℕ
  d₁ : D
  d₂ : D
  path₁ : List D
  path₂ : List D

private enc_structure encAscColIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : AscColIn Param D where
  param : encParam, startH : encUnary, idx : encUnary, d₁ : encD, d₂ : encD,
  path₁ : (encList encD), path₂ : (encList encD)

private theorem computableInPolyTime_ascColStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × MMRAscentColState D) × (D × D) =>
        mmrAscentColStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encAscColState D encD)) (encProd encD encD))
      (encAscColState D encD) := by
  let encS := encProd (encProd encParam (encAscColState D encD)) (encProd encD encD)
  have hcond : ∀ {a b : ((Param × MMRAscentColState D) × (D × D)) → D},
      ComputableInPolyTime a encS encD → ComputableInPolyTime b encS encD →
      ComputableInPolyTime
        (fun q => if q.1.2.idx % 2 = 0 then mmrNodeInput toBytes (q.1.2.height + 1) (a q) (b q)
                  else mmrNodeInput toBytes (q.1.2.height + 1) (b q) (a q)) encS encUInt8List := by
    intro a b ha hb
    have _ := computableInPolyTime_mmrNodeInput htoBytes (encIn := encS)
      (h := fun q => q.1.2.height + 1) (l := a) (r := b) (by realize_ppt) ha hb
    have _ := computableInPolyTime_mmrNodeInput htoBytes (encIn := encS)
      (h := fun q => q.1.2.height + 1) (l := b) (r := a) (by realize_ppt) hb ha
    realize_ppt
  have hu1 := hcond (a := fun q => q.1.2.d₁) (b := fun q => q.2.1) (by realize_ppt) (by realize_ppt)
  have hu2 := hcond (a := fun q => q.1.2.d₂) (b := fun q => q.2.2) (by realize_ppt) (by realize_ppt)
  have hn1 := computableInPolyTime_byteHash hH (encIn := encS) (d := fun q => q.1.1)
    (by realize_ppt) hu1
  have hn2 := computableInPolyTime_byteHash hH (encIn := encS) (d := fun q => q.1.1)
    (by realize_ppt) hu2
  have _ := hu1
  have _ := hu2
  have _ := hn1
  have _ := hn2
  realize_ppt [mmrAscentColStep]

private theorem ascColStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly qBytes : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hqBytes : ∀ a, (encUInt8List (toBytes a)).length ≤ qBytes.eval (encD a).length)
    (x : AscColIn Param D) (i : ℕ) (st : ℕ × MMRAscentColState D)
    (hi : i < (x.path₁.zip x.path₂).length)
    (hinv :
      let B := max (poly.eval (encParam x.param).length)
        ((encD x.d₁).length + (encD x.d₂).length +
          (encList encD x.path₁).length + (encList encD x.path₂).length)
      let U := 8 * (x.startH + x.path₁.length + 2) + 2 * qBytes.eval B + 16
      st.1 = i ∧ st.2.height ≤ x.startH + i ∧ st.2.idx ≤ x.idx ∧
      (encD st.2.d₁).length ≤ B ∧ (encD st.2.d₂).length ≤ B ∧
      match st.2.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U) :
    let B := max (poly.eval (encParam x.param).length)
      ((encD x.d₁).length + (encD x.d₂).length +
        (encList encD x.path₁).length + (encList encD x.path₂).length)
    let U := 8 * (x.startH + x.path₁.length + 2) + 2 * qBytes.eval B + 16
    let st' := (st.1 + 1, mmrAscentColStep (byteHash H x.param) toBytes st.2
      ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)))
    st'.1 = i + 1 ∧ st'.2.height ≤ x.startH + (i + 1) ∧ st'.2.idx ≤ x.idx ∧
    (encD st'.2.d₁).length ≤ B ∧ (encD st'.2.d₂).length ≤ B ∧
    match st'.2.found with
    | none => True
    | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U := by
  dsimp only at hinv ⊢
  obtain ⟨h1, hH, hIdx, hd1, hd2, hfd⟩ := hinv
  have hzi_lt : st.1 < (x.path₁.zip x.path₂).length := by omega
  have hmem : (x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂) ∈ x.path₁.zip x.path₂ := by
    rw [List.getD_eq_getElem _ _ hzi_lt]
    exact List.getElem_mem hzi_lt
  set B := max (poly.eval (encParam x.param).length)
    ((encD x.d₁).length + (encD x.d₂).length +
      (encList encD x.path₁).length + (encList encD x.path₂).length)
  have hs1 : (encD ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)).1).length ≤ B :=
    (SizedListEncoding.length_elem_le (encA := encD) (encL := encList encD) x.path₁ _
      (List.of_mem_zip hmem).1).trans ((by omega : _ ≤ _).trans (le_max_right _ _))
  have hs2 : (encD ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)).2).length ≤ B :=
    (SizedListEncoding.length_elem_le (encA := encD) (encL := encList encD) x.path₂ _
      (List.of_mem_zip hmem).2).trans ((by omega : _ ≤ _).trans (le_max_right _ _))
  unfold mmrAscentColStep
  by_cases hsome : st.2.found.isSome = true
  · rw [ite_eq_left hsome]
    exact ⟨by omega, by omega, hIdx, hd1, hd2, hfd⟩
  · rw [ite_eq_right hsome]
    dsimp only
    refine ⟨by omega, by omega, (Nat.div_le_self _ _).trans hIdx,
      (hpoly x.param _).trans (le_max_left _ _),
      (hpoly x.param _).trans (le_max_left _ _), ?_⟩
    have hlenZ : (x.path₁.zip x.path₂).length ≤ x.path₁.length := by
      rw [List.length_zip]
      exact Nat.min_le_left _ _
    have hnat := length_encUInt8List_encNatBytes_le (st.2.height + 1)
    have hb1 := (hqBytes st.2.d₁).trans (Polynomial.eval_mono qBytes hd1)
    have hb2 := (hqBytes st.2.d₂).trans (Polynomial.eval_mono qBytes hd2)
    have hb3 := (hqBytes ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)).1).trans
      (Polynomial.eval_mono qBytes hs1)
    have hb4 := (hqBytes ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)).2).trans
      (Polynomial.eval_mono qBytes hs2)
    by_cases hev : st.2.idx % 2 = 0 <;> simp only [hev, ↓reduceIte] <;> split_ifs
    · simp only [mmrNodeInput, encUInt8List_cons, encUInt8List_append, List.length_append,
        length_encUInt8]
      omega
    · trivial
    · simp only [mmrNodeInput, encUInt8List_cons, encUInt8List_append, List.length_append,
        length_encUInt8]
      omega
    · trivial

private theorem ascColIter_eq_foldl {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (startH idx : ℕ) (d₁ d₂ : D) (ps : List (D × D)) :
    ∀ k ≤ ps.length,
      ((fun st : ℕ × MMRAscentColState D =>
        (st.1 + 1, mmrAscentColStep H toBytes st.2 (ps.getD st.1 (st.2.d₁, st.2.d₂))))^[k]
        (0, ⟨startH, idx, d₁, d₂, none⟩)).2 =
      (ps.take k).foldl (mmrAscentColStep H toBytes) ⟨startH, idx, d₁, d₂, none⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply']
    have hfst : ((fun st : ℕ × MMRAscentColState D =>
        (st.1 + 1, mmrAscentColStep H toBytes st.2 (ps.getD st.1 (st.2.d₁, st.2.d₂))))^[k]
        (0, ⟨startH, idx, d₁, d₂, none⟩)).1 = k := by
      clear hk
      induction k with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        dsimp only
        omega
    dsimp only
    rw [hfst, ascColIter_eq_foldl H toBytes startH idx d₁ d₂ ps k (by omega),
      List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem _ _ (by omega),
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `extractMMRAscentCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRAscentCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {startH idx : γ → ℕ} {d₁ d₂ : γ → D} {path₁ path₂ : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hstartH : ComputableInPolyTime startH encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd₁ : ComputableInPolyTime d₁ encIn encD)
    (hd₂ : ComputableInPolyTime d₂ encIn encD)
    (hp₁ : ComputableInPolyTime path₁ encIn (encList encD))
    (hp₂ : ComputableInPolyTime path₂ encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractMMRAscentCollision (byteHash H (d x)) toBytes
        (startH x) (idx x) (d₁ x) (d₂ x) (path₁ x) (path₂ x))
      encIn encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨qBytes, hqBytes⟩ := htoBytes.polyBounded_length.exists_polynomial
  let encI := encAscColIn Param encParam D encD
  let encP := encProd encParam (encList (encProd encD encD))
  let encSt := encProd encUnary (encAscColState D encD)
  let B := fun x : AscColIn Param D =>
    max (poly.eval (encParam x.param).length)
      ((encD x.d₁).length + (encD x.d₂).length +
        (encList encD x.path₁).length + (encList encD x.path₂).length)
  let U := fun x : AscColIn Param D =>
    8 * (x.startH + x.path₁.length + 2) + 2 * qBytes.eval (B x) + 16
  have hstepIter : ComputableInPolyTime
      (fun q : (Param × List (D × D)) × (ℕ × MMRAscentColState D) =>
        (q.2.1 + 1, mmrAscentColStep (byteHash H q.1.1) toBytes q.2.2
          (q.1.2.getD q.2.1 (q.2.2.d₁, q.2.2.d₂)))) (encProd encP encSt) encSt := by
    have hget := ComputableInPolyTime.listGetD_dyn (encIn := encProd encP encSt)
      (list := fun q => q.1.2) (index := fun q => q.2.1) (by realize_ppt) (by realize_ppt)
      (by realize_ppt : ComputableInPolyTime (fun q => (q.2.2.d₁, q.2.2.d₂))
        (encProd encP encSt) (encProd encD encD))
    have _ := (computableInPolyTime_ascColStep hH htoBytes).comp (encIn := encProd encP encSt)
      (g := fun q : (Param × List (D × D)) × (ℕ × MMRAscentColState D) =>
        ((q.1.1, q.2.2), q.1.2.getD q.2.1 (q.2.2.d₁, q.2.2.d₂))) (by
        have _ := hget
        realize_ppt)
    realize_ppt
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encI) (encPar := encP) (encState := encSt)
    (par := fun x => (x.param, x.path₁.zip x.path₂))
    (count := fun x => (x.path₁.zip x.path₂).length)
    (init := fun x => (0, ⟨x.startH, x.idx, x.d₁, x.d₂, none⟩))
    (step := fun p st => (st.1 + 1, mmrAscentColStep (byteHash H p.1) toBytes st.2
      (p.2.getD st.1 (st.2.d₁, st.2.d₂))))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hstepIter
    (fun x i st =>
      st.1 = i ∧ st.2.height ≤ x.startH + i ∧ st.2.idx ≤ x.idx ∧
      (encD st.2.d₁).length ≤ B x ∧ (encD st.2.d₂).length ≤ B x ∧
      match st.2.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x)
    (fun x => ⟨rfl, le_rfl, le_rfl,
      (by omega : (encD x.d₁).length ≤ _).trans (le_max_right _ _),
      (by omega : (encD x.d₂).length ≤ _).trans (le_max_right _ _), trivial⟩)
    (fun x i st hi hinv => ascColStep_inv hpoly hqBytes x i st hi hinv)
    (size := fun x => 4 * x.path₁.length + 2 * x.startH + 2 * x.idx + 4 * B x + 3 * U x + 20)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (encAscColIn_param_polyTime Param encParam D encD .id').polyBounded_length
      have hsB : PolyBounded (fun x => (encI x).length) (fun x => x.startH) := by
        simpa only [encI, encUnary_apply, List.length_replicate] using
          (encAscColIn_startH_polyTime Param encParam D encD .id').polyBounded_length
      have hiB : PolyBounded (fun x => (encI x).length) (fun x => x.idx) := by
        simpa only [encI, encUnary_apply, List.length_replicate] using
          (encAscColIn_idx_polyTime Param encParam D encD .id').polyBounded_length
      have hp1L : PolyBounded (fun x => (encI x).length) (fun x => x.path₁.length) := by
        have hlen1 : ComputableInPolyTime (fun x : AscColIn Param D => x.path₁.length)
            encI encUnary := by realize_ppt
        simpa only [encI, encUnary_apply, List.length_replicate] using hlen1.polyBounded_length
      have hB : PolyBounded (fun x => (encI x).length) B := by
        dsimp only [B]
        growth_poly [hpolyB,
          (encAscColIn_d₁_polyTime Param encParam D encD .id').polyBounded_length,
          (encAscColIn_d₂_polyTime Param encParam D encD .id').polyBounded_length,
          (encAscColIn_path₁_polyTime Param encParam D encD .id').polyBounded_length,
          (encAscColIn_path₂_polyTime Param encParam D encD .id').polyBounded_length]
      have hU : PolyBounded (fun x => (encI x).length) U := by
        dsimp only [U]
        growth_poly [hsB, hp1L, PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval qBytes) hB]
      growth_poly [hp1L, hsB, hiB, hB, hU])
    (fun x i st hi hinv => by
      obtain ⟨h1, hH, hIdx, hd1, hd2, hfd⟩ := hinv
      have hlenZ : (x.path₁.zip x.path₂).length ≤ x.path₁.length := by
        rw [List.length_zip]
        exact Nat.min_le_left _ _
      have hfdLen : (encByteCollisionOption st.2.found).length ≤ 3 * U x + 4 := by
        cases hopt : st.2.found with
        | none => simp [encByteCollisionOption, encSilentOption_none]
        | some uv =>
          rw [hopt] at hfd
          have ⟨ha, hb⟩ := hfd
          enc_len
      simp only [encSt, length_encProd, encAscColState_apply, encUnary_apply, List.length_replicate]
      omega)).1
  have hmain : ComputableInPolyTime
      (fun x : AscColIn Param D =>
        extractMMRAscentCollision (byteHash H x.param) toBytes
          x.startH x.idx x.d₁ x.d₂ x.path₁ x.path₂) encI encByteCollisionOption :=
    ((encAscColState_found_polyTime D encD .id').comp
      ((ComputableInPolyTime.snd encUnary (encAscColState D encD)).comp hiter)).of_enc_eq
      fun x => by
      apply congrArg encByteCollisionOption
      dsimp only [Function.comp_apply]
      rw [ascColIter_eq_foldl (byteHash H x.param) toBytes _ _ _ _ _ _ le_rfl, List.take_length]
      rfl
  exact hmain.comp (encAscColIn_mk_polyTime Param encParam D encD hd hstartH hidx hd₁ hd₂ hp₁ hp₂)

/-! ### Polynomial-time certificate for `extractMMRPerfectLeafCollision` on power-of-two slices -/

private def mmrPerfLeafStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8)
    (st : Option (List UInt8 × List UInt8) ⊕ (ℕ × List (List UInt8) × List (List UInt8))) :
    Option (List UInt8 × List UInt8) ⊕ (ℕ × List (List UInt8) × List (List UInt8)) :=
  st.elim Sum.inl fun s =>
    if s.1 = 0 then
      let u := leafHashInput (s.2.1.getD 0 [])
      let v := leafHashInput (s.2.2.getD 0 [])
      Sum.inl (if u ≠ v ∧ H u = H v then some (u, v) else none)
    else
      let half := cappedTwoPow (s.1 - 1) s.2.1.length
      let xl := s.2.1.take half
      let xr := s.2.1.drop half
      let yl := s.2.2.take half
      let yr := s.2.2.drop half
      let u := mmrNodeInput toBytes s.1
        (mmrPerfectRootFast H toBytes (s.1 - 1) xl) (mmrPerfectRootFast H toBytes (s.1 - 1) xr)
      let v := mmrNodeInput toBytes s.1
        (mmrPerfectRootFast H toBytes (s.1 - 1) yl) (mmrPerfectRootFast H toBytes (s.1 - 1) yr)
      if u ≠ v then
        Sum.inl (if H u = H v then some (u, v) else none)
      else if xl ≠ yl then Sum.inr (s.1 - 1, xl, yl)
      else Sum.inr (s.1 - 1, xr, yr)

private theorem mmrPerfLeafStep_iter_inl {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (k : ℕ) (opt : Option (List UInt8 × List UInt8)) :
    (mmrPerfLeafStep H toBytes)^[k] (Sum.inl opt) = Sum.inl opt := by
  induction k with
  | zero => rfl
  | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm

private theorem mmrPerfLeafStep_iter_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (h : ℕ) (xs ys : List (List UInt8)),
      xs.length = 2 ^ h → ys.length = 2 ^ h →
      (mmrPerfLeafStep H toBytes)^[h + 1] (Sum.inr (h, xs, ys)) =
        Sum.inl (extractMMRPerfectLeafCollision H toBytes h xs ys)
  | 0, xs, ys, _, _ => by
    simp [mmrPerfLeafStep, extractMMRPerfectLeafCollision]
  | h + 1, xs, ys, hx, hy => by
    have hpow_le : 2 ^ h ≤ xs.length := by
      rw [hx]; exact Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ h)
    have hhalf : cappedTwoPow h xs.length = 2 ^ h := cappedTwoPow_eq hpow_le
    have hxl : (xs.take (2 ^ h)).length = 2 ^ h := by
      rw [List.length_take, Nat.min_eq_left hpow_le]
    have hxr : (xs.drop (2 ^ h)).length = 2 ^ h := by
      rw [List.length_drop, hx, Nat.pow_succ']; omega
    have hyl : (ys.take (2 ^ h)).length = 2 ^ h := by
      rw [List.length_take, hy, Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ h))]
    have hyr : (ys.drop (2 ^ h)).length = 2 ^ h := by
      rw [List.length_drop, hy, Nat.pow_succ']; omega
    rw [Function.iterate_succ_apply, mmrPerfLeafStep]
    simp only [Sum.elim_inr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hhalf,
      mmrPerfectRootFast_eq H toBytes hxl, mmrPerfectRootFast_eq H toBytes hxr,
      mmrPerfectRootFast_eq H toBytes hyl, mmrPerfectRootFast_eq H toBytes hyr]
    unfold extractMMRPerfectLeafCollision
    dsimp only
    by_cases huv :
        mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h (xs.take (2 ^ h)))
            (mmrPerfectRoot H toBytes h (xs.drop (2 ^ h))) ≠
          mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h (ys.take (2 ^ h)))
            (mmrPerfectRoot H toBytes h (ys.drop (2 ^ h)))
    · rw [ite_eq_left huv, ite_eq_left huv, mmrPerfLeafStep_iter_inl]
    · rw [ite_eq_right huv, ite_eq_right huv]
      by_cases hneL : xs.take (2 ^ h) ≠ ys.take (2 ^ h)
      · rw [ite_eq_left hneL, ite_eq_left hneL]
        exact mmrPerfLeafStep_iter_eq H toBytes h _ _ hxl hyl
      · rw [ite_eq_right hneL, ite_eq_right hneL]
        exact mmrPerfLeafStep_iter_eq H toBytes h _ _ hxr hyr

private def extractMMRPerfectLeafCollisionFast {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (h : ℕ) (xs ys : List (List UInt8)) :
    Option (List UInt8 × List UInt8) :=
  ((mmrPerfLeafStep H toBytes)^[h + 1] (Sum.inr (h, xs, ys))).elim id (fun _ => none)

private theorem computableInPolyTime_mmrPerfLeafStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : Param × (Option (List UInt8 × List UInt8) ⊕
          (ℕ × List (List UInt8) × List (List UInt8))) =>
        mmrPerfLeafStep (byteHash H q.1) toBytes q.2)
      (encProd encParam (encSum encByteCollisionOption
        (encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List)))))
      (encSum encByteCollisionOption
        (encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List)))) := by
  let S := ℕ × List (List UInt8) × List (List UInt8)
  let encS := encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List))
  let encQ := encProd encParam encS
  let encOut := encSum encByteCollisionOption encS
  have hroot := computableInPolyTime_mmrPerfectRootFast hH hDlen htoBytes
  have hbranch0 : ComputableInPolyTime
      (fun q : Param × S =>
        let u := leafHashInput (q.2.2.1.getD 0 [])
        let v := leafHashInput (q.2.2.2.getD 0 [])
        (Sum.inl (if u ≠ v ∧ byteHash H q.1 u = byteHash H q.1 v then some (u, v) else none) :
          Option (List UInt8 × List UInt8) ⊕ S)) encQ encOut := by
    have hl0 := computableInPolyTime_leafHashInput (encIn := encQ)
      (f := fun q => q.2.2.1.getD 0 []) (by realize_ppt)
    have hr0 := computableInPolyTime_leafHashInput (encIn := encQ)
      (f := fun q => q.2.2.2.getD 0 []) (by realize_ppt)
    have hHl0 := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1)
      (by realize_ppt) hl0
    have hHr0 := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1)
      (by realize_ppt) hr0
    realize_ppt
  have hbranchPos : ComputableInPolyTime
      (fun q : Param × S =>
        let half := cappedTwoPow (q.2.1 - 1) q.2.2.1.length
        let xl := q.2.2.1.take half
        let xr := q.2.2.1.drop half
        let yl := q.2.2.2.take half
        let yr := q.2.2.2.drop half
        let u := mmrNodeInput toBytes q.2.1
          (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) xl)
          (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) xr)
        let v := mmrNodeInput toBytes q.2.1
          (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) yl)
          (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) yr)
        if u ≠ v then
          Sum.inl (if byteHash H q.1 u = byteHash H q.1 v then some (u, v) else none)
        else if xl ≠ yl then Sum.inr (q.2.1 - 1, xl, yl)
        else Sum.inr (q.2.1 - 1, xr, yr)) encQ encOut := by
    let half : Param × S → ℕ := fun q => cappedTwoPow (q.2.1 - 1) q.2.2.1.length
    have hhalf : ComputableInPolyTime half encQ encUnary := computableInPolyTime_cappedTwoPow.comp
      (encIn := encQ) (g := fun q : Param × S => (q.2.1 - 1, q.2.2.1.length)) (by realize_ppt)
    have hxl : ComputableInPolyTime (fun q : Param × S => q.2.2.1.take (half q)) encQ
        (encList encUInt8List) := by realize_ppt
    have hxr : ComputableInPolyTime (fun q : Param × S => q.2.2.1.drop (half q)) encQ
        (encList encUInt8List) := by realize_ppt
    have hyl : ComputableInPolyTime (fun q : Param × S => q.2.2.2.take (half q)) encQ
        (encList encUInt8List) := by realize_ppt
    have hyr : ComputableInPolyTime (fun q : Param × S => q.2.2.2.drop (half q)) encQ
        (encList encUInt8List) := by realize_ppt
    have hrl1 := hroot.comp (encIn := encQ) (g := fun q : Param × S =>
      ((q.1, q.2.1 - 1), q.2.2.1.take (half q))) (by realize_ppt)
    have hrr1 := hroot.comp (encIn := encQ) (g := fun q : Param × S =>
      ((q.1, q.2.1 - 1), q.2.2.1.drop (half q))) (by realize_ppt)
    have hrl2 := hroot.comp (encIn := encQ) (g := fun q : Param × S =>
      ((q.1, q.2.1 - 1), q.2.2.2.take (half q))) (by realize_ppt)
    have hrr2 := hroot.comp (encIn := encQ) (g := fun q : Param × S =>
      ((q.1, q.2.1 - 1), q.2.2.2.drop (half q))) (by realize_ppt)
    have hu := computableInPolyTime_mmrNodeInput htoBytes (h := fun q : Param × S => q.2.1)
      (by realize_ppt) hrl1 hrr1
    have hv := computableInPolyTime_mmrNodeInput htoBytes (h := fun q : Param × S => q.2.1)
      (by realize_ppt) hrl2 hrr2
    have hHu := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1) (by realize_ppt) hu
    have hHv := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1) (by realize_ppt) hv
    let uFn : Param × S → List UInt8 := fun q => mmrNodeInput toBytes q.2.1
      (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) (q.2.2.1.take (half q)))
      (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) (q.2.2.1.drop (half q)))
    let vFn : Param × S → List UInt8 := fun q => mmrNodeInput toBytes q.2.1
      (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) (q.2.2.2.take (half q)))
      (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) (q.2.2.2.drop (half q)))
    have hcol : ComputableInPolyTime (fun q : Param × S =>
        (Sum.inl (if byteHash H q.1 (uFn q) = byteHash H q.1 (vFn q) then
          some (uFn q, vFn q) else none) : Option (List UInt8 × List UInt8) ⊕ S)) encQ encOut := by
      realize_ppt
    have hrec : ComputableInPolyTime (fun q : Param × S =>
        (if q.2.2.1.take (half q) ≠ q.2.2.2.take (half q) then
          Sum.inr (q.2.1 - 1, q.2.2.1.take (half q), q.2.2.2.take (half q))
        else Sum.inr (q.2.1 - 1, q.2.2.1.drop (half q), q.2.2.2.drop (half q)) :
          Option (List UInt8 × List UInt8) ⊕ S)) encQ encOut := by realize_ppt
    have hne : ComputableInPolyTime (fun q : Param × S => decide (uFn q ≠ vFn q)) encQ encBool := by
      realize_ppt
    exact (ComputableInPolyTime.ite' hne hcol hrec).of_enc_eq fun q => by
      dsimp only [uFn, vFn, half]
      simp only [decide_eq_true_eq]
  have hbranch : ComputableInPolyTime
      (fun q : Param × S => mmrPerfLeafStep (byteHash H q.1) toBytes (Sum.inr q.2))
      encQ encOut := by
    have hz : ComputableInPolyTime (fun q : Param × S => decide (q.2.1 = 0)) encQ encBool := by
      realize_ppt
    exact (ComputableInPolyTime.ite' hz hbranch0 hbranchPos).of_enc_eq fun q => by
      unfold mmrPerfLeafStep
      simp only [Sum.elim_inr, decide_eq_true_eq]
  have hleft : ComputableInPolyTime
      (fun p : Param × Option (List UInt8 × List UInt8) =>
        (Sum.inl p.2 : Option (List UInt8 × List UInt8) ⊕ S))
      (encProd encParam encByteCollisionOption) encOut := by realize_ppt
  exact (ComputableInPolyTime.sumElimSnd
    (left := fun (_ : Param) opt => (Sum.inl opt : Option (List UInt8 × List UInt8) ⊕ S))
    (right := fun d s => mmrPerfLeafStep (byteHash H d) toBytes (Sum.inr s))
    hleft hbranch).of_enc_eq fun q => by rcases q with ⟨d, s | r⟩ <;> rfl

private theorem mmrPerfectRootFast_encLen_le {Param D : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8} {poly : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (d : Param) (k : ℕ) (l : List (List UInt8)) :
    (encD (mmrPerfectRootFast (byteHash H d) toBytes k l)).length ≤
      poly.eval (encParam d).length := by
  unfold mmrPerfectRootFast
  obtain ⟨_, _, hHs, _, _⟩ := mmrLevelStep_iter_invariants (byteHash H d) toBytes k 0 l k
  rw [hHs]
  have hall : ∀ m (y : D), y ∈ mmrLevelHashes (byteHash H d) toBytes l m →
      (encD y).length ≤ poly.eval (encParam d).length := by
    intro m
    induction m with
    | zero => intro y hy; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; exact hpoly d _
    | succ m _ =>
      intro y hy
      simp only [mmrLevelHashes, mmrPairLevel, List.mem_map] at hy
      obtain ⟨_, _, rfl⟩ := hy
      exact hpoly d _
  cases hcur : mmrLevelHashes (byteHash H d) toBytes l k with
  | nil => exact hpoly d _
  | cons a _ => exact hall k a (by simp [hcur])

private theorem mmrPerfLeafStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly qBytes : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hqBytes : ∀ a, (encUInt8List (toBytes a)).length ≤ qBytes.eval (encD a).length)
    (x : Param × (ℕ × List (List UInt8) × List (List UInt8)))
    (st : Option (List UInt8 × List UInt8) ⊕ (ℕ × List (List UInt8) × List (List UInt8)))
    (hinv :
      let U := 8 * (x.2.1 + 2) + 2 * qBytes.eval (poly.eval (encParam x.1).length) +
        (encList encUInt8List x.2.2.1).length + (encList encUInt8List x.2.2.2).length + 16
      match st with
      | Sum.inl none => True
      | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U
      | Sum.inr (k, xs, ys) =>
        k ≤ x.2.1 ∧
        (encList encUInt8List xs).length ≤ (encList encUInt8List x.2.2.1).length ∧
        (encList encUInt8List ys).length ≤ (encList encUInt8List x.2.2.2).length) :
    let U := 8 * (x.2.1 + 2) + 2 * qBytes.eval (poly.eval (encParam x.1).length) +
      (encList encUInt8List x.2.2.1).length + (encList encUInt8List x.2.2.2).length + 16
    match mmrPerfLeafStep (byteHash H x.1) toBytes st with
    | Sum.inl none => True
    | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U
    | Sum.inr (k, xs, ys) =>
      k ≤ x.2.1 ∧
      (encList encUInt8List xs).length ≤ (encList encUInt8List x.2.2.1).length ∧
      (encList encUInt8List ys).length ≤ (encList encUInt8List x.2.2.2).length := by
  dsimp only at hinv ⊢
  cases st with
  | inl opt => exact hinv
  | inr s =>
    rcases s with ⟨k, xs, ys⟩
    dsimp only at hinv
    unfold mmrPerfLeafStep
    simp only [Sum.elim_inr]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
      split_ifs
      · have hget0 : ∀ (zs : List (List UInt8)) (m : ℕ),
            (encList encUInt8List zs).length ≤ m → (encUInt8List (zs.getD 0 [])).length ≤ m := by
          intro zs m hzm
          cases zs with
          | nil => simp [encUInt8List_nil]
          | cons a _ =>
            exact (SizedListEncoding.length_elem_le (encA := encUInt8List)
              (encL := encList encUInt8List) _ a (by simp)).trans hzm
        have hx0 := hget0 xs _ hinv.2.1
        have hy0 := hget0 ys _ hinv.2.2
        simp only [leafHashInput, encUInt8List_cons, List.length_append, length_encUInt8]
        omega
      · trivial
    · rw [ite_eq_right hk0]
      split_ifs
      · have hnat := length_encUInt8List_encNatBytes_le k
        have h1 := (hqBytes (mmrPerfectRootFast (byteHash H x.1) toBytes (k - 1)
          (xs.take (cappedTwoPow (k - 1) xs.length)))).trans
          (Polynomial.eval_mono qBytes (mmrPerfectRootFast_encLen_le hpoly x.1 (k - 1) _))
        have h2 := (hqBytes (mmrPerfectRootFast (byteHash H x.1) toBytes (k - 1)
          (xs.drop (cappedTwoPow (k - 1) xs.length)))).trans
          (Polynomial.eval_mono qBytes (mmrPerfectRootFast_encLen_le hpoly x.1 (k - 1) _))
        have h3 := (hqBytes (mmrPerfectRootFast (byteHash H x.1) toBytes (k - 1)
          (ys.take (cappedTwoPow (k - 1) xs.length)))).trans
          (Polynomial.eval_mono qBytes (mmrPerfectRootFast_encLen_le hpoly x.1 (k - 1) _))
        have h4 := (hqBytes (mmrPerfectRootFast (byteHash H x.1) toBytes (k - 1)
          (ys.drop (cappedTwoPow (k - 1) xs.length)))).trans
          (Polynomial.eval_mono qBytes (mmrPerfectRootFast_encLen_le hpoly x.1 (k - 1) _))
        simp only [mmrNodeInput, encUInt8List_cons, encUInt8List_append, List.length_append,
          length_encUInt8]
        omega
      · trivial
      · exact ⟨by omega,
          (length_encList_sublist _ (List.take_sublist _ _)).trans hinv.2.1,
          (length_encList_sublist _ (List.take_sublist _ _)).trans hinv.2.2⟩
      · exact ⟨by omega,
          (length_encList_sublist _ (List.drop_sublist _ _)).trans hinv.2.1,
          (length_encList_sublist _ (List.drop_sublist _ _)).trans hinv.2.2⟩

private theorem computableInPolyTime_extractMMRPerfectLeafCollisionFast {Param D : Type}
    [DecidableEq D] {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : Param × (ℕ × List (List UInt8) × List (List UInt8)) =>
        extractMMRPerfectLeafCollisionFast (byteHash H x.1) toBytes x.2.1 x.2.2.1 x.2.2.2)
      (encProd encParam (encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List))))
      encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨qBytes, hqBytes⟩ := htoBytes.polyBounded_length.exists_polynomial
  let U := fun x : Param × (ℕ × List (List UInt8) × List (List UInt8)) =>
    8 * (x.2.1 + 2) + 2 * qBytes.eval (poly.eval (encParam x.1).length) +
      (encList encUInt8List x.2.2.1).length + (encList encUInt8List x.2.2.2).length + 16
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encProd encParam (encProd encUnary
      (encProd (encList encUInt8List) (encList encUInt8List))))
    (encPar := encParam)
    (encState := encSum encByteCollisionOption
      (encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List))))
    (par := fun x => x.1) (count := fun x => x.2.1 + 1) (init := fun x => Sum.inr x.2)
    (step := fun d st => mmrPerfLeafStep (byteHash H d) toBytes st)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_mmrPerfLeafStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => match st with
      | Sum.inl none => True
      | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x
      | Sum.inr (k, xs, ys) =>
        k ≤ x.2.1 ∧
        (encList encUInt8List xs).length ≤ (encList encUInt8List x.2.2.1).length ∧
        (encList encUInt8List ys).length ≤ (encList encUInt8List x.2.2.2).length)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => mmrPerfLeafStep_inv hpoly hqBytes x st hinv)
    (size := fun x => 3 * U x + 2 * x.2.1 + 3 * (encList encUInt8List x.2.2.1).length +
      3 * (encList encUInt8List x.2.2.2).length + 12)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (by growth_poly : PolyBounded
          (fun x : Param × (ℕ × List (List UInt8) × List (List UInt8)) =>
            (encProd encParam (encProd encUnary
              (encProd (encList encUInt8List) (encList encUInt8List))) x).length)
          (fun x => (encParam x.1).length))
      have hqB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval qBytes) hpolyB
      have hU : PolyBounded
          (fun x : Param × (ℕ × List (List UInt8) × List (List UInt8)) =>
            (encProd encParam (encProd encUnary
              (encProd (encList encUInt8List) (encList encUInt8List))) x).length) U := by
        dsimp only [U]; growth_poly [hqB]
      growth_poly [hU])
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        cases opt with
        | none => simp [encSum_inl, encByteCollisionOption, encSilentOption_none]
        | some uv => exact (length_encSum_opt_le _ (U := U x) hinv).trans (by omega)
      | inr s =>
        rcases s with ⟨k, xs, ys⟩
        dsimp only at hinv
        simp only [encSum_inr, List.length_cons, length_encProd,
          encUnary_apply, List.length_replicate]
        omega)).1
  have _ := hiter
  realize_ppt [extractMMRPerfectLeafCollisionFast]

/-! ### Main SCITT MMR collision-extractor polynomial-time certificates -/

private theorem mmrPeaks_pow_le {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) {pk : MMRPeak D} (hpk : pk ∈ mmrPeaks H toBytes leaves) :
    2 ^ pk.height ≤ leaves.length := by
  rw [← mmrPeakSize_mmrPeaks H toBytes leaves]
  have hmem : ∀ (l : List (MMRPeak D)), pk ∈ l → 2 ^ pk.height ≤ mmrPeakSize l := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a rest ih =>
      intro h
      simp only [mmrPeakSize_cons]
      have ha := Nat.two_pow_pos a.height
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := ih h'; omega
  exact hmem _ hpk

private structure MMRIncColIn (Param D : Type) where
  param : Param
  leaves : List (List UInt8)
  index : ℕ
  forgedLeaf : List UInt8
  receipt : MMRInclusionReceipt D

private enc_structure encMMRIncColIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : MMRIncColIn Param D where
  param : encParam, leaves : (encList encUInt8List), index : encUnary,
  forgedLeaf : encUInt8List, receipt : (encMMRInclusionReceipt D encD)

private def extractMMRInclusionCollisionFast {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ)
    (forgedLeaf : List UInt8) (receipt : MMRInclusionReceipt D) :
    Option (List UInt8 × List UInt8) :=
  let honestPeaks := mmrPeaks H toBytes leaves
  if receipt.peaks ≠ honestPeaks then
    extractMMRBagCollision H toBytes receipt.peaks honestPeaks
  else if receipt.peakIndex < honestPeaks.length then
    let pk := honestPeaks.getD receipt.peakIndex default
    let off := cappedPeakOffset honestPeaks receipt.peakIndex leaves.length
    let sz := cappedTwoPow pk.height leaves.length
    if off ≤ index ∧ index < off + sz then
      let u₁ := leafHashInput forgedLeaf
      let u₂ := leafHashInput (leaves.getD index [])
      let d₁ := H u₁
      let d₂ := H u₂
      if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂)
      else
        let slice := (leaves.drop off).take sz
        let honestPath := mmrSubtreePathFast H toBytes pk.height 0 (index - off) slice
        extractMMRAscentCollision H toBytes 0 (index - off) d₁ d₂ receipt.mountainPath honestPath
    else none
  else none

private theorem mmrPeakOffset_add_pow_le_leaves {D : Type} [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (leaves : List (List UInt8))
    {idx : ℕ} (hlt : idx < (mmrPeaks H toBytes leaves).length) :
    mmrPeakOffset (mmrPeaks H toBytes leaves) idx +
      2 ^ ((mmrPeaks H toBytes leaves).getD idx default).height ≤ leaves.length := by
  set p := mmrPeaks H toBytes leaves
  rw [List.getD_eq_getElem p default hlt]
  have hsp : p = p.take idx ++ p[idx] :: p.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hsz : mmrPeakSize p = leaves.length := mmrPeakSize_mmrPeaks H toBytes leaves
  rw [← hsz]
  conv_rhs => rw [hsp, mmrPeakSize_append, mmrPeakSize_cons]
  simp only [mmrPeakOffset]; omega

private theorem cappedPeak_eq {D : Type} [Inhabited D] {p : List (MMRPeak D)} {j cap : ℕ}
    (hpow : ∀ pk ∈ p, 2 ^ pk.height ≤ cap) (hj : j < p.length) :
    cappedPeakOffset p j cap = mmrPeakOffset p j ∧
      cappedTwoPow (p.getD j default).height cap = 2 ^ (p.getD j default).height :=
  ⟨cappedPeakOffset_eq_mmrPeakOffset hpow,
    cappedTwoPow_eq (hpow _ (List.getD_eq_getElem p default hj ▸ List.getElem_mem hj))⟩

private theorem mmrPeakSlice_length_eq {D : Type} [Inhabited D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) {j : ℕ}
    (hj : j < (mmrPeaks H toBytes leaves).length) :
    let p := mmrPeaks H toBytes leaves
    ((leaves.drop (mmrPeakOffset p j)).take (2 ^ (p.getD j default).height)).length =
      2 ^ (p.getD j default).height := by
  dsimp only
  have hbound := mmrPeakOffset_add_pow_le_leaves H toBytes leaves hj
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

private theorem extractMMRInclusionCollisionFast_eq {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ)
    (forgedLeaf : List UInt8) (receipt : MMRInclusionReceipt D) :
    extractMMRInclusionCollisionFast H toBytes leaves index forgedLeaf receipt =
      extractMMRInclusionCollision H toBytes leaves index forgedLeaf receipt := by
  unfold extractMMRInclusionCollisionFast extractMMRInclusionCollision
  dsimp only
  set p := mmrPeaks H toBytes leaves
  by_cases hne : receipt.peaks ≠ p
  · rw [ite_eq_left hne, ite_eq_left hne]
  · rw [ite_eq_right hne, ite_eq_right hne]
    by_cases hlt : receipt.peakIndex < p.length
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      obtain ⟨hoff_eq, hsz_eq⟩ :=
        cappedPeak_eq (fun pk hpk => mmrPeaks_pow_le H toBytes leaves hpk) hlt
      rw [hoff_eq, hsz_eq]
      by_cases hrng : mmrPeakOffset p receipt.peakIndex ≤ index ∧
          index < mmrPeakOffset p receipt.peakIndex +
            2 ^ (p.getD receipt.peakIndex default).height
      · rw [ite_eq_left hrng, ite_eq_left hrng]
        by_cases hleafc : leafHashInput forgedLeaf ≠ leafHashInput (leaves.getD index []) ∧
            H (leafHashInput forgedLeaf) = H (leafHashInput (leaves.getD index []))
        · rw [ite_eq_left hleafc, ite_eq_left hleafc]
        · rw [ite_eq_right hleafc, ite_eq_right hleafc]
          have hbound := mmrPeakOffset_add_pow_le_leaves H toBytes leaves hlt
          rw [mmrSubtreePathFast, mmrLevelStep_path_eq H toBytes (Nat.zero_le _)
            (by simpa using (by omega : index - mmrPeakOffset p receipt.peakIndex <
              2 ^ (p.getD receipt.peakIndex default).height))
            (mmrPeakSlice_length_eq H toBytes leaves hlt)]
      · rw [ite_eq_right hrng, ite_eq_right hrng]
    · rw [ite_eq_right hlt, ite_eq_right hlt]

/-- `extractMMRInclusionCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRInclusionCollision {γ Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {leaves : γ → List (List UInt8)} {index : γ → ℕ}
    {forgedLeaf : γ → List UInt8} {receipt : γ → MMRInclusionReceipt D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encUInt8List))
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hforged : ComputableInPolyTime forgedLeaf encIn encUInt8List)
    (hreceipt : ComputableInPolyTime receipt encIn (encMMRInclusionReceipt D encD)) :
    ComputableInPolyTime
      (fun x => extractMMRInclusionCollision (byteHash H (d x)) toBytes
        (leaves x) (index x) (forgedLeaf x) (receipt x))
      encIn encByteCollisionOption := by
  let encI := encMMRIncColIn Param encParam D encD
  let pFn := fun x : MMRIncColIn Param D => mmrPeaks (byteHash H x.param) toBytes x.leaves
  let pkFn := fun x : MMRIncColIn Param D => (pFn x).getD x.receipt.peakIndex default
  let offFn := fun x : MMRIncColIn Param D =>
    cappedPeakOffset (pFn x) x.receipt.peakIndex x.leaves.length
  let szFn := fun x : MMRIncColIn Param D => cappedTwoPow (pkFn x).height x.leaves.length
  let slFn := fun x : MMRIncColIn Param D => (x.leaves.drop (offFn x)).take (szFn x)
  have hpeaks : ComputableInPolyTime pFn encI (encList (encMMRPeak D encD)) :=
    computableInPolyTime_mmrPeaks hH hDlen htoBytes
      (encIn := encI) (d := fun x => x.param) (leaves := fun x => x.leaves)
      (by realize_ppt) (by realize_ppt)
  have hbag := computableInPolyTime_extractMMRBagCollision hH hDlen htoBytes
    (encIn := encI) (d := fun x => x.param) (p₁ := fun x => x.receipt.peaks) (p₂ := pFn)
    (by realize_ppt) (by realize_ppt) hpeaks
  have hpk : ComputableInPolyTime pkFn encI (encMMRPeak D encD) := by
    have _ := hpeaks
    realize_ppt
  have hoff : ComputableInPolyTime offFn encI encUnary :=
    computableInPolyTime_cappedPeakOffset.comp
      (g := fun x : MMRIncColIn Param D => ((pFn x, x.receipt.peakIndex), x.leaves.length))
      (by
        have _ := hpeaks
        realize_ppt)
  have hsz : ComputableInPolyTime szFn encI encUnary :=
    computableInPolyTime_cappedTwoPow.comp
      (g := fun x : MMRIncColIn Param D => ((pkFn x).height, x.leaves.length))
      (by
        have _ := hpk
        realize_ppt)
  have hu1 := computableInPolyTime_leafHashInput (encIn := encI)
    (f := fun x : MMRIncColIn Param D => x.forgedLeaf) (by realize_ppt)
  have hu2 := computableInPolyTime_leafHashInput (encIn := encI)
    (f := fun x : MMRIncColIn Param D => x.leaves.getD x.index []) (by realize_ppt)
  have hd1 := computableInPolyTime_byteHash hH (encIn := encI) (d := fun x => x.param)
    (by realize_ppt) hu1
  have hd2 := computableInPolyTime_byteHash hH (encIn := encI) (d := fun x => x.param)
    (by realize_ppt) hu2
  have hslice : ComputableInPolyTime slFn encI (encList encUInt8List) := by
    have _ := hoff
    have _ := hsz
    realize_ppt
  have hsubIdx : ComputableInPolyTime (fun x : MMRIncColIn Param D => x.index - offFn x)
      encI encUnary := by
    have _ := hoff
    realize_ppt
  have hpath := (computableInPolyTime_mmrSubtreePathFast hH hDlen htoBytes).comp
    (encMMRLevelIn_mk_polyTime Param encParam (encIn := encI)
      (x0 := fun x => x.param) (x1 := fun x => (pkFn x).height) (x2 := fun _ => 0)
      (x3 := fun x => x.index - offFn x) (x4 := slFn)
      (by realize_ppt) ((encMMRPeak_height_polyTime D encD .id').comp hpk) (.const 0)
      hsubIdx hslice)
  have hasc := computableInPolyTime_extractMMRAscentCollision hH hDlen htoBytes
    (encIn := encI) (d := fun x => x.param) (startH := fun _ => 0)
    (idx := fun x => x.index - offFn x)
    (d₁ := fun x => byteHash H x.param (leafHashInput x.forgedLeaf))
    (d₂ := fun x => byteHash H x.param (leafHashInput (x.leaves.getD x.index [])))
    (path₁ := fun x => x.receipt.mountainPath)
    (path₂ := fun x => mmrSubtreePathFast (byteHash H x.param) toBytes
      (pkFn x).height 0 (x.index - offFn x) (slFn x))
    (by realize_ppt) (.const 0) hsubIdx hd1 hd2 (by realize_ppt) hpath
  have hfast : ComputableInPolyTime
      (fun x : MMRIncColIn Param D =>
        extractMMRInclusionCollisionFast (byteHash H x.param) toBytes
          x.leaves x.index x.forgedLeaf x.receipt) encI encByteCollisionOption := by
    dsimp only [encI, pFn, pkFn, offFn, szFn, slFn] at hpeaks hbag hoff hsz hu1 hu2 hd1 hd2 hasc ⊢
    realize_ppt [extractMMRInclusionCollisionFast]
  exact (hfast.of_enc_eq fun x =>
    congrArg encByteCollisionOption (extractMMRInclusionCollisionFast_eq _ toBytes ..).symm).comp
    (encMMRIncColIn_mk_polyTime Param encParam D encD hd hleaves hindex hforged hreceipt)

private structure MMRConsCheckIn (Param D : Type) where
  param : Param
  L₁ : List (List UInt8)
  L₂ : List (List UInt8)
  p₁ : List (MMRPeak D)
  p₂ : List (MMRPeak D)
  receipt : MMRConsistencyReceipt D
  j : ℕ

private enc_structure encMMRConsCheckIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : MMRConsCheckIn Param D where
  param : encParam, L₁ : (encList encUInt8List), L₂ : (encList encUInt8List),
  p₁ : (encList (encMMRPeak D encD)), p₂ : (encList (encMMRPeak D encD)),
  receipt : (encMMRConsistencyReceipt D encD), j : encUnary

private def mmrConsPeakCheckFast {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L₁ L₂ : List (List UInt8)) (p₁ p₂ : List (MMRPeak D))
    (receipt : MMRConsistencyReceipt D) (j : ℕ) : Option (List UInt8 × List UInt8) :=
  let oldPk := p₁.getD j default
  let oldOff := cappedPeakOffset p₁ j L₁.length
  let oldSz := cappedTwoPow oldPk.height L₁.length
  let s₁ := (L₁.drop oldOff).take oldSz
  let s₂ := (L₂.drop oldOff).take oldSz
  if s₁ = s₂ then none
  else if oldPk.digest = mmrPerfectRootFast H toBytes oldPk.height s₂ then
    extractMMRPerfectLeafCollisionFast H toBytes oldPk.height s₁ s₂
  else
    let asc := receipt.ascentPaths.getD j default
    if asc.targetPeakIndex < p₂.length then
      let newPk := p₂.getD asc.targetPeakIndex default
      let newOff := cappedPeakOffset p₂ asc.targetPeakIndex L₂.length
      let newSz := cappedTwoPow newPk.height L₂.length
      if oldPk.height ≤ newPk.height ∧ newOff ≤ oldOff ∧ oldOff + oldSz ≤ newOff + newSz then
        let newSlice := (L₂.drop newOff).take newSz
        let subIdx := (oldOff - newOff) / oldSz
        let honestPath :=
          mmrSubtreePathFast H toBytes newPk.height oldPk.height subIdx newSlice
        extractMMRAscentCollision H toBytes oldPk.height subIdx
          oldPk.digest (mmrPerfectRootFast H toBytes oldPk.height s₂) asc.path honestPath
      else none
    else none

private theorem computableInPolyTime_mmrConsPeakCheckFast {Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : MMRConsCheckIn Param D =>
        mmrConsPeakCheckFast (byteHash H x.param) toBytes x.L₁ x.L₂ x.p₁ x.p₂ x.receipt x.j)
      (encMMRConsCheckIn Param encParam D encD) encByteCollisionOption := by
  let encI := encMMRConsCheckIn Param encParam D encD
  let oldPk : MMRConsCheckIn Param D → MMRPeak D := fun x => x.p₁.getD x.j default
  let oldOff : MMRConsCheckIn Param D → ℕ := fun x => cappedPeakOffset x.p₁ x.j x.L₁.length
  let oldSz : MMRConsCheckIn Param D → ℕ := fun x => cappedTwoPow (oldPk x).height x.L₁.length
  let s₁ : MMRConsCheckIn Param D → List (List UInt8) :=
    fun x => (x.L₁.drop (oldOff x)).take (oldSz x)
  let s₂ : MMRConsCheckIn Param D → List (List UInt8) :=
    fun x => (x.L₂.drop (oldOff x)).take (oldSz x)
  let asc : MMRConsCheckIn Param D → MMRPeakAscent D :=
    fun x => x.receipt.ascentPaths.getD x.j default
  let newPk : MMRConsCheckIn Param D → MMRPeak D :=
    fun x => x.p₂.getD (asc x).targetPeakIndex default
  let newOff : MMRConsCheckIn Param D → ℕ :=
    fun x => cappedPeakOffset x.p₂ (asc x).targetPeakIndex x.L₂.length
  let newSz : MMRConsCheckIn Param D → ℕ := fun x => cappedTwoPow (newPk x).height x.L₂.length
  let newSlice : MMRConsCheckIn Param D → List (List UInt8) :=
    fun x => (x.L₂.drop (newOff x)).take (newSz x)
  let subIdx : MMRConsCheckIn Param D → ℕ := fun x => (oldOff x - newOff x) / oldSz x
  have holdOff : ComputableInPolyTime oldOff encI encUnary :=
    computableInPolyTime_cappedPeakOffset.comp (encIn := encI)
      (g := fun x : MMRConsCheckIn Param D => ((x.p₁, x.j), x.L₁.length)) (by realize_ppt)
  have holdSz : ComputableInPolyTime oldSz encI encUnary :=
    computableInPolyTime_cappedTwoPow.comp (encIn := encI)
      (g := fun x : MMRConsCheckIn Param D => ((oldPk x).height, x.L₁.length)) (by realize_ppt)
  have hs1 : ComputableInPolyTime s₁ encI (encList encUInt8List) := by realize_ppt
  have hs2 : ComputableInPolyTime s₂ encI (encList encUInt8List) := by realize_ppt
  have hr2 := (computableInPolyTime_mmrPerfectRootFast hH hDlen htoBytes).comp (encIn := encI)
    (g := fun x : MMRConsCheckIn Param D => ((x.param, (oldPk x).height), s₂ x)) (by realize_ppt)
  have hleafCol := (computableInPolyTime_extractMMRPerfectLeafCollisionFast hH hDlen htoBytes).comp
    (encIn := encI) (g := fun x : MMRConsCheckIn Param D =>
      (x.param, (oldPk x).height, s₁ x, s₂ x)) (by realize_ppt)
  have hnewOff : ComputableInPolyTime newOff encI encUnary :=
    computableInPolyTime_cappedPeakOffset.comp (encIn := encI)
      (g := fun x : MMRConsCheckIn Param D => ((x.p₂, (asc x).targetPeakIndex), x.L₂.length))
      (by realize_ppt)
  have hnewSz : ComputableInPolyTime newSz encI encUnary :=
    computableInPolyTime_cappedTwoPow.comp (encIn := encI)
      (g := fun x : MMRConsCheckIn Param D => ((newPk x).height, x.L₂.length)) (by realize_ppt)
  have hnewSlice : ComputableInPolyTime newSlice encI (encList encUInt8List) := by realize_ppt
  have hsubIdx : ComputableInPolyTime subIdx encI encUnary := by realize_ppt
  have hpath := (computableInPolyTime_mmrSubtreePathFast hH hDlen htoBytes).comp
    (encMMRLevelIn_mk_polyTime Param encParam (encIn := encI)
      (x0 := fun x => x.param) (x1 := fun x => (newPk x).height) (x2 := fun x => (oldPk x).height)
      (x3 := subIdx) (x4 := newSlice)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hsubIdx hnewSlice)
  have hasc := computableInPolyTime_extractMMRAscentCollision hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (startH := fun x => (oldPk x).height) (idx := subIdx)
    (d₁ := fun x => (oldPk x).digest)
    (d₂ := fun x => mmrPerfectRootFast (byteHash H x.param) toBytes (oldPk x).height (s₂ x))
    (path₁ := fun x => (asc x).path)
    (path₂ := fun x => mmrSubtreePathFast (byteHash H x.param) toBytes
      (newPk x).height (oldPk x).height (subIdx x) (newSlice x))
    (by realize_ppt) (by realize_ppt) hsubIdx (by realize_ppt) hr2 (by realize_ppt) hpath
  have hc1 : ComputableInPolyTime (fun x => decide (s₁ x = s₂ x)) encI encBool := by realize_ppt
  have hc2 : ComputableInPolyTime (fun x => decide ((oldPk x).digest =
      mmrPerfectRootFast (byteHash H x.param) toBytes (oldPk x).height (s₂ x))) encI encBool := by
    realize_ppt
  have hc3 : ComputableInPolyTime (fun x => decide ((asc x).targetPeakIndex < x.p₂.length))
      encI encBool := by realize_ppt
  have hc4 : ComputableInPolyTime (fun x => decide ((oldPk x).height ≤ (newPk x).height ∧
      newOff x ≤ oldOff x ∧ oldOff x + oldSz x ≤ newOff x + newSz x)) encI encBool := by
    realize_ppt
  have hb4 := ComputableInPolyTime.ite' hc4 hasc (.const none)
  have hb3 := ComputableInPolyTime.ite' hc3 hb4 (.const none)
  have hb2 := ComputableInPolyTime.ite' hc2 hleafCol hb3
  have hb1 := ComputableInPolyTime.ite' hc1 (.const none) hb2
  exact hb1.of_enc_eq fun x => by
    unfold mmrConsPeakCheckFast
    dsimp only [Function.comp_apply, oldPk, oldOff, oldSz, s₁, s₂, asc, newPk, newOff, newSz,
      newSlice, subIdx]
    simp only [decide_eq_true_eq]

private theorem mmrConsPeakCheckFast_eq {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    {L₁ L₂ : List (List UInt8)} (hle : L₁.length ≤ L₂.length)
    (receipt : MMRConsistencyReceipt D) {j : ℕ}
    (hj : j < (mmrPeaks H toBytes L₁).length) :
    mmrConsPeakCheckFast H toBytes L₁ L₂ (mmrPeaks H toBytes L₁) (mmrPeaks H toBytes L₂) receipt j =
      mmrConsistencyPeakCheck H toBytes L₁ L₂ (mmrPeaks H toBytes L₁) (mmrPeaks H toBytes L₂)
        receipt j := by
  set p₁ := mmrPeaks H toBytes L₁
  set p₂ := mmrPeaks H toBytes L₂
  have hp1_all : ∀ pk ∈ p₁, 2 ^ pk.height ≤ L₁.length :=
    fun pk hpk => mmrPeaks_pow_le H toBytes L₁ hpk
  have hp2_all : ∀ pk ∈ p₂, 2 ^ pk.height ≤ L₂.length :=
    fun pk hpk => mmrPeaks_pow_le H toBytes L₂ hpk
  have hget1 : p₁.getD j default = p₁[j] := List.getD_eq_getElem p₁ default hj
  have holdOff : cappedPeakOffset p₁ j L₁.length = mmrPeakOffset p₁ j :=
    cappedPeakOffset_eq_mmrPeakOffset hp1_all
  have holdSz : cappedTwoPow (p₁.getD j default).height L₁.length =
      2 ^ (p₁.getD j default).height :=
    cappedTwoPow_eq (hp1_all _ (hget1 ▸ List.getElem_mem hj))
  have hold_end : mmrPeakOffset p₁ j + 2 ^ (p₁.getD j default).height ≤ L₁.length :=
    mmrPeakOffset_add_pow_le_leaves H toBytes L₁ hj
  have hs1_len : ((L₁.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height)).length =
      2 ^ (p₁.getD j default).height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hs2_len : ((L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height)).length =
      2 ^ (p₁.getD j default).height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  unfold mmrConsPeakCheckFast mmrConsistencyPeakCheck
  dsimp only
  rw [holdOff, holdSz, mmrPerfectRootFast_eq H toBytes hs2_len]
  by_cases hsame : (L₁.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height) =
      (L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height)
  · rw [ite_eq_left hsame, ite_eq_left hsame]
  · rw [ite_eq_right hsame, ite_eq_right hsame]
    by_cases hrt : (p₁.getD j default).digest = mmrPerfectRoot H toBytes (p₁.getD j default).height
        ((L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height))
    · rw [ite_eq_left hrt, ite_eq_left hrt, extractMMRPerfectLeafCollisionFast,
        mmrPerfLeafStep_iter_eq H toBytes _ _ _ hs1_len hs2_len]
      rfl
    · rw [ite_eq_right hrt, ite_eq_right hrt]
      set asc := receipt.ascentPaths.getD j default
      by_cases hq : asc.targetPeakIndex < p₂.length
      · rw [ite_eq_left hq, ite_eq_left hq]
        obtain ⟨hnewOff, hnewSz⟩ := cappedPeak_eq hp2_all hq
        rw [hnewOff, hnewSz]
        by_cases hcond : (p₁.getD j default).height ≤ (p₂.getD asc.targetPeakIndex default).height ∧
            mmrPeakOffset p₂ asc.targetPeakIndex ≤ mmrPeakOffset p₁ j ∧
            mmrPeakOffset p₁ j + 2 ^ (p₁.getD j default).height ≤
              mmrPeakOffset p₂ asc.targetPeakIndex +
                2 ^ (p₂.getD asc.targetPeakIndex default).height
        · rw [ite_eq_left hcond, ite_eq_left hcond]
          have hsub_lt : (mmrPeakOffset p₁ j - mmrPeakOffset p₂ asc.targetPeakIndex) /
              2 ^ (p₁.getD j default).height <
              2 ^ ((p₂.getD asc.targetPeakIndex default).height - (p₁.getD j default).height) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
              Nat.sub_add_cancel hcond.1]
            have := Nat.two_pow_pos (p₁.getD j default).height
            omega
          rw [mmrSubtreePathFast, mmrLevelStep_path_eq H toBytes hcond.1 hsub_lt
            (mmrPeakSlice_length_eq H toBytes L₂ hq)]
        · rw [ite_eq_right hcond, ite_eq_right hcond]
      · rw [ite_eq_right hq, ite_eq_right hq]

private theorem findSome_range_iter_eq {α : Type} (f : ℕ → Option α) :
    ∀ n : ℕ,
      ((fun st : ℕ × Option α => if st.2.isSome then (st.1 + 1, st.2) else (st.1 + 1, f st.1))^[n]
        (0, none)).2 = (List.range n).findSome? f
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', List.range_succ, List.findSome?_append]
    have hfst : ((fun st : ℕ × Option α =>
        if st.2.isSome then (st.1 + 1, st.2) else (st.1 + 1, f st.1))^[n] (0, none)).1 = n := by
      induction n with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply']; split_ifs <;> dsimp only <;> omega
    have hsnd := findSome_range_iter_eq f n
    rw [hfst]
    cases hcur : ((fun st : ℕ × Option α =>
        if st.2.isSome then (st.1 + 1, st.2) else (st.1 + 1, f st.1))^[n] (0, none)).2 with
    | some a => rw [hcur] at hsnd; simp [← hsnd]
    | none => rw [hcur] at hsnd; simp [← hsnd]

private structure MMRConsColIn (Param D : Type) where
  param : Param
  L₁ : List (List UInt8)
  L₂ : List (List UInt8)
  receipt : MMRConsistencyReceipt D

private enc_structure encMMRConsColIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : MMRConsColIn Param D where
  param : encParam, L₁ : (encList encUInt8List), L₂ : (encList encUInt8List),
  receipt : (encMMRConsistencyReceipt D encD)

private def extractMMRConsistencyCollisionFast {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L₁ L₂ : List (List UInt8)) (receipt : MMRConsistencyReceipt D) :
    Option (List UInt8 × List UInt8) :=
  if L₂.length < L₁.length then none
  else
    let p₁ := mmrPeaks H toBytes L₁
    let p₂ := mmrPeaks H toBytes L₂
    if receipt.oldPeaks ≠ p₁ then extractMMRBagCollision H toBytes receipt.oldPeaks p₁
    else if receipt.newPeaks ≠ p₂ then extractMMRBagCollision H toBytes receipt.newPeaks p₂
    else
      ((fun st : ℕ × Option (List UInt8 × List UInt8) =>
        if st.2.isSome then (st.1 + 1, st.2)
        else (st.1 + 1, mmrConsPeakCheckFast H toBytes L₁ L₂ p₁ p₂ receipt st.1))^[p₁.length]
        (0, none)).2

private theorem extractMMRConsistencyCollisionFast_eq {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L₁ L₂ : List (List UInt8)) (receipt : MMRConsistencyReceipt D) :
    extractMMRConsistencyCollisionFast H toBytes L₁ L₂ receipt =
      extractMMRConsistencyCollision H toBytes L₁ L₂ receipt := by
  unfold extractMMRConsistencyCollisionFast extractMMRConsistencyCollision
  by_cases hlt : L₂.length < L₁.length
  · rw [ite_eq_left hlt, ite_eq_left hlt]
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    dsimp only
    set p₁ := mmrPeaks H toBytes L₁
    set p₂ := mmrPeaks H toBytes L₂
    by_cases h1 : receipt.oldPeaks ≠ p₁
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : receipt.newPeaks ≠ p₂
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2, findSome_range_iter_eq]
        have hcongr : ∀ (l : List ℕ) (f g : ℕ → Option (List UInt8 × List UInt8)),
            (∀ j ∈ l, f j = g j) → l.findSome? f = l.findSome? g := by
          intro l f g h
          induction l with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.findSome?_cons, h a (by simp)]
            cases g a <;> simp [ih fun b hb => h b (by simp [hb])]
        exact hcongr (List.range p₁.length) _ _ fun j hj =>
          mmrConsPeakCheckFast_eq H toBytes (by omega) receipt (List.mem_range.mp hj)

/-- `extractMMRConsistencyCollision` is computable in polynomial time whenever `H` and `toBytes`
are computable in polynomial time and `H`'s encoded digests are polynomially bounded in
`encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRConsistencyCollision {γ Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {L₁ L₂ : γ → List (List UInt8)} {receipt : γ → MMRConsistencyReceipt D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hL₁ : ComputableInPolyTime L₁ encIn (encList encUInt8List))
    (hL₂ : ComputableInPolyTime L₂ encIn (encList encUInt8List))
    (hreceipt : ComputableInPolyTime receipt encIn (encMMRConsistencyReceipt D encD)) :
    ComputableInPolyTime
      (fun x => extractMMRConsistencyCollision (byteHash H (d x)) toBytes
        (L₁ x) (L₂ x) (receipt x))
      encIn encByteCollisionOption := by
  let encI := encMMRConsColIn Param encParam D encD
  let encP := encProd encI (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)))
  let encSt := encProd encUnary encByteCollisionOption
  have hp1 := computableInPolyTime_mmrPeaks hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (leaves := fun x => x.L₁) (by realize_ppt) (by realize_ppt)
  have hp2 := computableInPolyTime_mmrPeaks hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (leaves := fun x => x.L₂) (by realize_ppt) (by realize_ppt)
  have hbag1 := computableInPolyTime_extractMMRBagCollision hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (p₁ := fun x => x.receipt.oldPeaks)
    (p₂ := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₁)
    (by realize_ppt) (by realize_ppt) hp1
  have hbag2 := computableInPolyTime_extractMMRBagCollision hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (p₁ := fun x => x.receipt.newPeaks)
    (p₂ := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₂)
    (by realize_ppt) (by realize_ppt) hp2
  have hcheck := computableInPolyTime_mmrConsPeakCheckFast hH hDlen htoBytes
  obtain ⟨qCheck, hqCheck⟩ := hcheck.polyBounded_length.exists_polynomial
  have hmkCheck := hcheck.comp
    (encMMRConsCheckIn_mk_polyTime Param encParam D encD (encIn := encProd encP encSt)
      (x0 := fun q => q.1.1.param) (x1 := fun q => q.1.1.L₁) (x2 := fun q => q.1.1.L₂)
      (x3 := fun q => q.1.2.1) (x4 := fun q => q.1.2.2)
      (x5 := fun q => q.1.1.receipt) (x6 := fun q => q.2.1)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt))
  have hstep : ComputableInPolyTime
      (fun q : (MMRConsColIn Param D × (List (MMRPeak D) × List (MMRPeak D))) ×
          (ℕ × Option (List UInt8 × List UInt8)) =>
        if q.2.2.isSome then (q.2.1 + 1, q.2.2)
        else (q.2.1 + 1, mmrConsPeakCheckFast (byteHash H q.1.1.param) toBytes
          q.1.1.L₁ q.1.1.L₂ q.1.2.1 q.1.2.2 q.1.1.receipt q.2.1))
      (encProd encP encSt) encSt := by
    have _ := hmkCheck
    realize_ppt
  let M := fun x : MMRConsColIn Param D =>
    (encMMRConsCheckIn Param encParam D encD
      ⟨x.param, x.L₁, x.L₂, mmrPeaks (byteHash H x.param) toBytes x.L₁,
        mmrPeaks (byteHash H x.param) toBytes x.L₂, x.receipt,
        (mmrPeaks (byteHash H x.param) toBytes x.L₁).length⟩).length
  have hMlen : ∀ (x : MMRConsColIn Param D) (j : ℕ),
      j ≤ (mmrPeaks (byteHash H x.param) toBytes x.L₁).length →
      (encMMRConsCheckIn Param encParam D encD
        ⟨x.param, x.L₁, x.L₂, mmrPeaks (byteHash H x.param) toBytes x.L₁,
          mmrPeaks (byteHash H x.param) toBytes x.L₂, x.receipt, j⟩).length ≤ M x := by
    intro x j hj
    simp only [M, encMMRConsCheckIn_apply, length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hfind := (ComputableInPolyTime.iterateWith_spec
    (encIn := encI) (encPar := encP) (encState := encSt)
    (par := fun x => (x, mmrPeaks (byteHash H x.param) toBytes x.L₁,
      mmrPeaks (byteHash H x.param) toBytes x.L₂))
    (count := fun x => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length)
    (init := fun _ => (0, none))
    (step := fun p st =>
      if st.2.isSome then (st.1 + 1, st.2)
      else (st.1 + 1, mmrConsPeakCheckFast (byteHash H p.1.param) toBytes
        p.1.L₁ p.1.L₂ p.2.1 p.2.2 p.1.receipt st.1))
    (by realize_ppt) (by realize_ppt) (.const (0, none)) hstep
    (fun x i st => st.1 = i ∧ (encByteCollisionOption st.2).length ≤ qCheck.eval (M x))
    (fun _ => ⟨rfl, by simp [encByteCollisionOption, encSilentOption_none]⟩)
    (fun x i st hi hinv => by
      split_ifs
      · exact ⟨by omega, hinv.2⟩
      · exact ⟨by omega, (hqCheck _).trans (Polynomial.eval_mono qCheck (hMlen x st.1 (by omega)))⟩)
    (size := fun x =>
      2 * (mmrPeaks (byteHash H x.param) toBytes x.L₁).length + 1 + qCheck.eval (M x))
    (by
      have hmkM := encMMRConsCheckIn_mk_polyTime Param encParam D encD (encIn := encI)
        (x0 := fun x => x.param) (x1 := fun x => x.L₁) (x2 := fun x => x.L₂)
        (x3 := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₁)
        (x4 := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₂)
        (x5 := fun x => x.receipt)
        (x6 := fun x => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) hp1 hp2 (by realize_ppt) (by realize_ppt)
      have hqM := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval qCheck) hmkM.polyBounded_length
      have hcnt : PolyBounded (fun x => (encMMRConsColIn Param encParam D encD x).length)
          (fun x => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length) := by
        have hlenC : ComputableInPolyTime
            (fun x : MMRConsColIn Param D => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length)
            encI encUnary := by realize_ppt
        simpa only [encI, encUnary_apply, List.length_replicate] using hlenC.polyBounded_length
      growth_poly [hcnt, hqM])
    (fun x i st hi hinv => by
      simp only [encSt, length_encProd, encUnary_apply, List.length_replicate]
      omega)).1
  have hfast : ComputableInPolyTime
      (fun x : MMRConsColIn Param D =>
        extractMMRConsistencyCollisionFast (byteHash H x.param) toBytes x.L₁ x.L₂ x.receipt)
      encI encByteCollisionOption := by
    have _ := (ComputableInPolyTime.snd encUnary encByteCollisionOption).comp hfind
    realize_ppt [extractMMRConsistencyCollisionFast]
  exact (hfast.of_enc_eq fun x => congrArg encByteCollisionOption
    (extractMMRConsistencyCollisionFast_eq _ toBytes ..).symm).comp
    (encMMRConsColIn_mk_polyTime Param encParam D encD hd hL₁ hL₂ hreceipt)

end Cslib.Crypto.Protocols.Transparency
