/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.DualPairingAlgebra
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Zero-Log Strictly Linear-Time Fixed-Width List Zipping, Replication, and Zero-Padding

Provides strictly linear-time, zero-logarithmic-overhead `ComputableInOWithOutput` streaming
primitives on `MultiTapeTM` for fixed-width list zipping (`zipFixedBits`, `zipFixed`), unary list
replication (`computableInOWithOutput_replicate_linear`), and fixed-width zero-padding
(`padZeroFixed`), avoiding the logarithmic radix-sort factor in `computableInO_listZipWith`.

Used by linear-`msk` FH-IPFE and `(ABP, deg 2)` PHFE encryption to realize strictly linear-time
`ComputesInTimeOn` encryption (`≤ poly(κ) * (ℓ + 1)`).

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.padDelimited`, `packFixedList`, `interleaveBitsT`,
  `deinterleaveT`, `unpackInterleavedFrom`, `unpackInterleaved`, `zipFixedBits`, `zipFixed`,
  `padZeroFixed`: fixed-width bit-interleaving zip and zero-padding primitives.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.zipFixedBits_eq_zip`, `zipFixed_eq_zip`,
  `padZeroFixed_eq_padZero`: exact functional agreement with `List.zip` and `padZero`.
* `Cslib.Crypto.AdvancedEnc.IPFE.computableInOWithOutput_zipFixedBits`,
  `computableInOWithOutput_zipFixed`, `computableInOWithOutput_replicate_linear`,
  `computableInOWithOutput_padZeroFixed`: zero-log strictly linear-time `ComputableInOWithOutput`
  certificates.

## References

* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `8b755031fb6c092f1aca190f0e1644b2e5198d9f`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO.lean`,
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Internal/KernelTransducer.lean`, and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Plumbing/Tidy/Basic.lean` (Christian
  Reitwiessner), `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean`
  (Samuel Schlesinger, Erik Demaine), and `frameValueReader`, `Decoder`, `Streaming.lean`,
  `StreamBatch.lean` (Samuel Schlesinger), plus upstream `cslib` `AlmostConstant.lean` (Christian
  Reitwiessner).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Turing.MultiTapeTM

/-! ### Fixed-width delimited packing and bit interleaving -/

/-- Pad a delimited bit word `delimit w` with trailing `true` bits to exact length `2 * W + 1`
(truncating only if `w.length > W`). -/
@[expose] def padDelimited (W : ℕ) (w : List Bool) : List Bool :=
  if (delimit w).length ≤ 2 * W + 1 then
    delimit w ++ List.replicate (2 * W + 1 - (delimit w).length) true
  else
    (delimit w).take (2 * W + 1)

@[simp, scoped grind =]
theorem length_padDelimited (W : ℕ) (w : List Bool) : (padDelimited W w).length = 2 * W + 1 := by
  unfold padDelimited
  split_ifs with h
  · simp only [List.length_append, List.length_replicate]
    omega
  · simp only [List.length_take]
    omega

@[simp, scoped grind =]
theorem undelimit_padDelimited {W : ℕ} {w : List Bool} (hw : w.length ≤ W) :
    undelimit (padDelimited W w) = w := by
  have hle : (delimit w).length ≤ 2 * W + 1 := by enc_len
  unfold padDelimited
  rw [ite_eq_left hle, undelimit_delimit_append]

/-- Pack a list of bit words into a single raw bit string of `xs.length * (2 * W + 1)` bits by
concatenating fixed-width `padDelimited W` blocks. -/
@[expose] def packFixedList (W : ℕ) (xs : List (List Bool)) : List Bool :=
  (xs.map (padDelimited W)).flatten

@[simp, scoped grind =]
theorem length_packFixedList (W : ℕ) (xs : List (List Bool)) :
    (packFixedList W xs).length = xs.length * (2 * W + 1) := by
  induction xs with
  | nil => simp [packFixedList]
  | cons x xs ih =>
    simp only [packFixedList, List.map_cons, List.flatten_cons, List.length_append,
      length_padDelimited, List.length_cons, Nat.add_mul, one_mul]
    dsimp only [packFixedList] at ih
    omega

/-- One-state zip transducer interleaving two raw bit strings `(u, v)` bit-by-bit up to
`min u.length v.length`. -/
@[expose] def interleaveBitsT : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some x, some y) => ((), [x, y])
    | _ => ((), [])
  final _ := []
  length_step_le _ p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  length_final_le _ := by simp

private theorem interleaveBitsT_run_nil_left (v : List Bool) :
    interleaveBitsT.run () [] v = [] := by
  induction v with
  | nil => simp [interleaveBitsT]
  | cons b v ih => simpa [interleaveBitsT] using ih

private theorem interleaveBitsT_run_nil_right (u : List Bool) :
    interleaveBitsT.run () u [] = [] := by
  induction u with
  | nil => simp [interleaveBitsT]
  | cons a u ih => simpa [interleaveBitsT] using ih

private theorem interleaveBitsT_run_append {u₁ u₂ v₁ v₂ : List Bool} (h : u₁.length = v₁.length) :
    interleaveBitsT.run () (u₁ ++ u₂) (v₁ ++ v₂) =
      interleaveBitsT.run () u₁ v₁ ++ interleaveBitsT.run () u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp [interleaveBitsT]
    | cons _ _ => simp at h
  | cons a u₁ ih =>
    cases v₁ with
    | nil => simp at h
    | cons b v₁ =>
      simp only [List.cons_append, ZipTransducer.run_cons_cons]
      change [a, b] ++ interleaveBitsT.run () (u₁ ++ u₂) (v₁ ++ v₂) =
        ([a, b] ++ interleaveBitsT.run () u₁ v₁) ++ interleaveBitsT.run () u₂ v₂
      rw [List.append_assoc, ih (by simpa using h)]

private theorem length_interleaveBitsT_run (u v : List Bool) :
    (interleaveBitsT.run () u v).length = 2 * min u.length v.length := by
  induction u generalizing v with
  | nil => simp [interleaveBitsT_run_nil_left]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [interleaveBitsT_run_nil_right]
      simp
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      change ([a, b] ++ interleaveBitsT.run () u v).length =
        2 * min (u.length + 1) (v.length + 1)
      rw [List.length_append, ih v]
      simp only [List.length_cons, List.length_nil]
      omega

/-- Two-state transducer extracting either even-indexed (`emitEven = true`) or odd-indexed
(`emitEven = false`) bits from an interleaved bit block. -/
@[expose] def deinterleaveT (emitEven : Bool) : Transducer Bool Bool where
  q₀ := emitEven
  step q b := (!q, if q then [b] else [])
  final _ := []
  length_step_le q _ := by cases q <;> simp
  length_final_le _ := by simp

private theorem deinterleaveT_run_cons_cons (e : Bool) (x y : Bool) (r : List Bool) :
    (deinterleaveT e).run true (x :: y :: r) = x :: (deinterleaveT e).run true r ∧
      (deinterleaveT e).run false (x :: y :: r) = y :: (deinterleaveT e).run false r := by
  simp [deinterleaveT]

private theorem deinterleave_interleaveBitsT {u v : List Bool} (h : u.length = v.length) :
    (deinterleaveT true).run true (interleaveBitsT.run () u v) = u ∧
      (deinterleaveT false).run false (interleaveBitsT.run () u v) = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [interleaveBitsT, deinterleaveT]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      obtain ⟨h1, h2⟩ := ih (by simpa using h)
      rw [ZipTransducer.run_cons_cons]
      change (deinterleaveT true).run true (a :: b :: interleaveBitsT.run () u v) = a :: u ∧
        (deinterleaveT false).run false (a :: b :: interleaveBitsT.run () u v) = b :: v
      rw [(deinterleaveT_run_cons_cons true a b _).1, (deinterleaveT_run_cons_cons false a b _).2,
        h1, h2]
      exact ⟨rfl, rfl⟩

private theorem length_deinterleaveT_le (e : Bool) :
    ∀ (w : List Bool) (q : Bool),
      ((deinterleaveT e).run q w).length ≤ (w.length + if q then 1 else 0) / 2
  | [], q => by simp [deinterleaveT]
  | [x], q => by cases q <;> simp [deinterleaveT]
  | x :: y :: r, q => by
    have ih := length_deinterleaveT_le e r q
    cases q
    · rw [(deinterleaveT_run_cons_cons e x y r).2]
      simp at ih ⊢
      omega
    · rw [(deinterleaveT_run_cons_cons e x y r).1]
      simp at ih ⊢
      omega

private theorem length_undelimit_le : ∀ w : List Bool, (undelimit w).length ≤ w.length
  | [] => by simp [undelimit]
  | [true] => by simp [undelimit]
  | false :: _ => by simp [undelimit]
  | true :: _ :: w => by
    have := length_undelimit_le w
    simp only [undelimit_true_cons_cons, List.length_cons]
    omega

/-! ### Block unpacking and `zipFixedBits` -/

/-- Single-bit state update for chunking an interleaved bit stream into blocks of length
`4 * W + 2`. -/
@[expose] def unpackStep (p : (ℕ × List Bool) × Bool) : ℕ × List Bool :=
  let (st, b) := p
  let (W, buf) := st
  if buf.length + 1 < 4 * W + 2 then (W, buf ++ [b]) else (W, [])

/-- Single-bit emission callback producing one `encProd encBits encBits` pair whenever a full
`4 * W + 2`-bit block completes. -/
@[expose] def unpackEmit (p : (ℕ × List Bool) × Bool) : List (List Bool × List Bool) :=
  let (st, b) := p
  let (W, buf) := st
  if buf.length + 1 < 4 * W + 2 then []
  else
    let blk := buf ++ [b]
    [(undelimit ((deinterleaveT true).run true blk),
      undelimit ((deinterleaveT false).run false blk))]

/-- Unpack an interleaved bit stream starting from a buffered prefix `buf`. -/
@[expose] def unpackInterleavedFrom (W : ℕ) (buf bits : List Bool) :
    List (List Bool × List Bool) :=
  (bits.foldl (fun st b =>
      if st.1.length + 1 < 4 * W + 2 then (st.1 ++ [b], st.2)
      else
        let blk := st.1 ++ [b]
        ([], st.2 ++ [(undelimit ((deinterleaveT true).run true blk),
          undelimit ((deinterleaveT false).run false blk))]))
    (buf, ([] : List (List Bool × List Bool)))).2

/-- Unpack an interleaved bit stream of `(4 * W + 2)`-bit blocks into paired bit words. -/
@[expose] def unpackInterleaved (W : ℕ) (bits : List Bool) : List (List Bool × List Bool) :=
  unpackInterleavedFrom W [] bits

/-- Strictly linear-time fixed-width list zipping on encoded bit-word lists. -/
@[expose] def zipFixedBits (W : ℕ) (xs ys : List (List Bool)) : List (List Bool × List Bool) :=
  unpackInterleaved W (interleaveBitsT.run () (packFixedList W xs) (packFixedList W ys))

private theorem unpack_block_foldl (W : ℕ) (blk rest : List Bool)
    (acc : List (List Bool × List Bool)) (hlen : blk.length = 4 * W + 2) :
    let step := fun (st : List Bool × List (List Bool × List Bool)) (b : Bool) =>
      if st.1.length + 1 < 4 * W + 2 then (st.1 ++ [b], st.2)
      else
        let c := st.1 ++ [b]
        ([], st.2 ++ [(undelimit ((deinterleaveT true).run true c),
          undelimit ((deinterleaveT false).run false c))])
    (blk ++ rest).foldl step ([], acc) =
      rest.foldl step ([], acc ++ [(undelimit ((deinterleaveT true).run true blk),
        undelimit ((deinterleaveT false).run false blk))]) := by
  intro step
  have hpref : ∀ (pre : List Bool) (b : Bool) (a : List Bool),
      a.length + pre.length + 1 = 4 * W + 2 →
      (pre ++ [b]).foldl step (a, acc) =
        ([], acc ++ [(undelimit ((deinterleaveT true).run true (a ++ pre ++ [b])),
          undelimit ((deinterleaveT false).run false (a ++ pre ++ [b])))]) := by
    intro pre
    induction pre with
    | nil =>
      intro b a ha
      simp only [List.nil_append, List.foldl_cons, List.foldl_nil, step, List.length_nil,
        add_zero] at ha ⊢
      rw [ite_eq_right (by omega)]
      simp
    | cons x pre ih =>
      intro b a ha
      simp only [List.cons_append, List.foldl_cons]
      have hlt : a.length + 1 < 4 * W + 2 := by
        simp at ha
        omega
      have hst : step (a, acc) x = (a ++ [x], acc) := ite_eq_left hlt
      rw [hst]
      have hnext := ih b (a ++ [x]) (by
        simp at ha ⊢
        omega)
      simpa only [List.append_assoc, List.singleton_append] using hnext
  have hne : blk ≠ [] := by
    intro h
    simp [h] at hlen
  have hblk : blk.dropLast ++ [blk.getLast hne] = blk := List.dropLast_append_getLast hne
  have hlenPre : ([] : List Bool).length + blk.dropLast.length + 1 = 4 * W + 2 := by
    have := congrArg List.length hblk
    simp only [List.length_append, List.length_singleton] at this
    simp only [List.length_nil, zero_add]
    omega
  rw [List.foldl_append, ← hblk, hpref blk.dropLast (blk.getLast hne) [] hlenPre,
    List.nil_append]

private theorem unpackInterleaved_append (W : ℕ) (blk rest : List Bool)
    (hlen : blk.length = 4 * W + 2) :
    unpackInterleaved W (blk ++ rest) =
      (undelimit ((deinterleaveT true).run true blk),
        undelimit ((deinterleaveT false).run false blk)) :: unpackInterleaved W rest := by
  unfold unpackInterleaved unpackInterleavedFrom
  let step := fun (st : List Bool × List (List Bool × List Bool)) (b : Bool) =>
    if st.1.length + 1 < 4 * W + 2 then (st.1 ++ [b], st.2)
    else
      let c := st.1 ++ [b]
      ([], st.2 ++ [(undelimit ((deinterleaveT true).run true c),
        undelimit ((deinterleaveT false).run false c))])
  have hacc : ∀ (l a : List Bool) (acc : List (List Bool × List Bool)),
      (l.foldl step (a, acc)).2 = acc ++ (l.foldl step (a, [])).2 := by
    intro l
    induction l with
    | nil =>
      intro a acc
      simp
    | cons b l ih =>
      intro a acc
      simp only [List.foldl_cons, step]
      split_ifs
      · exact ih _ acc
      · rw [List.nil_append, ih [] (acc ++ [_]), ih [] [_], List.append_assoc]
  change ((blk ++ rest).foldl step ([], [])).2 = _
  rw [unpack_block_foldl W blk rest [] hlen, List.nil_append, hacc rest [] [_]]
  simp [step]

/-- Exact length of `zipFixedBits W xs ys` is `min xs.length ys.length`. -/
@[simp, scoped grind =]
theorem length_zipFixedBits (W : ℕ) (xs ys : List (List Bool)) :
    (zipFixedBits W xs ys).length = min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_left, unpackInterleaved,
      unpackInterleavedFrom]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_right, unpackInterleaved,
        unpackInterleavedFrom]
    | cons y ys =>
      have hlenEq : (padDelimited W x).length = (padDelimited W y).length := by
        simp [length_padDelimited]
      have hblkLen : (interleaveBitsT.run () (padDelimited W x) (padDelimited W y)).length =
          4 * W + 2 := by
        rw [length_interleaveBitsT_run, length_padDelimited, length_padDelimited, min_self]
        omega
      change (unpackInterleaved W (interleaveBitsT.run ()
        (padDelimited W x ++ packFixedList W xs) (padDelimited W y ++ packFixedList W ys))).length =
        min (x :: xs).length (y :: ys).length
      rw [interleaveBitsT_run_append hlenEq, unpackInterleaved_append W _ _ hblkLen,
        List.length_cons]
      have hih : (unpackInterleaved W (interleaveBitsT.run () (packFixedList W xs)
          (packFixedList W ys))).length = min xs.length ys.length := ih ys
      rw [hih]
      simp only [List.length_cons]
      omega

/-- Every bit pair produced by `zipFixedBits W xs ys` has both components of length
`≤ 2 * W + 1`. -/
theorem mem_zipFixedBits_length_le (W : ℕ) (xs ys : List (List Bool))
    {q : List Bool × List Bool} (hq : q ∈ zipFixedBits W xs ys) :
    q.1.length ≤ 2 * W + 1 ∧ q.2.length ≤ 2 * W + 1 := by
  have hgen : ∀ (l buf : List Bool) (acc : List (List Bool × List Bool)),
      (∀ r ∈ acc, r.1.length ≤ 2 * W + 1 ∧ r.2.length ≤ 2 * W + 1) →
      buf.length ≤ 4 * W + 1 →
      ∀ r ∈ (l.foldl (fun (st : List Bool × List (List Bool × List Bool)) (b : Bool) =>
        if st.1.length + 1 < 4 * W + 2 then (st.1 ++ [b], st.2)
        else
          let c := st.1 ++ [b]
          ([], st.2 ++ [(undelimit ((deinterleaveT true).run true c),
            undelimit ((deinterleaveT false).run false c))]))
        (buf, acc)).2,
      r.1.length ≤ 2 * W + 1 ∧ r.2.length ≤ 2 * W + 1 := by
    intro l
    induction l with
    | nil =>
      intro _ acc hacc _
      exact hacc
    | cons b l ih =>
      intro buf acc hacc hbuf
      simp only [List.foldl_cons]
      split_ifs with hlt
      · exact ih (buf ++ [b]) acc hacc (by
          simp
          omega)
      · refine ih [] _ (fun r hr => ?_) (by simp)
        rcases List.mem_append.mp hr with ha | hs
        · exact hacc r ha
        · rcases List.mem_singleton.mp hs with rfl
          have hc : (buf ++ [b]).length ≤ 4 * W + 2 := by
            simp
            omega
          have h1 := (length_undelimit_le _).trans (length_deinterleaveT_le true (buf ++ [b]) true)
          have h2 := (length_undelimit_le _).trans
            (length_deinterleaveT_le false (buf ++ [b]) false)
          simp only [↓reduceIte, Bool.false_eq_true, add_zero] at h1 h2
          dsimp only
          exact ⟨by omega, by omega⟩
  exact hgen _ [] [] (by simp) (by simp) q hq

/-- When every word in `xs` and `ys` has length `≤ W`, `zipFixedBits W xs ys` equals `xs.zip ys`
identically. -/
theorem zipFixedBits_eq_zip {W : ℕ} {xs ys : List (List Bool)}
    (hx : ∀ x ∈ xs, x.length ≤ W) (hy : ∀ y ∈ ys, y.length ≤ W) :
    zipFixedBits W xs ys = xs.zip ys := by
  induction xs generalizing ys with
  | nil =>
    simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_left, unpackInterleaved,
      unpackInterleavedFrom]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [zipFixedBits, packFixedList, interleaveBitsT_run_nil_right, unpackInterleaved,
        unpackInterleavedFrom]
    | cons y ys =>
      have hx0 : x.length ≤ W := hx x (List.mem_cons_self ..)
      have hy0 : y.length ≤ W := hy y (List.mem_cons_self ..)
      have hlenEq : (padDelimited W x).length = (padDelimited W y).length := by
        simp [length_padDelimited]
      have hblkLen : (interleaveBitsT.run () (padDelimited W x) (padDelimited W y)).length =
          4 * W + 2 := by
        rw [length_interleaveBitsT_run, length_padDelimited, length_padDelimited, min_self]
        omega
      obtain ⟨hde, hdo⟩ := deinterleave_interleaveBitsT hlenEq
      unfold zipFixedBits
      simp only [packFixedList, List.map_cons, List.flatten_cons]
      rw [interleaveBitsT_run_append hlenEq, unpackInterleaved_append W _ _ hblkLen,
        hde, hdo, undelimit_padDelimited hx0, undelimit_padDelimited hy0, List.zip_cons_cons]
      congr 1
      exact ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb))

/-! ### Streaming `ComputableInOWithOutput` certificates -/

/-- `padDelimited` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_padDelimited :
    ComputableInPolyTime (fun p : ℕ × List Bool => padDelimited p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hcond : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide ((delimit p.2).length ≤ 2 * p.1 + 1))
      (encProd encUnary encBits) encBool := by polytime
  have _ : ComputableInPolyTime
      (fun p : ℕ × List Bool => List.replicate (2 * p.1 + 1 - (delimit p.2).length) true)
      (encProd encUnary encBits) encBits :=
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => 2 * p.1 + 1 - (delimit p.2).length)
      (encProd encUnary encBits) encUnary).of_enc_eq fun _ => rfl
  have hbr1 : ComputableInPolyTime
      (fun p : ℕ × List Bool => delimit p.2 ++
        List.replicate (2 * p.1 + 1 - (delimit p.2).length) true)
      (encProd encUnary encBits) encBits := by polytime
  have hbr2 : ComputableInPolyTime (fun p : ℕ × List Bool => (delimit p.2).take (2 * p.1 + 1))
      (encProd encUnary encBits) encBits := by polytime
  unfold padDelimited
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hcond hbr1 hbr2

private theorem computableInPolyTime_deinterleaveT (e : Bool) :
    ComputableInPolyTime (fun w : List Bool => (deinterleaveT e).run e w) encBits encBits := by
  have hdeg : ComputableInDegree (fun w : List Bool => (deinterleaveT e).run e w) encBits encBits
      1 1 := by
    have htm (w : List Bool) := (deinterleaveT e).computesInTimeAndSpace_toTM w
    refine ⟨⟨fun w => 2 * w.length + 3, fun _ => 0,
      ⟨3, fun _ => by
        simp only [pow_one, encBits_apply]
        omega⟩,
      DegreeBounded.const 0, 0, _, inferInstance, (deinterleaveT e).toTM, fun w => ?_⟩,
      ⟨3, fun w => ?_⟩⟩
    · simpa only [show (deinterleaveT e).q₀ = e from rfl, encBits_apply] using htm w
    · have hlen := (htm w).length_output_le
      simpa only [show (deinterleaveT e).q₀ = e from rfl, encBits_apply, pow_one] using
        hlen.trans (by omega : 2 * w.length + 3 ≤ 3 * (w.length + 1))
  exact hdeg.computableInPolyTime

private theorem computableInPolyTime_unpackStep :
    ComputableInPolyTime unpackStep (encProd (encProd encUnary encBits) encBool)
      (encProd encUnary encBits) := by
  unfold unpackStep
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => decide (p.1.2.length + 1 < 4 * p.1.1 + 2))
      (encProd (encProd encUnary encBits) encBool) encBool := by polytime
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hcond (by polytime) (by polytime)

private theorem computableInPolyTime_unpackEmit :
    ComputableInPolyTime unpackEmit (encProd (encProd encUnary encBits) encBool)
      (encList (encProd encBits encBits)) := by
  unfold unpackEmit
  have hblk : ComputableInPolyTime (fun p : (ℕ × List Bool) × Bool => p.1.2 ++ [p.2])
      (encProd (encProd encUnary encBits) encBool) encBits := by polytime
  have hde (b : Bool) : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => undelimit ((deinterleaveT b).run b (p.1.2 ++ [p.2])))
      (encProd (encProd encUnary encBits) encBool) encBits :=
    (by polytime : ComputableInPolyTime undelimit encBits encBits).comp
      ((computableInPolyTime_deinterleaveT b).comp hblk)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × Bool => decide (p.1.2.length + 1 < 4 * p.1.1 + 2))
      (encProd (encProd encUnary encBits) encBool) encBool := by polytime
  simpa only [decide_eq_true_eq] using
    ComputableInPolyTime.ite hcond (.const []) (((hde true).prod (hde false)).cons' (.const []))

private theorem unpackInterleavedFrom_eq_streamEmit (W : ℕ) (buf bits : List Bool) :
    encList (encProd encBits encBits) (unpackInterleavedFrom W buf bits) =
      streamEmit unpackStep (fun p => encList (encProd encBits encBits) (unpackEmit p))
        (W, buf) bits := by
  have hgen : ∀ (l b0 : List Bool) (acc : List (List Bool × List Bool)),
      encList (encProd encBits encBits)
        (l.foldl (fun (st : List Bool × List (List Bool × List Bool)) (b : Bool) =>
          if st.1.length + 1 < 4 * W + 2 then (st.1 ++ [b], st.2)
          else
            let c := st.1 ++ [b]
            ([], st.2 ++ [(undelimit ((deinterleaveT true).run true c),
              undelimit ((deinterleaveT false).run false c))]))
          (b0, acc)).2 =
      encList (encProd encBits encBits) acc ++
        streamEmit unpackStep (fun p => encList (encProd encBits encBits) (unpackEmit p))
          (W, b0) l := by
    intro l
    induction l with
    | nil =>
      intro b0 acc
      simp [streamEmit]
    | cons b l ih =>
      intro b0 acc
      rw [List.foldl_cons, streamEmit]
      dsimp only
      by_cases h : b0.length + 1 < 4 * W + 2
      · have hst : unpackStep ((W, b0), b) = (W, b0 ++ [b]) := ite_eq_left h
        have hem : unpackEmit ((W, b0), b) = [] := ite_eq_left h
        rw [ite_eq_left h, hst, hem, encList_nil, List.nil_append]
        exact ih (b0 ++ [b]) acc
      · have hst : unpackStep ((W, b0), b) = (W, []) := ite_eq_right h
        have hem : unpackEmit ((W, b0), b) =
            [(undelimit ((deinterleaveT true).run true (b0 ++ [b])),
              undelimit ((deinterleaveT false).run false (b0 ++ [b])))] := ite_eq_right h
        rw [ite_eq_right h, hst, hem, ih [] (acc ++ [_]), encList_append, List.append_assoc]
  simpa [unpackInterleavedFrom] using hgen bits buf []

private theorem length_streamState_unpackStep_le (W : ℕ) (buf bits : List Bool) (j : ℕ) :
    (streamState (W, buf) unpackStep bits j).1 = W ∧
      (streamState (W, buf) unpackStep bits j).2.length ≤ buf.length + 4 * W + 2 := by
  induction j with
  | zero => exact ⟨rfl, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
  | succ j ih =>
    by_cases hj : j < bits.length
    · rw [streamState_succ _ _ _ hj]
      rcases ih with ⟨h1, h2⟩
      dsimp only [unpackStep]
      rw [h1]
      split_ifs with h
      · exact ⟨rfl, by
          simp only [List.length_append, List.length_singleton]
          omega⟩
      · exact ⟨rfl, by simp⟩
    · rw [streamState, List.take_of_length_le (by omega),
        ← List.take_of_length_le (show bits.length ≤ j by omega)]
      exact ih

private theorem streamFold_pair_sum_poly_bounds (cf K d m lenIn lMax : ℕ) (hd : 1 ≤ d) :
    cf + lenIn + (∑ _j ∈ Finset.range m, K * (lMax + 1) ^ d) + lMax + 1 ≤
      (cf + K + 4) * (lenIn + (m + 1) * (lMax + 1) ^ d + 1) ∧
    cf + K * (lMax + 1) ^ d + lMax + 1 ≤
      (cf + K + 4) * (lenIn + (m + 1) * (lMax + 1) ^ d + 1) := by
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hl : lMax ≤ (lMax + 1) ^ d := (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  have hB1 : (lMax + 1) ^ d ≤ (m + 1) * (lMax + 1) ^ d :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hK1 : m * (K * (lMax + 1) ^ d) ≤ K * ((m + 1) * (lMax + 1) ^ d) := by
    rw [show m * (K * (lMax + 1) ^ d) = K * (m * (lMax + 1) ^ d) by ring]
    exact Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (Nat.le_succ _))
  exact ⟨by nlinarith, by nlinarith⟩

private theorem streamFold_pair_sum_poly {α σ β γ Q : Type} [Finite Q]
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {encOut : List Bool ↪ List Bool}
    (r : InputReader Bool Q) (tok : α → List Bool) (htok : ∀ a, tok a ≠ [])
    (hread : ∀ a rest, r.read r.q₀ (tok a ++ rest) = (encA a, (tok a).length))
    (init : γ → σ) (elems : γ → List α)
    (hL : ∀ x, encIn x = delimit (encS (init x)) ++ (elems x).flatMap tok)
    {next : σ × α → σ} {emit : σ × α → β} {g : γ → List Bool}
    (hnext : ComputableInPolyTime next (encProd encS encA) encS)
    (hemit : ComputableInPolyTime emit (encProd encS encA) encE)
    (hg : ∀ x, encOut (g x) = streamEmit next (fun p => encE (emit p)) (init x) (elems x))
    {lMax : γ → ℕ}
    (hS : ∀ x j, j ≤ (elems x).length →
      (encS (streamState (init x) next (elems x) j)).length ≤ lMax x)
    (hA : ∀ x j (hj : j < (elems x).length), (encA (elems x)[j]).length ≤ lMax x) :
    ∃ d, ComputableInOWithOutput g encIn encOut
      (fun x => (encIn x).length + ((elems x).length + 1) * (lMax x + 1) ^ d)
      (fun x => (encIn x).length + ((elems x).length + 1) * (lMax x + 1) ^ d) := by
  obtain ⟨cn, dn, _, _, _, tmn, htn⟩ := Internal.NormalForm.polyTime hnext
  obtain ⟨ce, de, _, _, _, tme, hte⟩ := Internal.NormalForm.polyTime hemit
  obtain ⟨cf, hf⟩ := computableInTimeAndSpace_of_const (encIn := encS) (encOut := encUnit) ()
  let d := max dn de + 1
  let K := 3 ^ d * (cn + ce + 1) + 4
  have hstep (x : γ) (j : ℕ) (hj : j < (elems x).length) :
      cn * ((encProd encS encA (streamState (init x) next (elems x) j, (elems x)[j])).length + 1) ^
          dn ≤ cn * (3 ^ d * (lMax x + 1) ^ d) ∧
      ce * ((encProd encS encA (streamState (init x) next (elems x) j, (elems x)[j])).length + 1) ^
          de ≤ ce * (3 ^ d * (lMax x + 1) ^ d) := by
    have hs0 := hS x j hj.le
    have ha := hA x j hj
    have hlen : (encProd encS encA (streamState (init x) next (elems x) j,
        (elems x)[j])).length + 1 ≤ 3 * (lMax x + 1) := by enc_len
    have hp {e : ℕ} (he : e ≤ d) := (Nat.pow_le_pow_left hlen e).trans
      ((Nat.pow_le_pow_right (by omega) he).trans_eq (Nat.mul_pow _ _ _))
    exact ⟨Nat.mul_le_mul_left _ (hp (by omega)), Nat.mul_le_mul_left _ (hp (by omega))⟩
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.streamFold_pair_sum
    (g := g) (encOut := encOut) (encF := encUnit) r tok htok hread init elems hL
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace ⟨_, _, inferInstance, tmn, htn⟩)
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace ⟨_, _, inferInstance, tme, hte⟩)
    hf (fun x => by simp [hg x, encUnit_apply])
    (roundCost := fun x _ => K * (lMax x + 1) ^ d)
    (sMax := fun x => K * (lMax x + 1) ^ d) (lMax := lMax)
    (fun x j hj => by
      obtain ⟨h1, h2⟩ := hstep x j hj
      have hl1 : lMax x + 1 ≤ (lMax x + 1) ^ d := Nat.le_self_pow (by omega) _
      have h3 : 3 * (lMax x + 1) ^ d ≤ 3 ^ d * (lMax x + 1) ^ d :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 3)
      dsimp only [K]
      linarith [hS x j hj.le, hS x (j + 1) hj, hA x j hj, h1, h2, hl1, h3])
    (fun x j hj => by
      obtain ⟨h1, h2⟩ := hstep x j hj
      have hsum : cn * (3 ^ d * (lMax x + 1) ^ d) + ce * (3 ^ d * (lMax x + 1) ^ d) ≤
          K * (lMax x + 1) ^ d := by
        rw [show cn * (3 ^ d * (lMax x + 1) ^ d) + ce * (3 ^ d * (lMax x + 1) ^ d) =
          (3 ^ d * (cn + ce)) * (lMax x + 1) ^ d by ring]
        exact Nat.mul_le_mul_right _ (by
          dsimp only [K]
          nlinarith [Nat.one_le_pow d 3 (by omega)])
      omega) hS hA
  refine ⟨d, ComputableInOWithOutput.of_bounds hc (c * (cf + K + 4))
    (fun x => by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c (streamFold_pair_sum_poly_bounds cf K d _ _ _ (by omega)).1)
    (fun x => by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left c ((by omega :
        0 + K * (lMax x + 1) ^ d + lMax x + 1 ≤ cf + K * (lMax x + 1) ^ d + lMax x + 1).trans
        (streamFold_pair_sum_poly_bounds cf K d _ _ _ (by omega)).2))
    (fun x => (hc.length_le x).trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c (streamFold_pair_sum_poly_bounds cf K d _ _ _ (by omega)).1))⟩

private theorem packFixedList_eq_streamEmit (W : ℕ) (xs : List (List Bool)) :
    packFixedList W xs = streamEmit (fun p : ℕ × List Bool => p.1)
      (fun p => padDelimited p.1 p.2) W xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold packFixedList at ih ⊢
    simp [streamEmit, ih]

/-- Strictly linear-time, zero-log certificate for fixed-width packing `packFixedList`. -/
theorem computableInOWithOutput_packFixedList :
    ∃ d, ComputableInOWithOutput (fun q : ℕ × List (List Bool) => packFixedList q.1 q.2)
      (encProd encUnary (encList encBits)) encBits
      (fun q => (encProd encUnary (encList encBits) q).length +
        (q.2.length + 1) * (q.1 + listMax List.length q.2 + 1) ^ d)
      (fun q => (encProd encUnary (encList encBits) q).length +
        (q.2.length + 1) * (q.1 + listMax List.length q.2 + 1) ^ d) := by
  obtain ⟨d, hd⟩ := streamFold_pair_sum_poly (encA := encBits) (encS := encUnary) (encE := encBits)
    (encIn := encProd encUnary (encList encBits)) (encOut := encBits) frameValueReader
    (fun a : List Bool => delimit a) (fun a => delimit_ne_nil a)
    (fun a rest => read_frameValueReader a rest)
    Prod.fst Prod.snd (fun q => encProd_apply q)
    (next := fun p : ℕ × List Bool => p.1) (emit := fun p => padDelimited p.1 p.2)
    (g := fun q => packFixedList q.1 q.2) (by polytime) computableInPolyTime_padDelimited
    (fun q => packFixedList_eq_streamEmit q.1 q.2)
    (lMax := fun q => q.1 + listMax List.length q.2)
    (fun q j _ => by
      have hst : streamState q.1 (fun p : ℕ × List Bool => p.1) q.2 j = q.1 := by
        simp [streamState]
      rw [hst]
      enc_len)
    (fun q j hj => by
      have hm := le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encBits_apply]
      omega)
  exact ⟨d, hd⟩

/-- Strictly linear-time, zero-log certificate for `unpackInterleaved`. -/
theorem computableInOWithOutput_unpackInterleaved :
    ∃ d, ComputableInOWithOutput (fun q : ℕ × List Bool => unpackInterleaved q.1 q.2)
      (encProd encUnary encBits) (encList (encProd encBits encBits))
      (fun q => (encProd encUnary encBits q).length + (q.2.length + 1) * (q.1 + 1) ^ d)
      (fun q => (encProd encUnary encBits q).length + (q.2.length + 1) * (q.1 + 1) ^ d) := by
  let reader : InputReader Bool Unit := ⟨(), fun _ b => (none, some b)⟩
  have hinit : ComputableInOWithOutput (fun q : ℕ × List Bool => ((q.1, ([] : List Bool)), q.2))
      (encProd encUnary encBits) (encProd (encProd encUnary encBits) encBits)
      (fun q => (encProd encUnary encBits q).length)
      (fun q => (encProd encUnary encBits q).length) :=
    (((ComputableInOWithOutput.fst encUnary encBits).prod
      (ComputableInOWithOutput.const ([] : List Bool))).prod
      (ComputableInOWithOutput.snd encUnary encBits)).mono 3 (fun _ => by omega) (fun _ => by omega)
  obtain ⟨d, hd⟩ := streamFold_pair_sum_poly (encOut := encBits)
    (encA := encBool) (encS := encProd encUnary encBits) (encE := encList (encProd encBits encBits))
    (encIn := encProd (encProd encUnary encBits) encBits)
    reader (fun b => [b]) (fun _ => List.cons_ne_nil _ _)
    (fun a rest => by simp [reader, InputReader.read])
    Prod.fst Prod.snd (fun p => by simp [encProd_apply])
    computableInPolyTime_unpackStep computableInPolyTime_unpackEmit
    (g := fun p => encList (encProd encBits encBits) (unpackInterleavedFrom p.1.1 p.1.2 p.2))
    (fun p => by simpa [encBits_apply] using unpackInterleavedFrom_eq_streamEmit p.1.1 p.1.2 p.2)
    (lMax := fun p => 6 * p.1.1 + p.1.2.length + 4)
    (fun p j _ => by
      rcases p with ⟨⟨W, buf⟩, bits⟩
      obtain ⟨h1, h2⟩ := length_streamState_unpackStep_le W buf bits j
      rw [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, h1]
      dsimp only
      omega)
    (fun _ _ _ => by simp [encBool_apply])
  have hcomp := (hd.comp hinit).of_enc_eq (encC := encList (encProd encBits encBits)) fun _ => rfl
  have hbd (q : ℕ × List Bool) :
      (encProd encUnary encBits q).length +
        ((encProd (encProd encUnary encBits) encBits ((q.1, []), q.2)).length +
          (q.2.length + 1) * (6 * q.1 + ([] : List Bool).length + 4 + 1) ^ d) ≤
        (7 ^ d + 6) *
          ((encProd encUnary encBits q).length + (q.2.length + 1) * (q.1 + 1) ^ d + 1) := by
    have hlen : (encProd (encProd encUnary encBits) encBits ((q.1, []), q.2)).length ≤
        3 * (encProd encUnary encBits q).length + 3 := by enc_len
    have hpow : (6 * q.1 + ([] : List Bool).length + 4 + 1) ^ d ≤ 7 ^ d * (q.1 + 1) ^ d :=
      (Nat.pow_le_pow_left (show 6 * q.1 + 0 + 4 + 1 ≤ 7 * (q.1 + 1) by omega) d).trans_eq
        (Nat.mul_pow 7 _ d)
    have hmul : (q.2.length + 1) * (6 * q.1 + ([] : List Bool).length + 4 + 1) ^ d ≤
        7 ^ d * ((q.2.length + 1) * (q.1 + 1) ^ d) := by
      rw [show 7 ^ d * ((q.2.length + 1) * (q.1 + 1) ^ d) =
        (q.2.length + 1) * (7 ^ d * (q.1 + 1) ^ d) by ring]
      exact Nat.mul_le_mul_left _ hpow
    set A := (encProd encUnary encBits q).length
    set B := (q.2.length + 1) * (q.1 + 1) ^ d
    have hrhs : 4 * A + 3 + 7 ^ d * B ≤ (7 ^ d + 6) * (A + B + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  exact ⟨d, hcomp.mono (7 ^ d + 6) hbd hbd⟩

private theorem zipFixedBits_cost_bound (d1 d2 : ℕ)
    (p : ℕ × (List (List Bool) × List (List Bool))) :
    let encIn := encProd encUnary (encProd (encList encBits) (encList encBits))
    let d := max d1 (d2 + 1)
    (encIn p).length + ((encIn p).length + (encIn p).length +
      ((encProd encUnary (encList encBits) (p.1, p.2.1)).length +
        (p.2.1.length + 1) * (p.1 + listMax List.length p.2.1 + 1) ^ d1) +
      ((encIn p).length + (encIn p).length +
        ((encProd encUnary (encList encBits) (p.1, p.2.2)).length +
          (p.2.2.length + 1) * (p.1 + listMax List.length p.2.2 + 1) ^ d1))) +
      ((encProd encUnary encBits (p.1, interleaveBitsT.run ()
        (packFixedList p.1 p.2.1) (packFixedList p.1 p.2.2))).length +
        ((interleaveBitsT.run () (packFixedList p.1 p.2.1) (packFixedList p.1 p.2.2)).length +
          1) * (p.1 + 1) ^ d2) ≤
    24 * ((encIn p).length + (p.2.1.length + p.2.2.length + 1) *
      (p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1) ^ d + 1) := by
  intro encIn d
  set M := p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1
  have hM1 : (p.1 + listMax List.length p.2.1 + 1) ^ d1 ≤ M ^ d :=
    (Nat.pow_le_pow_left (by omega) d1).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hM2 : (p.1 + listMax List.length p.2.2 + 1) ^ d1 ≤ M ^ d :=
    (Nat.pow_le_pow_left (by omega) d1).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hM3 : (p.1 + 1) ^ (d2 + 1) ≤ M ^ d :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hp1 : 2 * p.1 + 1 ≤ (encIn p).length := by
    have h := length_encProd encUnary (encProd (encList encBits) (encList encBits)) p
    simp only [encUnary_apply, List.length_replicate] at h
    dsimp only [encIn]
    omega
  have hpack (l : List (List Bool)) (hl : (encList encBits l).length ≤ (encIn p).length) :
      (encProd encUnary (encList encBits) (p.1, l)).length ≤ 2 * (encIn p).length := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    dsimp only
    omega
  have hpack1 := hpack p.2.1
    ((length_le_encProd_left (encList encBits) (encList encBits) p.2).trans
      (length_le_encProd_right encUnary _ p))
  have hpack2 := hpack p.2.2
    ((length_le_encProd_right (encList encBits) (encList encBits) p.2).trans
      (length_le_encProd_right encUnary _ p))
  have hilen : (interleaveBitsT.run () (packFixedList p.1 p.2.1)
      (packFixedList p.1 p.2.2)).length ≤ 4 * (p.2.1.length + p.2.2.length + 1) * (p.1 + 1) := by
    rw [length_interleaveBitsT_run, length_packFixedList, length_packFixedList]
    have hmin : min (p.2.1.length * (2 * p.1 + 1)) (p.2.2.length * (2 * p.1 + 1)) ≤
        (p.2.1.length + p.2.2.length) * (2 * p.1 + 1) :=
      (Nat.min_le_left _ _).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    nlinarith
  have hiterm : ((interleaveBitsT.run () (packFixedList p.1 p.2.1)
      (packFixedList p.1 p.2.2)).length + 1) * (p.1 + 1) ^ d2 ≤
      5 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) := by
    calc ((interleaveBitsT.run () _ _).length + 1) * (p.1 + 1) ^ d2
        ≤ (5 * (p.2.1.length + p.2.2.length + 1) * (p.1 + 1)) * (p.1 + 1) ^ d2 :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = 5 * ((p.2.1.length + p.2.2.length + 1) * (p.1 + 1) ^ (d2 + 1)) := by
          rw [pow_succ]
          ring
      _ ≤ 5 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hM3)
  have hM1p : p.1 + 1 ≤ M ^ d :=
    (show p.1 + 1 ≤ M by omega).trans (Nat.le_self_pow (by
      dsimp only [d]
      omega) M)
  have hpair : (encProd encUnary encBits (p.1, interleaveBitsT.run ()
      (packFixedList p.1 p.2.1) (packFixedList p.1 p.2.2))).length ≤
      2 * (encIn p).length + 5 * ((p.2.1.length + p.2.2.length + 1) * M ^ d) := by
    rw [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    nlinarith
  have hm1 : (p.2.1.length + 1) * (p.1 + listMax List.length p.2.1 + 1) ^ d1 ≤
      (p.2.1.length + p.2.2.length + 1) * M ^ d := Nat.mul_le_mul (by omega) hM1
  have hm2 : (p.2.2.length + 1) * (p.1 + listMax List.length p.2.2 + 1) ^ d1 ≤
      (p.2.1.length + p.2.2.length + 1) * M ^ d := Nat.mul_le_mul (by omega) hM2
  linarith

/-- Strictly linear-time, zero-log certificate for `zipFixedBits`: time and charged workspace are
`O(|in| + (|xs| + |ys| + 1) * (W + maxLen xs + maxLen ys + 1) ^ d)`. -/
theorem computableInOWithOutput_zipFixedBits :
    ∃ d, ComputableInOWithOutput
      (fun p : ℕ × (List (List Bool) × List (List Bool)) => zipFixedBits p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encBits) (encList encBits)))
      (encList (encProd encBits encBits))
      (fun p => (encProd encUnary (encProd (encList encBits) (encList encBits)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1) ^ d)
      (fun p => (encProd encUnary (encProd (encList encBits) (encList encBits)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax List.length p.2.1 + listMax List.length p.2.2 + 1) ^ d) := by
  let encIn := encProd encUnary (encProd (encList encBits) (encList encBits))
  obtain ⟨d1, hpack⟩ := computableInOWithOutput_packFixedList
  obtain ⟨d2, hunpack⟩ := computableInOWithOutput_unpackInterleaved
  have hfst : ComputableInOWithOutput (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.1)
      encIn encUnary (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.fst encUnary _
  have hxs : ComputableInOWithOutput (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.2.1)
      encIn (encList encBits) (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.fst' (ComputableInOWithOutput.snd encUnary _)
  have hys : ComputableInOWithOutput (fun p : ℕ × (List (List Bool) × List (List Bool)) => p.2.2)
      encIn (encList encBits) (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.snd' (ComputableInOWithOutput.snd encUnary _)
  have hp1 := hpack.comp (hfst.prod hxs)
  have hp2 := hpack.comp (hfst.prod hys)
  have hinter :=
    (ComputableInOWithOutput.of_linear (interleaveBitsT.computableInDegree (enc₁ := encBits)
      (enc₂ := encBits) (encOut := encBits) (f := fun q => interleaveBitsT.run () q.1 q.2)
      fun _ => rfl)).comp_linear (hp1.prod hp2)
  have hfull := hunpack.comp (hfst.prod hinter)
  exact ⟨max d1 (d2 + 1), hfull.mono 24 (zipFixedBits_cost_bound d1 d2)
    (zipFixedBits_cost_bound d1 d2)⟩

/-- Typed strictly linear-time fixed-width list zipping via `zipFixedBits` and total decoders. -/
@[expose] def zipFixed {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (decA : List Bool → α) (decB : List Bool → β) (W : ℕ) (xs : List α) (ys : List β) :
    List (α × β) :=
  (zipFixedBits W (xs.map encA) (ys.map encB)).map fun p => (decA p.1, decB p.2)

/-- When `decA, decB` invert `encA, encB` and every encoded element has length `≤ W`,
`zipFixed` equals `xs.zip ys` identically. -/
theorem zipFixed_eq_zip {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {decA : List Bool → α} {decB : List Bool → β}
    (hdecA : ∀ a, decA (encA a) = a) (hdecB : ∀ b, decB (encB b) = b)
    {W : ℕ} {xs : List α} {ys : List β}
    (hx : ∀ x ∈ xs, (encA x).length ≤ W) (hy : ∀ y ∈ ys, (encB y).length ≤ W) :
    zipFixed encA encB decA decB W xs ys = xs.zip ys := by
  unfold zipFixed
  rw [zipFixedBits_eq_zip
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨x, hxm, rfl⟩
      exact hx x hxm)
    (fun w hw => by
      rcases List.mem_map.mp hw with ⟨y, hym, rfl⟩
      exact hy y hym)]
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp [hdecA, hdecB, ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb))]

private theorem zipFixed_map_bound (W N M d dm : ℕ) (hd : max dm 1 ≤ d) (hWM : W + 1 ≤ M)
    (xs ys : List (List Bool)) (hcard : min xs.length ys.length ≤ N) :
    let zs := zipFixedBits W xs ys
    (encProd encUnit (encList (encProd encBits encBits)) ((), zs)).length +
      (zs.length + 1) *
        ((encUnit ()).length + listMax (fun q => (encProd encBits encBits q).length) zs + 1) ^
          dm ≤
      (14 + 7 ^ dm) * ((N + 1) * M ^ d + 1) := by
  intro zs
  have hMpos : 1 ≤ M := by omega
  have hMd : M ≤ M ^ d := Nat.le_self_pow (by omega) M
  have hzsCard : zs.length ≤ N := by
    rw [length_zipFixedBits]
    exact hcard
  have hzsElem : ∀ q ∈ zs, (encProd encBits encBits q).length ≤ 6 * W + 4 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_zipFixedBits_length_le W xs ys hq
    enc_len
  have hzsEnc : (encList (encProd encBits encBits) zs).length ≤ 13 * ((N + 1) * M ^ d) := by
    have hl := length_encList_le (encProd encBits encBits) zs hzsElem
    have hM : 2 * (6 * W + 4) + 1 ≤ 13 * M ^ d :=
      (by omega : 2 * (6 * W + 4) + 1 ≤ 13 * M).trans (Nat.mul_le_mul_left 13 hMd)
    calc (encList (encProd encBits encBits) zs).length
        ≤ (N + 1) * (2 * (6 * W + 4) + 1) := hl.trans (Nat.mul_le_mul_right _ (by omega))
      _ ≤ (N + 1) * (13 * M ^ d) := Nat.mul_le_mul_left _ hM
      _ = 13 * ((N + 1) * M ^ d) := by ring
  have hpair : (encProd encUnit (encList (encProd encBits encBits)) ((), zs)).length ≤
      1 + 13 * ((N + 1) * M ^ d) := by
    rw [length_encProd, encUnit_apply, List.length_nil]
    dsimp only
    omega
  have hpow : ((encUnit ()).length + listMax (fun q => (encProd encBits encBits q).length) zs +
      1) ^ dm ≤ 7 ^ dm * M ^ d := by
    have h1 : (encUnit ()).length + listMax (fun q => (encProd encBits encBits q).length) zs +
        1 ≤ 7 * M := by
      have := listMax_le hzsElem
      simp only [encUnit_apply, List.length_nil]
      omega
    calc _ ≤ (7 * M) ^ dm := Nat.pow_le_pow_left h1 dm
      _ = 7 ^ dm * M ^ dm := Nat.mul_pow 7 M dm
      _ ≤ 7 ^ dm * M ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMpos (by omega))
  have hmap : (zs.length + 1) * ((encUnit ()).length +
      listMax (fun q => (encProd encBits encBits q).length) zs + 1) ^ dm ≤
      7 ^ dm * ((N + 1) * M ^ d) := by
    rw [show 7 ^ dm * ((N + 1) * M ^ d) = (N + 1) * (7 ^ dm * M ^ d) by ring]
    exact Nat.mul_le_mul (by omega) hpow
  have h7 : 1 ≤ 7 ^ dm := Nat.one_le_pow dm 7 (by omega)
  nlinarith

private theorem zipFixed_cost_bound {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (dz dm : ℕ) (p : ℕ × (List α × List β)) :
    let encIn := encProd encUnary (encProd (encList encA) (encList encB))
    let encRaw := encProd encUnary (encProd (encList encBits) (encList encBits))
    let zs := zipFixedBits p.1 (p.2.1.map encA) (p.2.2.map encB)
    let M := p.1 + listMax (fun x => (encA x).length) p.2.1 +
      listMax (fun y => (encB y).length) p.2.2 + 1
    let d := max dz (max dm 1)
    let B := (encRaw (p.1, (p.2.1.map encA, p.2.2.map encB))).length +
      ((p.2.1.map encA).length + (p.2.2.map encB).length + 1) *
        (p.1 + listMax List.length (p.2.1.map encA) +
          listMax List.length (p.2.2.map encB) + 1) ^ dz
    (encIn p).length + B +
      ((encProd encUnit (encList (encProd encBits encBits)) ((), zs)).length +
        (zs.length + 1) *
          ((encUnit ()).length + listMax (fun q => (encProd encBits encBits q).length) zs + 1) ^
            dm) ≤
      (16 + 7 ^ dm) * ((encIn p).length + (p.2.1.length + p.2.2.length + 1) * M ^ d + 1) := by
  intro encIn encRaw zs M d B
  have hml1 : listMax List.length (p.2.1.map encA) =
      listMax (fun x => (encA x).length) p.2.1 := by
    simp [listMax, List.map_map, Function.comp_def]
  have hml2 : listMax List.length (p.2.2.map encB) =
      listMax (fun y => (encB y).length) p.2.2 := by
    simp [listMax, List.map_map, Function.comp_def]
  have hencEq : (encRaw (p.1, (p.2.1.map encA, p.2.2.map encB))).length = (encIn p).length := by
    dsimp only [encIn, encRaw]
    rw [encProd_apply, encProd_apply, encProd_apply, encProd_apply,
      ← encList_eq_encList_bits_map, ← encList_eq_encList_bits_map]
  have hB : B ≤ (encIn p).length + (p.2.1.length + p.2.2.length + 1) * M ^ d := by
    dsimp only [B, M]
    rw [hencEq, hml1, hml2, List.length_map, List.length_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))) _
  have hmin : min (p.2.1.map encA).length (p.2.2.map encB).length ≤
      p.2.1.length + p.2.2.length := by
    rw [List.length_map, List.length_map]
    exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have hmap := zipFixed_map_bound p.1 (p.2.1.length + p.2.2.length) M d dm (le_max_right _ _)
    (by
      dsimp only [M]
      omega) (p.2.1.map encA) (p.2.2.map encB) hmin
  have h7 : 1 ≤ 7 ^ dm := Nat.one_le_pow dm 7 (by omega)
  dsimp only [zs] at hmap ⊢
  nlinarith

/-- Strictly linear-time, zero-log `ComputableInOWithOutput` certificate for typed `zipFixed`. -/
theorem computableInOWithOutput_zipFixed {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {decA : List Bool → α} {decB : List Bool → β}
    (hdecA : ComputableInPolyTime decA encBits encA)
    (hdecB : ComputableInPolyTime decB encBits encB) :
    ∃ d, ComputableInOWithOutput
      (fun p : ℕ × (List α × List β) => zipFixed encA encB decA decB p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encA) (encList encB)))
      (encList (encProd encA encB))
      (fun p => (encProd encUnary (encProd (encList encA) (encList encB)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax (fun x => (encA x).length) p.2.1 +
            listMax (fun y => (encB y).length) p.2.2 + 1) ^ d)
      (fun p => (encProd encUnary (encProd (encList encA) (encList encB)) p).length +
        (p.2.1.length + p.2.2.length + 1) *
          (p.1 + listMax (fun x => (encA x).length) p.2.1 +
            listMax (fun y => (encB y).length) p.2.2 + 1) ^ d) := by
  let encIn := encProd encUnary (encProd (encList encA) (encList encB))
  let encRaw := encProd encUnary (encProd (encList encBits) (encList encBits))
  obtain ⟨dz, hz⟩ := computableInOWithOutput_zipFixedBits
  have hraw : ComputableInOWithOutput
      (fun p : ℕ × (List α × List β) => zipFixedBits p.1 (p.2.1.map encA) (p.2.2.map encB))
      encIn (encList (encProd encBits encBits)) _ _ :=
    hz.of_encIn_eq (fun p : ℕ × (List α × List β) => (p.1, (p.2.1.map encA, p.2.2.map encB)))
      fun p => by
        dsimp only [encIn, encRaw]
        rw [encProd_apply, encProd_apply, encProd_apply, encProd_apply,
          ← encList_eq_encList_bits_map, ← encList_eq_encList_bits_map]
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith (encS := encUnit)
    (encA := encProd encBits encBits) (encB := encProd encA encB)
    (fun q : Unit × (List Bool × List Bool) => (decA q.2.1, decB q.2.2))
    ((hdecA.comp (by polytime)).prod (hdecB.comp (by polytime)))
  have hcomp := hm.comp ((ComputableInOWithOutput.constZero ()).prod hraw)
  refine ⟨max dz (max dm 1),
    (hcomp.mono (16 + 7 ^ dm) (fun p => ?_) (fun p => ?_)).of_enc_eq fun _ => rfl⟩
  · simpa only [Function.comp_def] using zipFixed_cost_bound encA encB dz dm p
  · have h := zipFixed_cost_bound encA encB dz dm p
    dsimp only [Function.comp_def, encIn, encRaw] at h ⊢
    omega

private theorem encList_replicate_eq {α : Type} (encA : α ↪ List Bool) (a : α) (n : ℕ) :
    ((List.range n).map fun _ => delimit (encA a)).flatten ++ [] =
      encList encA (List.replicate n a) := by
  rw [List.append_nil]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, ih, List.replicate_succ', encList_append, encList_cons,
      encList_nil, List.append_nil]

private theorem replicate_linear_step_le (c c3 K n L : ℕ) :
    c * (c3 + n * (K * (L + 1)) + L + 1) ≤ (c * (c3 + K + 2) + 3) * ((n + 1) * (L + 1) + 1) := by
  have hK : n * (K * (L + 1)) ≤ K * ((n + 1) * (L + 1)) := by
    rw [show n * (K * (L + 1)) = K * (n * (L + 1)) by ring]
    exact Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hb : L ≤ (n + 1) * (L + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hsum : c3 + n * (K * (L + 1)) + L + 1 ≤ (c3 + K + 2) * ((n + 1) * (L + 1) + 1) := by
    nlinarith
  calc c * _ ≤ c * ((c3 + K + 2) * ((n + 1) * (L + 1) + 1)) := Nat.mul_le_mul_left c hsum
    _ = (c * (c3 + K + 2)) * ((n + 1) * (L + 1) + 1) := by ring
    _ ≤ (c * (c3 + K + 2) + 3) * ((n + 1) * (L + 1) + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- Strictly linear-time, zero-log `List.replicate` on `(a, n)` with unary `n`. -/
theorem computableInOWithOutput_replicate_linear {α : Type} (encA : α ↪ List Bool) :
    ComputableInOWithOutput (fun p : α × ℕ => List.replicate p.2 p.1)
      (encProd encA encUnary) (encList encA)
      (fun p => (p.2 + 1) * ((encA p.1).length + 1))
      (fun p => (p.2 + 1) * ((encA p.1).length + 1)) := by
  obtain ⟨c1, h1, _⟩ := ComputableInOWithOutput.of_linear
    (ComputableInDegree.of_eq (f := (id : α → α)) (encIn := encA) (encMid := encA) fun _ => rfl)
  obtain ⟨c2, h2, _⟩ := ComputableInOWithOutput.of_linear
    (ComputableInDegree.of_delimit (f := fun a : α => delimit (encA a)) (encIn := encA)
      (encMid := encBits) fun _ => rfl)
  obtain ⟨c3, h3⟩ := computableInTimeAndSpace_of_const (encIn := encA) (encOut := encBits)
    ([] : List Bool)
  let K := c1 + c2 + 3
  obtain ⟨c, hc⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum
    (f := (id : α → α)) (emit := fun a => delimit (encA a)) (finish := fun _ => []) h1 h2 h3
    (R := fun p _ => K * ((encA p.1).length + 1))
    (Q := fun p => (c1 + c2) * ((encA p.1).length + 1))
    (B := fun p => (encA p.1).length)
    (fun p _ _ => by
      simp only [Function.iterate_id, id_eq]
      dsimp only [K]
      nlinarith)
    (fun p _ _ => by
      simp only [Function.iterate_id, id_eq]
      nlinarith)
    (fun p _ _ => by
      simp only [Function.iterate_id, id_eq]
      exact le_rfl)
  have hbits : ComputableInOWithOutput
      (fun x : α × ℕ => ((List.range x.2).map fun i => delimit (encA (id^[i] x.1))).flatten ++ [])
      (encProd encA encUnary) encBits
      (fun p => (p.2 + 1) * ((encA p.1).length + 1))
      (fun p => (p.2 + 1) * ((encA p.1).length + 1)) := by
    refine ComputableInOWithOutput.of_bounds hc (c * (c3 + K + 2) + 3) (fun p => ?_) (fun p => ?_)
      (fun p => ?_)
    · simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
        replicate_linear_step_le c c3 K p.2 (encA p.1).length
    · have hb : (encA p.1).length + 1 ≤ (p.2 + 1) * ((encA p.1).length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hsum : 0 + (c1 + c2) * ((encA p.1).length + 1) + (encA p.1).length + 1 ≤
          (c3 + K + 2) * ((p.2 + 1) * ((encA p.1).length + 1) + 1) := by
        dsimp only [K]
        nlinarith
      calc c * _ ≤ c * ((c3 + K + 2) * ((p.2 + 1) * ((encA p.1).length + 1) + 1)) :=
            Nat.mul_le_mul_left c hsum
        _ = (c * (c3 + K + 2)) * ((p.2 + 1) * ((encA p.1).length + 1) + 1) := by ring
        _ ≤ (c * (c3 + K + 2) + 3) * ((p.2 + 1) * ((encA p.1).length + 1) + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · simp only [Function.iterate_id, id_eq, encBits_apply, encList_replicate_eq]
      have hl := length_encList_le encA (List.replicate p.2 p.1) (b := (encA p.1).length)
        (fun x hx => by rw [(List.mem_replicate.mp hx).2])
      rw [List.length_replicate] at hl
      have hout : (encList encA (List.replicate p.2 p.1)).length ≤
          3 * ((p.2 + 1) * ((encA p.1).length + 1)) := by nlinarith
      exact hout.trans (Nat.mul_le_mul (Nat.le_add_left 3 _) (Nat.le_succ _))
  exact hbits.of_enc_eq fun p => by
    simp only [Function.iterate_id, id_eq, encBits_apply]
    exact (encList_replicate_eq encA p.1 p.2).symm

/-- Strictly linear-time fixed-width zero-padding of a `List ℕ` to length `ℓ`, agreeing with
`padZero ℓ v` whenever every element of `v` has binary length `≤ W`. -/
@[expose] def padZeroFixed (W ℓ : ℕ) (v : List ℕ) : List ℕ :=
  (zipFixedBits W (v.map encNat ++ List.replicate ℓ []) (List.replicate ℓ [])).map
    fun p => ofBits p.1

/-- Whenever every entry of `v` has binary encoding length `≤ W`, `padZeroFixed W ℓ v` equals
`padZero ℓ v`. -/
theorem padZeroFixed_eq_padZero {W ℓ : ℕ} {v : List ℕ}
    (hv : ∀ x ∈ v, (encNat x).length ≤ W) :
    padZeroFixed W ℓ v = padZero ℓ v := by
  unfold padZeroFixed
  rw [zipFixedBits_eq_zip
    (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · rcases List.mem_map.mp h with ⟨x, hxm, rfl⟩
        exact hv x hxm
      · rw [(List.mem_replicate.mp h).2]
        simp)
    (fun w hw => by
      rw [(List.mem_replicate.mp hw).2]
      simp)]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_zip, List.length_append, List.length_replicate] at hi
  have hiℓ : i < ℓ := by omega
  simp only [List.getElem_map, List.getElem_zip, getElem_padZero, List.getD_eq_getElem?_getD]
  by_cases hlt : i < v.length
  · have hlt' : i < (v.map encNat).length := by simpa using hlt
    rw [List.getElem_append_left hlt', List.getElem_map]
    rw [show ofBits (encNat v[i]) = v[i] from Decoder.nat.decode_enc v[i]]
    simp [hlt]
  · have hge : (v.map encNat).length ≤ i := by simpa using Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge, List.getElem_replicate,
      List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact Decoder.nat.decode_enc 0

private theorem encList_replicate_nil_length (n : ℕ) :
    (encList encBits (List.replicate n ([] : List Bool))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encList_cons, delimit, ih]

private theorem padZeroFixed_cost_bound (dz dm : ℕ) (p : (ℕ × ℕ) × List ℕ) :
    let encIn := encProd (encProd encUnary encUnary) (encList encNat)
    let xs := p.2.map encNat ++ List.replicate p.1.2 ([] : List Bool)
    let ys := List.replicate p.1.2 ([] : List Bool)
    let zs := zipFixedBits p.1.1 xs ys
    let M := p.1.1 + listMax (fun x => (encNat x).length) p.2 + 1
    let d := max dz (max dm 1)
    let Trep := (encIn p).length + (p.1.2 + 1) * ((encBits ([] : List Bool)).length + 1)
    let Tin := (encIn p).length + ((encIn p).length + ((encIn p).length + Trep + Trep))
    let Bz := (encProd encUnary (encProd (encList encBits) (encList encBits))
      (p.1.1, (xs, ys))).length +
      (xs.length + ys.length + 1) *
        (p.1.1 + listMax List.length xs + listMax List.length ys + 1) ^ dz
    (encIn p).length + ((encIn p).length + Tin + Bz) +
      ((encProd encUnit (encList (encProd encBits encBits)) ((), zs)).length +
        (zs.length + 1) *
          ((encUnit ()).length + listMax (fun q => (encProd encBits encBits q).length) zs + 1) ^
            dm) ≤
      (48 + 7 ^ dm) * ((encIn p).length + (p.1.2 + p.2.length + 1) * M ^ d + 1) := by
  intro encIn xs ys zs M d Trep Tin Bz
  have hmlX : listMax List.length xs ≤ listMax (fun x => (encNat x).length) p.2 :=
    listMax_le fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · rcases List.mem_map.mp h with ⟨x, hxm, rfl⟩
        exact le_listMax (f := fun x => (encNat x).length) hxm
      · rw [(List.mem_replicate.mp h).2]
        simp
  have hmlY : listMax List.length ys = 0 :=
    Nat.eq_zero_of_le_zero (listMax_le fun w hw => (List.mem_replicate.mp hw).2 ▸ Nat.le_refl 0)
  have hMle : p.1.1 + 1 ≤ M := Nat.add_le_add_right (Nat.le_add_right _ _) 1
  have hMpos : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le _)).trans hMle
  have hM1 : 1 ≤ M ^ d := Nat.one_le_pow d M hMpos
  have hℓle : p.1.2 + 1 ≤ (p.1.2 + p.2.length + 1) * M ^ d :=
    (by omega : p.1.2 + 1 ≤ p.1.2 + p.2.length + 1).trans (Nat.le_mul_of_pos_right _ hM1)
  have hTrep : Trep ≤ (encIn p).length + (p.1.2 + p.2.length + 1) * M ^ d := by
    dsimp only [Trep]
    enc_len
  have hWle : p.1.1 ≤ (encIn p).length := by enc_len [encIn]
  have hvLe : (encList encBits (p.2.map encNat)).length ≤ (encIn p).length := by
    rw [← encList_eq_encList_bits_map]
    exact length_le_encProd_right (encProd encUnary encUnary) (encList encNat) p
  have hxsEnc : (encList encBits xs).length ≤ (encIn p).length + p.1.2 := by
    rw [show xs = p.2.map encNat ++ ys from rfl, encList_append, List.length_append,
      encList_replicate_nil_length]
    omega
  have hBz : Bz ≤ 6 * (encIn p).length + 7 * ((p.1.2 + p.2.length + 1) * M ^ d) + 3 := by
    have h1 : (encProd encUnary (encProd (encList encBits) (encList encBits))
        (p.1.1, (xs, ys))).length ≤ 6 * (encIn p).length + 3 * p.1.2 + 3 := by
      simp only [length_encProd, encUnary_apply, List.length_replicate, ys,
        encList_replicate_nil_length]
      omega
    have h2 : (xs.length + ys.length + 1) *
        (p.1.1 + listMax List.length xs + listMax List.length ys + 1) ^ dz ≤
        2 * ((p.1.2 + p.2.length + 1) * M ^ d) := by
      have hp : (p.1.1 + listMax List.length xs + listMax List.length ys + 1) ^ dz ≤ M ^ d :=
        (Nat.pow_le_pow_left (by omega) dz).trans (Nat.pow_le_pow_right hMpos (le_max_left _ _))
      have hlenXY : xs.length + ys.length + 1 ≤ 2 * (p.1.2 + p.2.length + 1) := by
        simp only [xs, ys, List.length_append, List.length_map, List.length_replicate]
        omega
      exact (Nat.mul_le_mul hlenXY hp).trans_eq (by ring)
    dsimp only [Bz]
    omega
  have hmin : min xs.length ys.length ≤ p.1.2 + p.2.length :=
    (Nat.min_le_right _ _).trans (by simp [ys])
  have hmap := zipFixed_map_bound p.1.1 (p.1.2 + p.2.length) M d dm (le_max_right _ _)
    hMle xs ys hmin
  have h7 : 1 ≤ 7 ^ dm := Nat.one_le_pow dm 7 (by omega)
  dsimp only [Tin, zs] at hmap ⊢
  nlinarith

/-- Strictly linear-time, zero-log `ComputableInOWithOutput` certificate for `padZeroFixed`. -/
theorem computableInOWithOutput_padZeroFixed :
    ∃ d, ComputableInOWithOutput (fun p : (ℕ × ℕ) × List ℕ => padZeroFixed p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) (encList encNat)
      (fun p => (encProd (encProd encUnary encUnary) (encList encNat) p).length +
        (p.1.2 + p.2.length + 1) * (p.1.1 + listMax (fun x => (encNat x).length) p.2 + 1) ^ d)
      (fun p => (encProd (encProd encUnary encUnary) (encList encNat) p).length +
        (p.1.2 + p.2.length + 1) * (p.1.1 + listMax (fun x => (encNat x).length) p.2 + 1) ^ d) := by
  let encIn := encProd (encProd encUnary encUnary) (encList encNat)
  have hW : ComputableInOWithOutput (fun p : (ℕ × ℕ) × List ℕ => p.1.1) encIn encUnary
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.fst' (ComputableInOWithOutput.fst _ _)
  have hℓ : ComputableInOWithOutput (fun p : (ℕ × ℕ) × List ℕ => p.1.2) encIn encUnary
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInOWithOutput.snd' (ComputableInOWithOutput.fst _ _)
  have hvBits : ComputableInOWithOutput (fun p : (ℕ × ℕ) × List ℕ => p.2.map encNat) encIn
      (encList encBits) (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    (ComputableInOWithOutput.snd (encProd encUnary encUnary) (encList encNat)).of_enc_eq fun p =>
      (encList_eq_encList_bits_map encNat p.2).symm
  have hrep : ComputableInOWithOutput
      (fun p : (ℕ × ℕ) × List ℕ => List.replicate p.1.2 ([] : List Bool))
      encIn (encList encBits) _ _ :=
    (computableInOWithOutput_replicate_linear encBits).comp
      ((ComputableInOWithOutput.constZero ([] : List Bool)).prod hℓ)
  have happ : ComputableInOWithOutput
      (fun p : (ℕ × ℕ) × List ℕ => p.2.map encNat ++ List.replicate p.1.2 [])
      encIn (encList encBits) _ _ :=
    hvBits.append hrep fun _ => encList_append _ _ _
  obtain ⟨dz, hz⟩ := computableInOWithOutput_zipFixedBits
  have hzip := hz.comp (hW.prod (happ.prod hrep))
  obtain ⟨dm, hm⟩ := computableInO_streamMapWith (encS := encUnit)
    (encA := encProd encBits encBits) (encB := encNat)
    (fun q : Unit × (List Bool × List Bool) => ofBits q.2.1)
    (Decoder.nat.computableInPolyTime.comp (by polytime))
  have hfull := hm.comp ((ComputableInOWithOutput.constZero ()).prod hzip)
  refine ⟨max dz (max dm 1), (hfull.mono (48 + 7 ^ dm) (fun p => ?_) (fun p => ?_)).of_enc_eq
    fun _ => rfl⟩
  · have h := padZeroFixed_cost_bound dz dm p
    dsimp only [Function.comp_def, encIn] at h ⊢
    omega
  · have h := padZeroFixed_cost_bound dz dm p
    dsimp only [Function.comp_def, encIn] at h ⊢
    omega

end Cslib.Crypto.AdvancedEnc.IPFE
