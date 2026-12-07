/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListHead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.Nat.Doubling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized streaming batch operations, range, gather, and zip on `MultiTapeTM`

Extends `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort` with:
* Parameterized streaming `List.map` (`computableInO_streamMapWith`),
* Streaming `List.range` (`computableInO_listRange`),
* Radix-sort-backed batch indexed lookup `List.map (table.getD · dflt)`
  (`computableInO_listMap_getD`), and
* Radix-sort-backed linear-times-polylog pointwise `List.zipWith` (`computableInO_listZipWith`).
-/

public section

namespace Turing.MultiTapeTM

open ComputableInPolyTime

private theorem nat_lt_two_pow_size (n : ℕ) : n < 2 ^ Nat.size n :=
  Nat.lt_size_self n

private theorem nat_size_le_log2_add_one (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using length_encNat_le_log2 (j := n) le_rfl

private theorem mem_zipIdx_elim {α : Type*} {L : List α} {k : ℕ} {a : α} {i : ℕ}
    (h : (a, i) ∈ L.zipIdx k) : ∃ hlt : i - k < L.length, k ≤ i ∧ a = L[i - k] := by
  induction L generalizing k with
  | nil => simp at h
  | cons b t ih =>
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨by simp, le_rfl, by simp⟩
    · obtain ⟨hlt, hk, ha⟩ := ih hmem
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      refine ⟨by simp; omega, by omega, ?_⟩
      simpa [hsub] using ha

private theorem map_finRange_val_eq_range (k : ℕ) : (List.finRange k).map Fin.val = List.range k :=
  List.ext_getElem (by simp) fun j hj1 _ => by simp

private theorem computableInO_natSize_nat :
    ∃ d, ComputableInO Nat.size encNat encNat
      (fun n => ((encNat n).length + 1) ^ d)
      (fun n => ((encNat n).length + 1) ^ d) := by
  have hpoly : ComputableInPolyTime Nat.size encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.binary_size
  obtain ⟨d, _, hdeg⟩ := hpoly.exists_degree
  exact ⟨d, hdeg.inO⟩

private theorem length_radixSortLSB {α : Type*} (b : ℕ) (L : List (List Bool × α)) :
    (radixSortLSB b L).length = L.length :=
  length_radixStep b 0 L

private theorem mem_radixSortLSB_iff {α : Type*} {b : ℕ} {L : List (List Bool × α)}
    {p : List Bool × α} : p ∈ radixSortLSB b L ↔ p ∈ L :=
  mem_radixStep_iff

/-- Single-pass linear-times-polylog `List.map` with a read-only parameter `s : σ`. -/
theorem computableInO_streamMapWith {σ α β : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (f : σ × α → β) (hf : ComputableInPolyTime f (encProd encS encA) encB) :
    ∃ d, ComputableInO (fun q : σ × List α => q.2.map fun a => f (q.1, a))
      (encProd encS (encList encA)) (encList encB)
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) * ((encS q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) *
          ((encS q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  obtain ⟨d, hd⟩ := computableInO_streamFlatMapWith (fun q : σ × α => [f q]) (hf.cons' (const []))
  exact ⟨d, (hd.of_enc_eq fun q => congrArg (encList encB) List.map_eq_flatMap).weaken
    (BigOLe.of_le fun _ => le_rfl) (BigOLe.of_le fun _ => le_rfl)⟩

private theorem computableInO_streamFilterWith {σ α : Type}
    {encS : σ ↪ List Bool} {encA : α ↪ List Bool}
    (p : σ × α → Bool) (hp : ComputableInPolyTime p (encProd encS encA) encBool) :
    ∃ d, ComputableInO (fun q : σ × List α => q.2.filter fun a => p (q.1, a))
      (encProd encS (encList encA)) (encList encA)
      (fun q => (encProd encS (encList encA) q).length +
        (q.2.length + 1) * ((encS q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d)
      (fun q => (encList encA q.2).length +
        ((encS q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : σ × α => q.1) (encProd encS encA) encS := by fun_prop
  let emit : σ × α → List α := fun q => if p q then [q.2] else []
  have hemit : ComputableInPolyTime emit (encProd encS encA) (encList encA) :=
    hp.ite ((snd encS encA).cons' (const [])) (const [])
  have hg : ∀ q : σ × List α,
      encList encA (q.2.filter fun a => p (q.1, a)) =
        streamEmit (fun r : σ × α => r.1) (fun r => encList encA (emit r)) q.1 q.2 := by
    intro ⟨s, L⟩
    induction L with
    | nil => simp [streamEmit, encList_nil]
    | cons a t ih =>
      rw [List.filter_cons, streamEmit]
      dsimp only [emit]
      cases hm : p (s, a)
      · simp only [Bool.false_eq_true, ↓reduceIte, encList_nil, List.nil_append]
        exact ih
      · simp only [↓reduceIte, encList_cons, encList_nil, List.append_nil]
        exact congrArg (_ ++ ·) ih
  let lMax : σ × List α → ℕ := fun q => (encS q.1).length + listMax (fun a => (encA a).length) q.2
  obtain ⟨d, hd⟩ := computableInO_streamFold Prod.fst Prod.snd (fun _ => rfl) hnext hemit hg
    (lMax := lMax) (B := fun q => (encList encA q.2).length)
    (fun q j _ => by rw [streamState_const]; exact Nat.le_add_right _ _)
    (fun q j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
    ⟨1, fun q => (ComputableInDegree.length_encList_filter_le encA _ q.2).trans (by omega)⟩
  exact ⟨d, hd.weaken (BigOLe.of_le fun _ => by dsimp only [lMax, encStateStream]; omega)
    (BigOLe.of_le fun _ => by dsimp only [lMax, encStateStream]; omega)⟩


/-! ### Streaming `List.zipIdx`, `List.length`, and `List.range` -/

private theorem streamState_add_one {α : Type*} (s : ℕ) (xs : List α) (j : ℕ) :
    streamState s (fun p : ℕ × α => p.1 + 1) xs j = s + (xs.take j).length := by
  have htake : ∀ (l : List α) (st : ℕ), l.foldl (fun a _ => a + 1) st = st + l.length := by
    intro l st
    induction l generalizing st with
    | nil => simp
    | cons _ t ih => simp only [List.foldl_cons, ih, List.length_cons]; omega
  exact htake (xs.take j) s

private theorem zipIdx_streamEmit {α : Type} (encA : α ↪ List Bool) (i : ℕ) (L : List α) :
    encList (encProd encA encNat) (L.zipIdx i) =
      streamEmit (fun q : ℕ × α => q.1 + 1)
        (fun q => encList (encProd encA encNat) [(q.2, q.1)]) i L := by
  induction L generalizing i with
  | nil => rfl
  | cons a t ih =>
    rw [List.zipIdx_cons, streamEmit, encList_cons, encList_cons, encList_nil, List.append_nil, ih]

/-- Single-pass linear-times-polylog `List.zipIdx` (pairing each element with its binary index). -/
private theorem computableInO_listZipIdx {α : Type} (encA : α ↪ List Bool) :
    ∃ d, ComputableInO (fun L : List α => L.zipIdx)
      (encList encA) (encList (encProd encA encNat))
      (fun L => (encList encA L).length +
        (L.length + 1) * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : ℕ × α => q.1 + 1) (encProd encNat encA) encNat :=
    binary_add' (fst encNat encA) (const 1)
  have hemit : ComputableInPolyTime (fun q : ℕ × α => [(q.2, q.1)])
      (encProd encNat encA) (encList (encProd encA encNat)) :=
    ((snd encNat encA).prod (fst encNat encA)).cons' (const [])
  let lMax : ℕ × List α → ℕ :=
    fun q => Nat.log2 (q.1 + q.2.length + 1) + listMax (fun a => (encA a).length) q.2 + 1
  obtain ⟨d, hsf⟩ := computableInO_streamFold (encA := encA) (encS := encNat)
    (encB := encProd encA encNat) Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun q : ℕ × List α => q.2.zipIdx q.1)
    (fun q => zipIdx_streamEmit encA q.1 q.2)
    (lMax := lMax)
    (B := fun q => (q.2.length + 1) * (lMax q + 1))
    (fun q j _ => by
      have hst : streamState q.1 (fun p : ℕ × α => p.1 + 1) q.2 j ≤ q.1 + q.2.length + 1 := by
        rw [streamState_add_one, List.length_take]; omega
      have hl := length_encNat_le_log2 hst
      dsimp only [lMax]; omega)
    (fun q j hj => (le_listMax (f := fun a => (encA a).length) (List.getElem_mem hj)).trans
      (by dsimp only [lMax]; omega))
    ⟨6, fun q => by
      have hm : ∀ p ∈ q.2.zipIdx q.1, (encProd encA encNat p).length ≤ 2 * lMax q + 1 := by
        intro ⟨a, idx⟩ hp
        obtain ⟨hlt, hk, rfl⟩ := mem_zipIdx_elim hp
        have hlen_a : (encA q.2[idx - q.1]).length ≤ listMax (fun a => (encA a).length) q.2 :=
          le_listMax (f := fun a => (encA a).length) (List.getElem_mem hlt)
        have hlen_i := length_encNat_le_log2 (by omega : idx ≤ q.1 + q.2.length + 1)
        rw [length_encProd]
        dsimp only [lMax]
        omega
      have hl := length_encList_le (encProd encA encNat) (q.2.zipIdx q.1) hm
      rw [List.length_zipIdx] at hl
      nlinarith⟩
  let D := max d 1
  refine ⟨D, (hsf.comp (computableInO_pair_const_id (0 : ℕ))).weaken
    ⟨2 ^ d + 6, fun L => ?_⟩ ⟨2 ^ d + 6, fun L => ?_⟩⟩
  · dsimp only [lMax, D]
    rw [length_encProd]
    dsimp only
    rw [Nat.zero_add]
    have h0 : (encNat 0).length = 0 := by decide
    have hpow := pow_shift_le
      (x := Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L)
      (k := 2) (by decide) (le_max_left d 1)
    have hmul : (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ^ d ≤
        2 ^ d * ((L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1) := by
      calc _ ≤ (L.length + 1) * (2 ^ d *
              (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1) :=
            Nat.mul_le_mul_left _ (by simpa only [Nat.add_assoc] using hpow)
        _ = _ := by ring
    have hmul' : (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ^ d ≤
        2 ^ d * ((encList encA L).length + (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1 + 1) :=
      hmul.trans (Nat.mul_le_mul_left _ (by omega))
    have hlin : 2 * (encList encA L).length + 2 * (encNat 0).length + 1 ≤
        6 * ((encList encA L).length + (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1 + 1) := by
      omega
    calc _ ≤ 2 * (encList encA L).length + 2 * (encNat 0).length + 1 +
          (L.length + 1) *
            (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ^ d := by omega
      _ ≤ 6 * _ + 2 ^ d * _ := Nat.add_le_add hlin hmul'
      _ = (2 ^ d + 6) * _ := by ring
  · dsimp only [lMax, D]
    rw [Nat.zero_add]
    have hpow : (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ^ d ≤
        2 ^ d * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1 := by
      simpa only [Nat.add_assoc] using pow_shift_le
        (x := Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L)
        (k := 2) (by decide) (le_max_left d 1)
    have hpow_m : (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ^ d ≤
        2 ^ d * ((encList encA L).length + (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1 + 1) :=
      hpow.trans (Nat.mul_le_mul_left _
        ((Nat.le_mul_of_pos_left _ (by omega : 0 < L.length + 1)).trans (by omega)))
    have hlin : (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ≤
        2 * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1 := by
      have h1 : Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 ≤
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1 :=
        Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right d 1))) _
      omega
    have hmul2 : (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ≤
        2 * ((L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1) := by
      calc _ ≤ (L.length + 1) * (2 *
              (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1) :=
            Nat.mul_le_mul_left _ hlin
        _ = _ := by ring
    have hlin2 : (encList encA L).length + (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ≤
        6 * ((encList encA L).length + (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ max d 1 + 1) := by
      omega
    calc _ ≤ (encList encA L).length + (L.length + 1) *
            (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) +
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1 + 1) ^ d := by omega
      _ ≤ 6 * _ + 2 ^ d * _ := Nat.add_le_add hlin2 hpow_m
      _ = (2 ^ d + 6) * _ := by ring

private def countSomeEmitted {α : Type*} : ℕ → List (Option α) → List ℕ
  | _, [] => []
  | i, some _ :: t => countSomeEmitted (i + 1) t
  | i, none :: t => i :: countSomeEmitted i t

private theorem countSomeEmitted_map_some_append_none {α : Type*} (i : ℕ) (L : List α) :
    countSomeEmitted i (L.map some ++ [none]) = [i + L.length] := by
  induction L generalizing i with
  | nil => simp [countSomeEmitted]
  | cons _ t ih =>
    simp only [List.map_cons, List.cons_append, countSomeEmitted, ih, List.length_cons]
    congr 1; omega

private theorem countSomeEmitted_bounds {α : Type*} (i : ℕ) (xs : List (Option α)) :
    (countSomeEmitted i xs).length ≤ xs.length ∧
      ∀ v ∈ countSomeEmitted i xs, v ≤ i + xs.length := by
  induction xs generalizing i with
  | nil => simp [countSomeEmitted]
  | cons o t ih =>
    cases o with
    | none =>
      obtain ⟨hl, hm⟩ := ih i
      refine ⟨by simpa only [countSomeEmitted, List.length_cons] using Nat.succ_le_succ hl, ?_⟩
      intro v hv
      simp only [countSomeEmitted, List.mem_cons] at hv
      rcases hv with rfl | hv
      · omega
      · exact (hm v hv).trans (by simp)
    | some _ =>
      obtain ⟨hl, hm⟩ := ih (i + 1)
      refine ⟨by simp only [countSomeEmitted, List.length_cons]; omega, ?_⟩
      intro v hv
      exact (hm v hv).trans (by simp; omega)

/-- Single-pass linear-times-polylog binary `List.length`. -/
private theorem computableInO_listLength_nat {α : Type} (encA : α ↪ List Bool) :
    ∃ d, ComputableInO (List.length : List α → ℕ) (encList encA) encNat
      (fun L => (encList encA L).length +
        (L.length + 1) * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) *
          (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := computableInO_streamMap (encA := encA) (encB := encOption encA)
    (Option.some (α := α)) (optionSome encA)
  let next : ℕ × Option α → ℕ := fun q => if q.2.isSome then q.1 + 1 else q.1
  let emit : ℕ × Option α → List ℕ := fun q => if q.2.isSome then [] else [q.1]
  have hnext : ComputableInPolyTime next (encProd encNat (encOption encA)) encNat :=
    (optionIsSome (snd encNat (encOption encA))).ite
      (binary_add' (fst _ _) (const 1)) (fst _ _)
  have hemit : ComputableInPolyTime emit (encProd encNat (encOption encA)) (encList encNat) :=
    (optionIsSome (snd encNat (encOption encA))).ite
      (const []) ((fst _ _).cons' (const []))
  have hstream : ∀ (i : ℕ) (xs : List (Option α)),
      encList encNat (countSomeEmitted i xs) =
        streamEmit next (fun q => encList encNat (emit q)) i xs := by
    intro i xs
    induction xs generalizing i with
    | nil => rfl
    | cons o t ih =>
      cases o <;>
        simp [countSomeEmitted, streamEmit, next, emit, encList_cons, encList_nil, ih]
  have hstate_le : ∀ (i : ℕ) (xs : List (Option α)) (j : ℕ),
      streamState i next xs j ≤ i + xs.length := by
    intro i xs j
    have hrec : ∀ (l : List (Option α)) (st : ℕ),
        l.foldl (fun a b => next (a, b)) st ≤ st + l.length := by
      intro l st
      induction l generalizing st with
      | nil => simp
      | cons o t ih =>
        rw [List.foldl_cons, List.length_cons]
        have h1 := ih (next (st, o))
        cases o <;> simp only [next, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          ↓reduceIte] at h1 ⊢ <;> omega
    exact (hrec (xs.take j) i).trans (by rw [List.length_take]; omega)
  let lMax : ℕ × List (Option α) → ℕ :=
    fun q => Nat.log2 (q.1 + q.2.length + 1) +
      listMax (fun o => (encOption encA o).length) q.2 + 1
  obtain ⟨df, hsf⟩ := computableInO_streamFold (encA := encOption encA) (encS := encNat)
    (encB := encNat) (encIn := encProd encNat (encList (encOption encA)))
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun q : ℕ × List (Option α) => countSomeEmitted q.1 q.2)
    (fun q => hstream q.1 q.2)
    (lMax := lMax)
    (B := fun q => (q.2.length + 1) * (lMax q + 1))
    (fun q j _ => by
      have hl := length_encNat_le_log2
        (by have := hstate_le q.1 q.2 j; omega : streamState q.1 next q.2 j ≤ q.1 + q.2.length + 1)
      dsimp only [lMax]; omega)
    (fun q j hj => (le_listMax (f := fun o => (encOption encA o).length)
      (List.getElem_mem hj)).trans (by dsimp only [lMax]; omega))
    ⟨3, fun q => by
      obtain ⟨hl, hm⟩ := countSomeEmitted_bounds q.1 q.2
      have hle := length_encList_le encNat (countSomeEmitted q.1 q.2) (b := lMax q) fun v hv => by
        have h1 := length_encNat_le_log2
          (by have := hm v hv; omega : v ≤ q.1 + q.2.length + 1)
        dsimp only [lMax]; omega
      nlinarith⟩
  let withSent : List α → List (Option α) := fun L => L.map some ++ [none]
  have hwith : ComputableInO withSent (encList encA) (encList (encOption encA))
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ dm)
      (fun L => (encList encA L).length +
        (L.length + 1) * (listMax (fun a => (encA a).length) L + 1) ^ dm) :=
    (hm.append (ComputableInO.const [none]) fun L => by rw [encList_append]).weaken
      ⟨2, fun _ => by dsimp only; omega⟩ ⟨2, fun _ => by dsimp only; omega⟩
  have hpair := (computableInO_pair_const_id (encS := encNat) (0 : ℕ)).comp hwith
  have hcomp := (ComputableInDegree.listHeadD encNat 0).inO_one.comp (hsf.comp hpair)
  have heq : ∀ L : List α,
      (countSomeEmitted 0 (withSent L)).headD 0 = L.length := fun L => by
    simp [withSent, countSomeEmitted_map_some_append_none]
  let D := max (max dm df) 1
  refine ⟨D, (hcomp.of_enc_eq fun L => congrArg encNat (heq L).symm).weaken
    ⟨24 * 4 ^ df + 24, fun L => ?_⟩ ⟨24 * 4 ^ df + 24, fun L => ?_⟩⟩ <;>
  · dsimp only [Function.comp_apply, lMax, withSent, D]
    set B := Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L
    have hlog : Nat.log2 (0 + (L.map some ++ [none]).length + 1) ≤ Nat.log2 (L.length + 1) + 1 := by
      have hlen : 0 + (L.map some ++ [none]).length + 1 ≤ 2 * (L.length + 1) := by simp
      exact (log2_mono hlen).trans (by
        rw [Nat.log2_two_mul (Nat.succ_ne_zero _)])
    have hmax : listMax (fun o => (encOption encA o).length) (L.map some ++ [none]) ≤
        listMax (fun a => (encA a).length) L + 1 :=
      listMax_le fun o ho => by
        rw [List.mem_append, List.mem_map, List.mem_singleton] at ho
        rcases ho with ⟨a, ha, rfl⟩ | rfl
        · simpa only [encOption_some, List.length_cons] using
            Nat.succ_le_succ (le_listMax (f := fun a => (encA a).length) ha)
        · simp
    have hlmax : Nat.log2 (0 + (L.map some ++ [none]).length + 1) +
          listMax (fun o => (encOption encA o).length) (L.map some ++ [none]) + 1 + 1 ≤
        B + 4 := by omega
    have hpow_df : (Nat.log2 (0 + (L.map some ++ [none]).length + 1) +
          listMax (fun o => (encOption encA o).length) (L.map some ++ [none]) + 1 + 1) ^ df ≤
        4 ^ df * (B + 1) ^ max (max dm df) 1 :=
      (Nat.pow_le_pow_left hlmax df).trans
        (pow_shift_le (k := 4) (by decide) ((le_max_right dm df).trans (le_max_left _ _)))
    have hpow_dm : (listMax (fun a => (encA a).length) L + 1) ^ dm ≤
        (B + 1) ^ max (max dm df) 1 :=
      (Nat.pow_le_pow_left (by omega) dm).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left dm df).trans (le_max_left _ _)))
    have hpow_1 : B + 1 ≤ (B + 1) ^ max (max dm df) 1 :=
      Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) _
    have hlen_ws : (L.map some ++ [none]).length + 1 ≤ 2 * (L.length + 1) := by simp
    have henc_ws : (encList (encOption encA) (L.map some ++ [none])).length ≤
        (L.length + 1) * (2 * (listMax (fun a => (encA a).length) L + 1) + 1) := by
      have h := length_encList_le (encOption encA) (L.map some ++ [none])
        (b := listMax (fun a => (encA a).length) L + 1) fun o ho =>
          (le_listMax (f := fun o => (encOption encA o).length) ho).trans hmax
      simpa only [List.length_append, List.length_map, List.length_singleton] using h
    have hmul_ws : (encList (encOption encA) (L.map some ++ [none])).length ≤
        3 * ((L.length + 1) * (B + 1) ^ max (max dm df) 1) := by
      calc _ ≤ (L.length + 1) * (3 * (B + 1) ^ max (max dm df) 1) :=
            henc_ws.trans (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    have henc_out : (encList encNat (countSomeEmitted 0 (L.map some ++ [none]))).length ≤
        3 * (B + 1) ^ max (max dm df) 1 := by
      rw [countSomeEmitted_map_some_append_none, Nat.zero_add, encList_cons, encList_nil,
        List.append_nil, length_delimit]
      have hl := length_encNat_le_log2 (by omega : L.length ≤ L.length + 1)
      omega
    have hmul_df : ((L.map some ++ [none]).length + 1) *
          (Nat.log2 (0 + (L.map some ++ [none]).length + 1) +
            listMax (fun o => (encOption encA o).length) (L.map some ++ [none]) + 1 + 1) ^ df ≤
        2 * 4 ^ df * ((L.length + 1) * (B + 1) ^ max (max dm df) 1) := by
      calc _ ≤ (2 * (L.length + 1)) * (4 ^ df * (B + 1) ^ max (max dm df) 1) :=
            Nat.mul_le_mul hlen_ws hpow_df
        _ = _ := by ring
    have hmul_dm := Nat.mul_le_mul_left (L.length + 1) hpow_dm
    have hmul_lin : ((L.map some ++ [none]).length + 1) *
          (Nat.log2 (0 + (L.map some ++ [none]).length + 1) +
            listMax (fun o => (encOption encA o).length) (L.map some ++ [none]) + 1 + 1) ≤
        8 * ((L.length + 1) * (B + 1) ^ max (max dm df) 1) := by
      calc _ ≤ (2 * (L.length + 1)) * (4 * (B + 1) ^ max (max dm df) 1) :=
            Nat.mul_le_mul hlen_ws (by omega)
        _ = _ := by ring
    have h0 : (encNat 0).length = 0 := by decide
    have hpair_len : (encProd encNat (encList (encOption encA))
          (0, L.map some ++ [none])).length =
        (encList (encOption encA) (L.map some ++ [none])).length + 1 := by
      rw [length_encProd]; dsimp only; rw [h0]; omega
    have h1_le : (B + 1) ^ max (max dm df) 1 ≤
        (L.length + 1) * (B + 1) ^ max (max dm df) 1 :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hpow_df_le : (Nat.log2 (0 + (L.map some ++ [none]).length + 1) +
          listMax (fun o => (encOption encA o).length) (L.map some ++ [none]) + 1 + 1) ^ df ≤
        4 ^ df * ((L.length + 1) * (B + 1) ^ max (max dm df) 1) :=
      hpow_df.trans (Nat.mul_le_mul_left _ h1_le)
    set Z := (L.length + 1) * (B + 1) ^ max (max dm df) 1
    have h4df : 1 ≤ 4 ^ df := Nat.one_le_pow _ _ (by decide)
    have h2mul : (2 * 4 ^ df) * Z = 2 * (4 ^ df * Z) := by ring
    have hrhs : (24 * 4 ^ df + 24) * ((encList encA L).length + Z + 1) =
        (24 * 4 ^ df + 24) * (encList encA L).length +
          24 * (4 ^ df * Z) + 24 * Z + (24 * 4 ^ df + 24) := by ring
    try rw [hpair_len]
    rw [hrhs]
    have hle_enc : (encList encA L).length ≤ (24 * 4 ^ df + 24) * (encList encA L).length :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

private def rangeStep (q : ℕ × List ℕ) : ℕ × List ℕ :=
  (2 * q.1, q.2 ++ q.2.map (· + q.1))

private theorem iterate_rangeStep (k : ℕ) :
    rangeStep^[k] (1, [0]) = (2 ^ k, List.range (2 ^ k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rangeStep]
    refine Prod.ext (by dsimp only; ring) ?_
    dsimp only
    rw [pow_succ, Nat.mul_two, List.range_add]
    congr 1
    exact List.map_congr_left fun a _ => Nat.add_comm a (2 ^ k)

private theorem range_filter_lt_eq (n m : ℕ) (h : n ≤ m) :
    (List.range m).filter (fun i => decide (i < n)) = List.range n := by
  conv_lhs => rw [show m = n + (m - n) by omega, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.2 fun i hi => by simp [List.mem_range.1 hi]
  have h2 : ((List.range (m - n)).map (n + ·)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.2 fun i hi => by
      rw [List.mem_map] at hi
      obtain ⟨j, _, rfl⟩ := hi
      simp
  rw [h1, h2, List.append_nil]

/-- Compute `List.range n` in time and space `O((n + 1) * ((encNat n).length + 1) ^ d)`. -/
theorem computableInO_listRange :
    ∃ d, ComputableInO List.range encNat (encList encNat)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d)
      (fun n => (n + 1) * ((encNat n).length + 1) ^ d) := by
  obtain ⟨dsz, hsz⟩ := computableInO_natSize_nat
  obtain ⟨dmap, hmap⟩ := computableInO_streamMapWith (encS := encNat) (encA := encNat)
    (encB := encNat) (fun q : ℕ × ℕ => q.2 + q.1) (binary_add' (snd _ _) (fst _ _))
  obtain ⟨dflt, hflt⟩ := computableInO_streamFilterWith (encS := encNat) (encA := encNat)
    (fun q : ℕ × ℕ => decide (q.2 < q.1)) (by fun_prop)
  have hmul2_poly : ComputableInPolyTime (fun p : ℕ => 2 * p) encNat encNat := by fun_prop
  obtain ⟨dm2, _, hm2deg⟩ := hmul2_poly.exists_degree
  let encSt := encProd encNat (encList encNat)
  have h2fst := hm2deg.inO.comp (ComputableInO.fst encNat (encList encNat))
  have happ := (ComputableInO.snd encNat (encList encNat)).append hmap fun _ => by
    rw [encList_append]
  let d1 := max (max dmap dm2) 2
  have hstep : ComputableInO rangeStep encSt encSt
      (fun q => (encSt q).length +
        (q.2.length + 1) *
          ((encNat q.1).length + listMax (fun a => (encNat a).length) q.2 + 1) ^ d1)
      (fun q => (encSt q).length +
        (q.2.length + 1) *
          ((encNat q.1).length + listMax (fun a => (encNat a).length) q.2 + 1) ^ d1) := by
    refine (h2fst.prod happ).weaken ⟨6, fun q => ?_⟩ ⟨6, fun q => ?_⟩ <;>
    · dsimp only [encSt, d1]
      set W := (encNat q.1).length + listMax (fun a => (encNat a).length) q.2
      have hpdm : (W + 1) ^ dmap ≤ (W + 1) ^ max (max dmap dm2) 2 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left _ _).trans (le_max_left _ _))
      have hpm2 : ((encNat q.1).length + 1) ^ dm2 ≤ (W + 1) ^ max (max dmap dm2) 2 :=
        (Nat.pow_le_pow_left (by omega) dm2).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_right _ _).trans (le_max_left _ _)))
      have hmul_dm := Nat.mul_le_mul_left (q.2.length + 1) hpdm
      have hmul_m2 := hpm2.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1))
      omega
  have hmax_range : ∀ k : ℕ, listMax (fun a => (encNat a).length) (List.range (2 ^ k)) ≤ k + 1 :=
    fun k => listMax_le fun a ha => by
      have hlt : a < 2 ^ k := List.mem_range.1 ha
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr hlt).trans (Nat.le_succ k)
  have henc_pow : ∀ k : ℕ, (encNat (2 ^ k)).length ≤ k + 1 := fun k => by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, pow_succ]
    have := Nat.two_pow_pos k; omega
  have henc_st : ∀ k : ℕ, (encSt (2 ^ k, List.range (2 ^ k))).length ≤
      2 * (k + 1) + 2 ^ k * (2 * (k + 1) + 1) + 1 := fun k => by
    dsimp only [encSt]
    rw [length_encProd]
    dsimp only
    have h1 := henc_pow k
    have h2 := length_encList_le encNat (List.range (2 ^ k)) (b := k + 1) fun a ha =>
      (le_listMax (f := fun a => (encNat a).length) ha).trans (hmax_range k)
    rw [List.length_range] at h2
    omega
  have hstep_bound : ∀ n k, k ≤ Nat.size n →
      (encSt (rangeStep^[k] (1, [0]))).length +
        ((rangeStep^[k] (1, [0])).2.length + 1) *
          ((encNat (rangeStep^[k] (1, [0])).1).length +
            listMax (fun a => (encNat a).length) (rangeStep^[k] (1, [0])).2 + 1) ^ d1 ≤
        (2 * n + 2) * (2 * (encNat n).length + 4) ^ d1 +
          2 * ((encNat n).length + 1) + (2 * n + 1) * (2 * ((encNat n).length + 1) + 1) + 1 :=
    fun n k hk => by
      rw [iterate_rangeStep]
      dsimp only
      have hsz_eq : Nat.size n = (encNat n).length := by rw [encNat_apply, Nat.size_eq_bits_len]
      have h2k : 2 ^ k ≤ 2 * n + 1 :=
        (Nat.pow_le_pow_right (by decide) hk).trans (Nat.two_pow_size_le n)
      have hst := henc_st k
      have hlen_k : (encNat (2 ^ k)).length ≤ (encNat n).length + 1 :=
        (henc_pow k).trans (by omega)
      have hmk : listMax (fun a => (encNat a).length) (List.range (2 ^ k)) ≤
          (encNat n).length + 1 := (hmax_range k).trans (by omega)
      have hpow := Nat.pow_le_pow_left
        (by omega : (encNat (2 ^ k)).length +
          listMax (fun a => (encNat a).length) (List.range (2 ^ k)) + 1 ≤
          2 * (encNat n).length + 4) d1
      have hmul1 := Nat.mul_le_mul (by rw [List.length_range]; omega :
        (List.range (2 ^ k)).length + 1 ≤ 2 * n + 2) hpow
      have hmul2 := Nat.mul_le_mul h2k
        (by omega : 2 * (k + 1) + 1 ≤ 2 * ((encNat n).length + 1) + 1)
      omega
  have hit := ComputableInO.iterate hsz (ComputableInO.const ((1 : ℕ), [(0 : ℕ)])) hstep
    (R := fun n => (2 * n + 2) * (2 * (encNat n).length + 4) ^ d1 +
      2 * ((encNat n).length + 1) + (2 * n + 1) * (2 * ((encNat n).length + 1) + 1) + 1)
    (Q := fun n => (2 * n + 2) * (2 * (encNat n).length + 4) ^ d1 +
      2 * ((encNat n).length + 1) + (2 * n + 1) * (2 * ((encNat n).length + 1) + 1) + 1)
    (B := fun n => 2 * ((encNat n).length + 1) +
      (2 * n + 1) * (2 * ((encNat n).length + 1) + 1) + 1)
    hstep_bound hstep_bound
    (fun n k hk => by
      rw [iterate_rangeStep]
      have hsz_eq : Nat.size n = (encNat n).length := by rw [encNat_apply, Nat.size_eq_bits_len]
      have h2k : 2 ^ k ≤ 2 * n + 1 :=
        (Nat.pow_le_pow_right (by decide) hk).trans (Nat.two_pow_size_le n)
      have hst := henc_st k
      have hmul2 := Nat.mul_le_mul h2k
        (by omega : 2 * (k + 1) + 1 ≤ 2 * ((encNat n).length + 1) + 1)
      omega)
  have hcomp := hflt.comp (ComputableInO.id'.prod (ComputableInO.snd' hit))
  have heq : ∀ n : ℕ,
      ((rangeStep^[Nat.size n] (1, [0])).2).filter (fun i => decide (i < n)) = List.range n :=
    fun n => by
      rw [iterate_rangeStep]
      exact range_filter_lt_eq n (2 ^ Nat.size n) (nat_lt_two_pow_size n).le
  let D := max (max d1 dflt) dsz + 3
  refine ⟨D, (hcomp.of_enc_eq fun n => congrArg (encList encNat) (heq n).symm).weaken
    ⟨32 * 4 ^ d1 + 8 * 4 ^ dflt + 32, fun n => ?_⟩
    ⟨32 * 4 ^ d1 + 8 * 4 ^ dflt + 32, fun n => ?_⟩⟩ <;>
  · dsimp only [Function.comp_apply, D]
    rw [iterate_rangeStep]
    set s := (encNat n).length
    have hsz_eq : Nat.size n = s := by dsimp only [s]; rw [encNat_apply, Nat.size_eq_bits_len]
    have h2n : 2 ^ Nat.size n ≤ 2 * n + 1 := Nat.two_pow_size_le n
    have hmax_s : listMax (fun a => (encNat a).length) (List.range (2 ^ Nat.size n)) ≤ s + 1 := by
      rw [hsz_eq]; exact hmax_range s
    have hpow_d1 : (2 * s + 4) ^ d1 ≤ 4 ^ d1 * (s + 1) ^ (max (max d1 dflt) dsz + 2) := by
      calc (2 * s + 4) ^ d1 ≤ (4 * (s + 1)) ^ d1 := Nat.pow_le_pow_left (by omega) d1
        _ = 4 ^ d1 * (s + 1) ^ d1 := Nat.mul_pow _ _ _
        _ ≤ 4 ^ d1 * (s + 1) ^ (max (max d1 dflt) dsz + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
              (by omega))
    have hpow_flt : (s + listMax (fun a => (encNat a).length) (List.range (2 ^ Nat.size n)) + 1) ^
          dflt ≤ 4 ^ dflt * (s + 1) ^ (max (max d1 dflt) dsz + 3) := by
      calc _ ≤ (4 * (s + 1)) ^ dflt := Nat.pow_le_pow_left (by omega) dflt
        _ = 4 ^ dflt * (s + 1) ^ dflt := Nat.mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    have hpow_sz : (s + 1) ^ dsz ≤ (s + 1) ^ (max (max d1 dflt) dsz + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpow_2 : (s + 1) ^ 2 ≤ (s + 1) ^ (max (max d1 dflt) dsz + 2) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpow_1 : s + 1 ≤ (s + 1) ^ (max (max d1 dflt) dsz + 2) :=
      Nat.le_self_pow (by omega) _
    have hpow_up : (s + 1) ^ (max (max d1 dflt) dsz + 2) ≤
        (s + 1) ^ (max (max d1 dflt) dsz + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hlen_enc : (encList encNat (List.range (2 ^ Nat.size n))).length ≤
        (2 * n + 1) * (2 * (s + 1) + 1) := by
      have h := length_encList_le encNat (List.range (2 ^ Nat.size n)) (b := s + 1) fun a ha =>
        (le_listMax (f := fun a => (encNat a).length) ha).trans hmax_s
      rw [List.length_range] at h
      exact h.trans (Nat.mul_le_mul_right _ h2n)
    have hpair_len : (encProd encNat (encList encNat) (n, List.range (2 ^ Nat.size n))).length =
        2 * s + (encList encNat (List.range (2 ^ Nat.size n))).length + 1 := by
      rw [length_encProd]; dsimp only [s]; omega
    have hsz_len : (encNat (Nat.size n)).length ≤ s := by
      rw [encNat_apply, Nat.size_eq_bits_len, hsz_eq]; exact Nat.size_le_self s
    have hsz_sq : ((encNat (Nat.size n)).length + 1) ^ 2 ≤ (s + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hstep_inner : (2 * n + 2) * (2 * s + 4) ^ d1 +
          2 * (s + 1) + (2 * n + 1) * (2 * (s + 1) + 1) + 1 +
          (2 * (s + 1) + (2 * n + 1) * (2 * (s + 1) + 1) + 1) +
          ((encNat (Nat.size n)).length + 1) ^ 2 ≤
        (2 * 4 ^ d1 + 19) * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 2)) := by
      have hm1 : (2 * n + 2) * (2 * s + 4) ^ d1 ≤
          2 * 4 ^ d1 * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 2)) := by
        calc _ ≤ (2 * (n + 1)) * (4 ^ d1 * (s + 1) ^ (max (max d1 dflt) dsz + 2)) :=
              Nat.mul_le_mul (by omega) hpow_d1
          _ = _ := by ring
      have hm2 : (2 * n + 1) * (2 * (s + 1) + 1) ≤
          6 * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 2)) := by
        calc _ ≤ (2 * (n + 1)) * (3 * (s + 1) ^ (max (max d1 dflt) dsz + 2)) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = _ := by ring
      have hm3 : (s + 1) ^ (max (max d1 dflt) dsz + 2) ≤
          (n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 2) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      nlinarith
    have hit_mul : (Nat.size n + 1) * ((2 * n + 2) * (2 * s + 4) ^ d1 +
          2 * (s + 1) + (2 * n + 1) * (2 * (s + 1) + 1) + 1 +
          (2 * (s + 1) + (2 * n + 1) * (2 * (s + 1) + 1) + 1) +
          ((encNat (Nat.size n)).length + 1) ^ 2) ≤
        (2 * 4 ^ d1 + 19) * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3)) := by
      calc _ = (s + 1) * ((2 * n + 2) * (2 * s + 4) ^ d1 +
              2 * (s + 1) + (2 * n + 1) * (2 * (s + 1) + 1) + 1 +
              (2 * (s + 1) + (2 * n + 1) * (2 * (s + 1) + 1) + 1) +
              ((encNat (Nat.size n)).length + 1) ^ 2) := by
            conv_lhs => arg 1; rw [hsz_eq]
        _ ≤ (s + 1) * ((2 * 4 ^ d1 + 19) * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 2))) :=
            Nat.mul_le_mul_left _ hstep_inner
        _ = (2 * 4 ^ d1 + 19) * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3)) := by ring
    have hflt_mul : ((List.range (2 ^ Nat.size n)).length + 1) *
          (s + listMax (fun a => (encNat a).length) (List.range (2 ^ Nat.size n)) + 1) ^ dflt ≤
        2 * 4 ^ dflt * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3)) := by
      rw [List.length_range]
      calc _ ≤ (2 * (n + 1)) * (4 ^ dflt * (s + 1) ^ (max (max d1 dflt) dsz + 3)) :=
            Nat.mul_le_mul (by omega) hpow_flt
        _ = _ := by ring
    have hm1' : (2 * n + 2) * (2 * s + 4) ^ d1 ≤
        2 * 4 ^ d1 * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3)) := by
      calc _ ≤ (2 * (n + 1)) * (4 ^ d1 * (s + 1) ^ (max (max d1 dflt) dsz + 3)) :=
            Nat.mul_le_mul (by omega) (hpow_d1.trans (Nat.mul_le_mul_left _ hpow_up))
        _ = _ := by ring
    have hm2' : (2 * n + 1) * (2 * (s + 1) + 1) ≤
        6 * ((n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3)) := by
      calc _ ≤ (2 * (n + 1)) * (3 * (s + 1) ^ (max (max d1 dflt) dsz + 3)) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have h1_big : (s + 1) ^ (max (max d1 dflt) dsz + 3) ≤
        (n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < n + 1)
    have hbig_pos : 1 ≤ (n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3) :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    set Z := (n + 1) * (s + 1) ^ (max (max d1 dflt) dsz + 3)
    have hcoef_d1 : 2 * 4 ^ d1 * Z ≤ 32 * 4 ^ d1 * Z :=
      Nat.mul_le_mul_right Z (by omega)
    have hcoef_d1_19 : (2 * 4 ^ d1 + 19) * Z ≤ 32 * 4 ^ d1 * Z + 19 * Z := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right Z (by omega)
    have hcoef_flt : 2 * 4 ^ dflt * Z ≤ 8 * 4 ^ dflt * Z :=
      Nat.mul_le_mul_right Z (by omega)
    have hmul_rhs : (32 * 4 ^ d1 + 8 * 4 ^ dflt + 32) * (Z + 1) =
        32 * 4 ^ d1 * Z + 8 * 4 ^ dflt * Z + 32 * Z + (32 * 4 ^ d1 + 8 * 4 ^ dflt + 32) := by ring
    dsimp only
    rw [hmul_rhs]
    try rw [hpair_len]
    have h1s : s ≤ Z := by omega
    have hsz1 : (s + 1) ^ dsz ≤ Z := hpow_sz.trans h1_big
    have hszl : (encNat (Nat.size n)).length ≤ Z := hsz_len.trans h1s
    have hflt_s : (s + listMax (fun a => (encNat a).length) (List.range (2 ^ Nat.size n)) + 1) ^
          dflt ≤ 4 ^ dflt * Z := hpow_flt.trans (Nat.mul_le_mul_left _ h1_big)
    have hcoef_flt1 : 4 ^ dflt * Z ≤ 8 * 4 ^ dflt * Z := Nat.mul_le_mul_right Z (by omega)
    omega

/-! ### Radix-sort-backed batch indexed lookup (`List.map (table.getD · dflt)`) -/

private theorem range_two_mul {m : ℕ} :
    List.range (2 * m) = (List.range m).flatMap fun t => [2 * t, 2 * t + 1] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rfl

private def gatherScan {β : Type*} : β → List (List Bool × (β ⊕ ℕ)) → List (List Bool × β)
  | _, [] => []
  | _, (_, .inl v) :: rest => gatherScan v rest
  | cur, (_, .inr q) :: rest => (Nat.bits q, cur) :: gatherScan cur rest

private theorem gatherScan_inl_inr_append {β : Type*} (cur v : β) (k : List Bool)
    (qs : List (List Bool × ℕ)) (rest : List (List Bool × (β ⊕ ℕ))) :
    gatherScan cur (((k, Sum.inl v) :: qs.map fun p => (p.1, Sum.inr p.2)) ++ rest) =
      qs.map (fun p => (Nat.bits p.2, v)) ++ gatherScan v rest := by
  rw [List.cons_append, gatherScan]
  induction qs with
  | nil => simp
  | cons _ _ ih => simp [gatherScan, ih]

private theorem gatherScan_streamEmit {β : Type} (encB : β ↪ List Bool)
    (cur : β) (L : List (List Bool × (β ⊕ ℕ))) :
    encList (encProd encBits encB) (gatherScan cur L) =
      streamEmit
        (fun p : β × (List Bool × (β ⊕ ℕ)) => p.2.2.elim id fun _ => p.1)
        (fun p => encList (encProd encBits encB)
          (p.2.2.elim (fun _ => []) fun q => [(Nat.bits q, p.1)]))
        cur L := by
  induction L generalizing cur with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨k, v | q⟩
    · simp [gatherScan, streamEmit, encList_nil, ih]
    · simp [gatherScan, streamEmit, encList_cons, encList_nil, ih]

private theorem gatherScan_bounds {β : Type*} (cur : β) (L : List (List Bool × (β ⊕ ℕ))) :
    (gatherScan cur L).length ≤ L.length ∧
      ∀ r ∈ gatherScan cur L,
        (∃ k q, (k, Sum.inr q) ∈ L ∧ r.1 = Nat.bits q) ∧
        (r.2 = cur ∨ ∃ k, (k, Sum.inl r.2) ∈ L) := by
  induction L generalizing cur with
  | nil => simp [gatherScan]
  | cons a t ih =>
    rcases a with ⟨k, v | q⟩
    · obtain ⟨hl, hm⟩ := ih v
      refine ⟨by simp only [gatherScan, List.length_cons]; omega, ?_⟩
      intro r hr
      obtain ⟨⟨k', q', hmem, hk'⟩, hv⟩ := hm r hr
      refine ⟨⟨k', q', List.mem_cons_of_mem _ hmem, hk'⟩, ?_⟩
      rcases hv with rfl | ⟨k'', hmem''⟩
      · exact Or.inr ⟨k, List.mem_cons_self ..⟩
      · exact Or.inr ⟨k'', List.mem_cons_of_mem _ hmem''⟩
    · obtain ⟨hl, hm⟩ := ih cur
      refine ⟨by simpa only [gatherScan, List.length_cons] using Nat.succ_le_succ hl, ?_⟩
      intro r hr
      simp only [gatherScan, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨⟨k, q, List.mem_cons_self .., rfl⟩, Or.inl rfl⟩
      · obtain ⟨⟨k', q', hmem, hk'⟩, hv⟩ := hm r hr
        exact ⟨⟨k', q', List.mem_cons_of_mem _ hmem, hk'⟩,
          hv.imp id fun ⟨k'', h''⟩ => ⟨k'', List.mem_cons_of_mem _ h''⟩⟩

private theorem getD_min_length {β : Type*} (table : List β) (idx : ℕ) (dflt : β) :
    table.getD (min idx table.length) dflt = table.getD idx dflt := by
  by_cases h : idx < table.length
  · rw [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none le_rfl, List.getElem?_eq_none (by omega)]

private def gatherImpl {β : Type*} (dflt : β) (table : List β) (queries : List ℕ) : List β :=
  let tableItems : List (List Bool × (β ⊕ ℕ)) :=
    (table.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
      [(Nat.bits (2 * table.length), Sum.inl dflt)]
  let queryItems : List (List Bool × (β ⊕ ℕ)) :=
    queries.zipIdx.map fun p => (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)
  let sorted := radixSortLSB (Nat.size (2 * table.length + 1)) (tableItems ++ queryItems)
  let matched := gatherScan dflt sorted
  (radixSortLSB (Nat.size queries.length) matched).map Prod.snd

private theorem gatherImpl_eq {β : Type*} (dflt : β) (table : List β) (queries : List ℕ) :
    gatherImpl dflt table queries = queries.map fun idx => table.getD idx dflt := by
  let bKey := Nat.size (2 * table.length + 1)
  have hb_pos : 0 < bKey := Nat.size_pos.mpr (by omega)
  have h2b : 2 ^ bKey = 2 * 2 ^ (bKey - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb_pos, pow_succ, Nat.mul_comm]
  have hlt_b : 2 * table.length + 1 < 2 ^ bKey := nat_lt_two_pow_size _
  let tableItems : List (List Bool × (β ⊕ ℕ)) :=
    (table.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
      [(Nat.bits (2 * table.length), Sum.inl dflt)]
  let queryItems : List (List Bool × (β ⊕ ℕ)) :=
    queries.zipIdx.map fun p => (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2)
  have htab_eq : tableItems = (List.range (table.length + 1)).map fun t =>
      (Nat.bits (2 * t), Sum.inl (table.getD t dflt)) := by
    refine List.ext_getElem (by simp [tableItems]) fun t ht1 ht2 => ?_
    have ht : t < table.length + 1 := by simpa using ht2
    by_cases hlt : t < table.length
    · have hlen : t < (table.zipIdx.map fun p =>
          (Nat.bits (2 * p.2), (Sum.inl p.1 : β ⊕ ℕ))).length := by simpa
      dsimp only [tableItems]
      rw [List.getElem_append_left hlen]
      simp [List.getElem_zipIdx, hlt]
    · have hteq : t = table.length := by omega
      subst hteq
      have hge : (table.zipIdx.map fun p =>
          (Nat.bits (2 * p.2), (Sum.inl p.1 : β ⊕ ℕ))).length ≤ table.length := by simp
      dsimp only [tableItems]
      rw [List.getElem_append_right hge]
      simp [List.getD_eq_getElem?_getD]
  have hbucket_even (t : ℕ) (ht : t < 2 ^ (bKey - 1)) :
      (tableItems ++ queryItems).filter (fun p => evalBits bKey p.1 == 2 * t) =
        if t ≤ table.length then [(Nat.bits (2 * t), Sum.inl (table.getD t dflt))] else [] := by
    rw [List.filter_append]
    have hq_nil : queryItems.filter (fun p => evalBits bKey p.1 == 2 * t) = [] :=
      List.filter_eq_nil_iff.2 fun p hp => by
        rw [List.mem_map] at hp
        obtain ⟨⟨idx, q⟩, _, rfl⟩ := hp
        have hle : 2 * min idx table.length + 1 < 2 ^ bKey := by
          have := Nat.min_le_right idx table.length; omega
        simp only [evalBits_bits bKey _ hle, beq_iff_eq]; omega
    rw [hq_nil, List.append_nil, htab_eq, List.filter_map]
    split_ifs with hle
    · have hf := list_range_filter_unique (N := table.length + 1) (k := t) (by omega)
        (fun s => evalBits bKey (Nat.bits (2 * s)) == 2 * t)
        (by
          have h2t : 2 * t < 2 ^ bKey := by omega
          simp [evalBits_bits bKey (2 * t) h2t])
        (fun s hs hne => by
          have h2s : 2 * s < 2 ^ bKey := by omega
          simp only [evalBits_bits bKey (2 * s) h2s, beq_eq_false_iff_ne, ne_eq]; omega)
      have hf' : (List.range (table.length + 1)).filter
          ((fun p : List Bool × (β ⊕ ℕ) => evalBits bKey p.1 == 2 * t) ∘
            fun s => (Nat.bits (2 * s), Sum.inl (table.getD s dflt))) = [t] := hf
      rw [hf', List.map_singleton]
    · have hf : (List.range (table.length + 1)).filter
          (fun s => evalBits bKey (Nat.bits (2 * s)) == 2 * t) = [] :=
        List.filter_eq_nil_iff.2 fun s hs => by
          have hs' := List.mem_range.1 hs
          have h2s : 2 * s < 2 ^ bKey := by omega
          simp only [evalBits_bits bKey (2 * s) h2s, beq_iff_eq]; omega
      simp [Function.comp_def, hf]
  have hbucket_odd (t : ℕ) :
      (tableItems ++ queryItems).filter (fun p => evalBits bKey p.1 == 2 * t + 1) =
        (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
          (Nat.bits (2 * min p.1 table.length + 1), Sum.inr p.2) := by
    rw [List.filter_append]
    have ht_nil : tableItems.filter (fun p => evalBits bKey p.1 == 2 * t + 1) = [] := by
      rw [htab_eq]
      exact List.filter_eq_nil_iff.2 fun p hp => by
        rw [List.mem_map] at hp
        obtain ⟨s, hs, rfl⟩ := hp
        have hs' := List.mem_range.1 hs
        have h2s : 2 * s < 2 ^ bKey := by omega
        simp only [evalBits_bits bKey (2 * s) h2s, beq_iff_eq]; omega
    rw [ht_nil, List.nil_append]
    dsimp only [queryItems]
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun ⟨idx, q⟩ _ => ?_
    have hle : 2 * min idx table.length + 1 < 2 ^ bKey := by
      have := Nat.min_le_right idx table.length; omega
    apply Bool.eq_iff_iff.2
    simp only [Function.comp_def, evalBits_bits bKey _ hle, beq_iff_eq]
    exact ⟨fun h => by omega, fun h => by omega⟩
  have hmatched_eq :
      gatherScan dflt (radixSortLSB bKey (tableItems ++ queryItems)) =
        (List.range (table.length + 1)).flatMap fun t =>
          (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
            (Nat.bits p.2, table.getD t dflt) := by
    rw [radixSortLSB_eq, h2b, range_two_mul, List.flatMap_assoc]
    have hsplit : List.range (2 ^ (bKey - 1)) =
        List.range (table.length + 1) ++
          (List.range (2 ^ (bKey - 1) - (table.length + 1))).map (table.length + 1 + ·) := by
      conv_lhs => rw [show 2 ^ (bKey - 1) = (table.length + 1) +
        (2 ^ (bKey - 1) - (table.length + 1)) by omega, List.range_add]
    have hhi_nil : ((List.range (2 ^ (bKey - 1) - (table.length + 1))).map
        (table.length + 1 + ·)).flatMap (fun t =>
          [2 * t, 2 * t + 1].flatMap fun k =>
            (tableItems ++ queryItems).filter fun p => evalBits bKey p.1 == k) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun t ht => ?_
      rw [List.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      have hu' := List.mem_range.1 hu
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hbucket_even _ (by omega), ite_eq_right (by omega), hbucket_odd, List.nil_append]
      have hf : queries.zipIdx.filter (fun p => min p.1 table.length == table.length + 1 + u) =
          [] := List.filter_eq_nil_iff.2 fun ⟨idx, _⟩ _ => by
        have := Nat.min_le_right idx table.length; simp; omega
      simp [hf]
    rw [hsplit, List.flatMap_append, hhi_nil, List.append_nil]
    have hscan : ∀ (cur : β) (ts : List ℕ), (∀ t ∈ ts, t ≤ table.length) →
        gatherScan cur (ts.flatMap fun t =>
          [2 * t, 2 * t + 1].flatMap fun k =>
            (tableItems ++ queryItems).filter fun p => evalBits bKey p.1 == k) =
          ts.flatMap fun t =>
            (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
              (Nat.bits p.2, table.getD t dflt) := by
      intro cur ts hts
      induction ts generalizing cur with
      | nil => simp [gatherScan]
      | cons t rest ih =>
        have ht_le := hts t (List.mem_cons_self ..)
        rw [List.flatMap_cons, List.flatMap_cons]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hbucket_even t (by omega), ite_eq_left ht_le, hbucket_odd, List.singleton_append]
        have hstep := gatherScan_inl_inr_append cur (table.getD t dflt) (Nat.bits (2 * t))
          ((queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
            (Nat.bits (2 * min p.1 table.length + 1), p.2))
          (rest.flatMap fun t =>
            (tableItems ++ queryItems).filter (fun p => evalBits bKey p.1 == 2 * t) ++
              (tableItems ++ queryItems).filter (fun p => evalBits bKey p.1 == 2 * t + 1))
        simp only [List.map_map, Function.comp_def, List.cons_append] at hstep
        have hih := ih (table.getD t dflt) fun u hu => hts u (List.mem_cons_of_mem _ hu)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hih
        exact hstep.trans (congrArg (_ ++ ·) hih)
    exact hscan dflt _ fun t ht => by have := List.mem_range.1 ht; omega
  dsimp only [gatherImpl]
  change ((radixSortLSB (Nat.size queries.length)
      (gatherScan dflt (radixSortLSB bKey (tableItems ++ queryItems)))).map Prod.snd) = _
  rw [hmatched_eq, radixSortLSB_eq]
  have hfilt : ∀ i < 2 ^ Nat.size queries.length,
      ((List.range (table.length + 1)).flatMap fun t =>
        (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
          (Nat.bits p.2, table.getD t dflt)).filter
        (fun r => evalBits (Nat.size queries.length) r.1 == i) =
      if hi : i < queries.length then [(Nat.bits i, table.getD queries[i] dflt)] else [] := by
    intro i _
    rw [List.filter_flatMap]
    split_ifs with hi
    · let t0 := min queries[i] table.length
      have ht0_lt : t0 < table.length + 1 := by
        have := Nat.min_le_right queries[i] table.length; omega
      have hsub : ∀ t < table.length + 1,
          ((queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
            (Nat.bits p.2, table.getD t dflt)).filter
              (fun r => evalBits (Nat.size queries.length) r.1 == i) =
          if t = t0 then [(Nat.bits i, table.getD queries[i] dflt)] else [] := by
        intro t _
        rw [List.filter_map, List.filter_filter]
        split_ifs with hteq
        · subst hteq
          have hz : queries.zipIdx = (List.range queries.length).map fun j =>
              (queries.getD j 0, j) :=
            List.ext_getElem (by simp) fun j hj1 _ => by
              have hj : j < queries.length := by simpa using hj1
              simp [List.getElem_zipIdx, hj]
          rw [hz, List.filter_map, List.map_map]
          have hf := list_range_filter_unique hi
            (fun j => (evalBits (Nat.size queries.length) (Nat.bits j) == i) &&
              (min (queries.getD j 0) table.length == t0))
            (by simp [t0, hi, evalBits_bits (Nat.size queries.length) i
              (hi.trans (nat_lt_two_pow_size _))])
            (fun j hj hne => by
              simp [evalBits_bits (Nat.size queries.length) j
                (hj.trans (nat_lt_two_pow_size _)), hne])
          change ((List.range queries.length).filter
              (fun j => (evalBits (Nat.size queries.length) (Nat.bits j) == i) &&
                (min (queries.getD j 0) table.length == t0))).map
              (fun j => (Nat.bits j, table.getD t0 dflt)) = _
          rw [hf, List.map_singleton]
          have h1 : queries.getD i 0 = queries[i] := by simp [hi]
          dsimp only [t0]
          rw [getD_min_length]
        · have hf : (queries.zipIdx.filter fun p =>
              (evalBits (Nat.size queries.length) (Nat.bits p.2) == i) &&
                (min p.1 table.length == t)) = [] :=
            List.filter_eq_nil_iff.2 fun ⟨idx, j⟩ hp => by
              obtain ⟨hj, _, rfl⟩ := mem_zipIdx_elim hp
              simp only [Nat.sub_zero] at hj ⊢
              have hev := evalBits_bits (Nat.size queries.length) j
                (hj.trans (nat_lt_two_pow_size _))
              by_cases hji : j = i
              · subst hji
                simp only [hev, beq_self_eq_true, Bool.true_and, beq_iff_eq]
                exact Ne.symm hteq
              · simp only [hev, beq_eq_false_iff_ne.2 hji, Bool.false_and, Bool.false_eq_true,
                  not_false_eq_true]
          have hmap_eq : (queries.zipIdx.filter fun p =>
              (evalBits (Nat.size queries.length) (Nat.bits p.2) == i) &&
                (min p.1 table.length == t)).map
              (fun p => (Nat.bits p.2, table.getD t dflt)) = [] := by
            rw [hf]; rfl
          exact hmap_eq
      have hsum : ∀ (l : List ℕ), (∀ t ∈ l, t < table.length + 1) →
          l.flatMap (fun t => ((queries.zipIdx.filter fun p => min p.1 table.length == t).map
            fun p => (Nat.bits p.2, table.getD t dflt)).filter
              (fun r => evalBits (Nat.size queries.length) r.1 == i)) =
          (l.filter (· == t0)).map fun _ => (Nat.bits i, table.getD queries[i] dflt) := by
        intro l hl
        induction l with
        | nil => simp
        | cons t rest ih =>
          rw [List.flatMap_cons, List.filter_cons, hsub t (hl t (List.mem_cons_self ..)),
            ih fun u hu => hl u (List.mem_cons_of_mem _ hu)]
          by_cases hteq : t = t0 <;> simp [hteq]
      rw [hsum _ fun t ht => List.mem_range.1 ht,
        list_range_filter_unique ht0_lt (· == t0) (by simp) (fun _ _ hne => by simp [hne]),
        List.map_singleton]
    · refine List.flatMap_eq_nil_iff.2 fun t _ => ?_
      exact List.filter_eq_nil_iff.2 fun r hr => by
        rw [List.mem_map] at hr
        obtain ⟨⟨idx, j⟩, hp, rfl⟩ := hr
        rw [List.mem_filter] at hp
        obtain ⟨hj, _, _⟩ := mem_zipIdx_elim hp.1
        simp only [Nat.sub_zero] at hj
        have hev := evalBits_bits (Nat.size queries.length) j
          (hj.trans (nat_lt_two_pow_size _))
        simp only [hev, beq_iff_eq]; omega
  have hflat : (List.range (2 ^ Nat.size queries.length)).flatMap (fun i =>
      ((List.range (table.length + 1)).flatMap fun t =>
        (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
          (Nat.bits p.2, table.getD t dflt)).filter
        (fun r => evalBits (Nat.size queries.length) r.1 == i)) =
      (List.range queries.length).map fun i =>
        (Nat.bits i, table.getD (queries.getD i 0) dflt) := by
    have hsplit : List.range (2 ^ Nat.size queries.length) =
        List.range queries.length ++
          (List.range (2 ^ Nat.size queries.length - queries.length)).map
            (queries.length + ·) := by
      conv_lhs => rw [show 2 ^ Nat.size queries.length =
        queries.length + (2 ^ Nat.size queries.length - queries.length) by
          have := nat_lt_two_pow_size queries.length; omega, List.range_add]
    rw [hsplit, List.flatMap_append]
    have h1 : (List.range queries.length).flatMap (fun i =>
        ((List.range (table.length + 1)).flatMap fun t =>
          (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
            (Nat.bits p.2, table.getD t dflt)).filter
          (fun r => evalBits (Nat.size queries.length) r.1 == i)) =
        (List.range queries.length).map fun i =>
          (Nat.bits i, table.getD (queries.getD i 0) dflt) := by
      rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun i hi => ?_
      have hi' := List.mem_range.1 hi
      rw [hfilt i (hi'.trans (nat_lt_two_pow_size _)), dite_eq_left hi']
      simp [hi']
    have h2 : ((List.range (2 ^ Nat.size queries.length - queries.length)).map
        (queries.length + ·)).flatMap (fun i =>
          ((List.range (table.length + 1)).flatMap fun t =>
            (queries.zipIdx.filter fun p => min p.1 table.length == t).map fun p =>
              (Nat.bits p.2, table.getD t dflt)).filter
            (fun r => evalBits (Nat.size queries.length) r.1 == i)) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun i hi => ?_
      rw [List.mem_map] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      have hu' := List.mem_range.1 hu
      rw [hfilt _ (by omega), dite_eq_right (by omega)]
    rw [h1, h2, List.append_nil]
  rw [hflat, List.map_map]
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi : i < queries.length := by simpa using hi2
  simp [hi]

private theorem computableInO_gatherScan {β : Type} (encB : β ↪ List Bool) :
    ∃ dg, ComputableInO (fun p : β × List (List Bool × (β ⊕ ℕ)) => gatherScan p.1 p.2)
      (encProd encB (encList (encProd encBits (encSum encB encNat))))
      (encList (encProd encBits encB))
      (fun p => (encProd encB (encList (encProd encBits (encSum encB encNat))) p).length +
        (p.2.length + 1) *
          ((encB p.1).length +
            listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1) ^ dg)
      (fun p => ((encB p.1).length +
          listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1) ^ dg +
        (p.2.length + 1) *
          ((encB p.1).length +
            listMax (fun r => (encProd encBits (encSum encB encNat) r).length) p.2 + 1)) := by
  let encVal := encSum encB encNat
  let encItem := encProd encBits encVal
  let encPairOut := encProd encBits encB
  let gNext : β × (List Bool × (β ⊕ ℕ)) → β := fun p => p.2.2.elim id fun _ => p.1
  let gEmit : β × (List Bool × (β ⊕ ℕ)) → List (List Bool × β) :=
    fun p => p.2.2.elim (fun _ => []) fun q => [(Nat.bits q, p.1)]
  have hgNext : ComputableInPolyTime gNext (encProd encB encItem) encB :=
    sumElimWithInput ((snd _ _).comp (snd _ _)) (snd _ _) ((fst _ _).comp (fst _ _))
  have hgEmit : ComputableInPolyTime gEmit (encProd encB encItem) (encList encPairOut) :=
    sumElimWithInput ((snd _ _).comp (snd _ _)) (const [])
      (((natBits.comp (snd _ _)).prod ((fst _ _).comp (fst _ _))).cons' (const []))
  have hgState_le : ∀ (cur : β) (L : List (List Bool × (β ⊕ ℕ))) (j : ℕ),
      (encB (streamState cur gNext L j)).length ≤
        (encB cur).length + listMax (fun p => (encItem p).length) L := by
    intro cur L j
    have hrec : ∀ (l : List (List Bool × (β ⊕ ℕ))) (st : β),
        (encB (l.foldl (fun a b => gNext (a, b)) st)).length ≤
          max (encB st).length (listMax (fun p => (encItem p).length) l) := by
      intro l st
      induction l generalizing st with
      | nil => simp
      | cons a t ih =>
        rw [List.foldl_cons]
        have h1 := ih (gNext (st, a))
        have hmax_a : (encItem a).length ≤ listMax (fun p => (encItem p).length) (a :: t) :=
          le_listMax (f := fun p => (encItem p).length) (List.mem_cons_self ..)
        have hmax_t : listMax (fun p => (encItem p).length) t ≤
            listMax (fun p => (encItem p).length) (a :: t) :=
          listMax_le fun p hp => le_listMax (f := fun p => (encItem p).length)
            (List.mem_cons_of_mem _ hp)
        rcases a with ⟨k, v | q⟩
        · have hv : (encB v).length ≤ (encItem (k, Sum.inl v)).length := by
            dsimp only [encItem, encVal]
            rw [length_encProd, length_encSum]; dsimp only [Sum.elim]; omega
          simp only [gNext, Sum.elim_inl, id_eq] at h1 ⊢
          omega
        · simp only [gNext, Sum.elim_inr] at h1 ⊢
          omega
    have hmt : listMax (fun p => (encItem p).length) (L.take j) ≤
        listMax (fun p => (encItem p).length) L :=
      listMax_le fun p hp => le_listMax (f := fun p => (encItem p).length) (List.mem_of_mem_take hp)
    exact (hrec (L.take j) cur).trans (by omega)
  let lMaxG : β × List (List Bool × (β ⊕ ℕ)) → ℕ :=
    fun p => (encB p.1).length + listMax (fun r => (encItem r).length) p.2
  exact computableInO_streamFold (encA := encItem) (encS := encB)
    (encB := encPairOut) Prod.fst Prod.snd (fun _ => rfl) hgNext hgEmit
    (g := fun p : β × List (List Bool × (β ⊕ ℕ)) => gatherScan p.1 p.2)
    (fun p => gatherScan_streamEmit encB p.1 p.2)
    (lMax := lMaxG)
    (B := fun p => (p.2.length + 1) * (lMaxG p + 1))
    (fun p j _ => hgState_le p.1 p.2 j)
    (fun p j hj => (le_listMax (f := fun r => (encItem r).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
    ⟨7, fun p => by
      obtain ⟨hl, hm⟩ := gatherScan_bounds p.1 p.2
      have hmem : ∀ r ∈ gatherScan p.1 p.2, (encPairOut r).length ≤ 3 * lMaxG p + 1 :=
        fun r hr => by
        obtain ⟨⟨k, q, hq_mem, hk⟩, hv⟩ := hm r hr
        have hq_le : (Nat.bits q).length ≤ listMax (fun r => (encItem r).length) p.2 := by
          have h1 := le_listMax (f := fun r => (encItem r).length) hq_mem
          have hpair : (encItem (k, Sum.inr q)).length =
              2 * (encBits k).length + 1 + ((encNat q).length + 1) := by
            dsimp only [encItem, encVal]; rw [length_encProd, length_encSum]; rfl
          have h2 : (encNat q).length ≤ listMax (fun r => (encItem r).length) p.2 := by omega
          simpa only [encNat_apply] using h2
        have hv_le : (encB r.2).length ≤ lMaxG p := by
          rcases hv with heq | ⟨k', hmem'⟩
          · rw [heq]; exact Nat.le_add_right _ _
          · have h1 := le_listMax (f := fun r => (encItem r).length) hmem'
            have hpair : (encItem (k', Sum.inl r.2)).length =
                2 * (encBits k').length + 1 + ((encB r.2).length + 1) := by
              dsimp only [encItem, encVal]; rw [length_encProd, length_encSum]; rfl
            dsimp only [lMaxG]; omega
        dsimp only [encPairOut]
        rw [length_encProd, hk]
        dsimp only [lMaxG, encBits_apply] at hv_le ⊢; omega
      have hlen := length_encList_le encPairOut (gatherScan p.1 p.2) hmem
      nlinarith⟩

private def linearPolyBox (encLen len width d : ℕ) : ℕ :=
  encLen + (len + 1) * (width + 1) ^ d

private theorem linearPolyBox_mono {e n w d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    linearPolyBox e n w d₁ ≤ linearPolyBox e n w d₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)) _

private theorem le_linearPolyBox_enc (e n w d : ℕ) : e ≤ linearPolyBox e n w d :=
  Nat.le_add_right _ _

private theorem mul_pow_le_linearPolyBox {e n w m u c₁ c₂ d₁ d₂ : ℕ}
    (hm : m ≤ c₁ * (n + 1)) (hu : u ≤ c₂ * (w + 1)) (hd : d₁ ≤ d₂) :
    m * u ^ d₁ ≤ (c₁ * c₂ ^ d₁) * linearPolyBox e n w d₂ := by
  have hp : u ^ d₁ ≤ c₂ ^ d₁ * (w + 1) ^ d₂ :=
    (Nat.pow_le_pow_left hu d₁).trans
      ((Nat.mul_pow c₂ (w + 1) d₁).le.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))
  calc m * u ^ d₁ ≤ (c₁ * (n + 1)) * (c₂ ^ d₁ * (w + 1) ^ d₂) := Nat.mul_le_mul hm hp
    _ = (c₁ * c₂ ^ d₁) * ((n + 1) * (w + 1) ^ d₂) := by ring
    _ ≤ (c₁ * c₂ ^ d₁) * linearPolyBox e n w d₂ :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private theorem pow_le_linearPolyBox {e n w u c d₁ d₂ : ℕ}
    (hu : u ≤ c * (w + 1)) (hd : d₁ ≤ d₂) :
    u ^ d₁ ≤ c ^ d₁ * linearPolyBox e n w d₂ := by
  simpa only [Nat.one_mul] using
    mul_pow_le_linearPolyBox (e := e) (n := n) (m := 1) (c₁ := 1)
      (by omega) hu hd

private theorem mul_le_linearPolyBox {e n w m u c₁ c₂ d : ℕ}
    (hm : m ≤ c₁ * (n + 1)) (hu : u ≤ c₂ * (w + 1)) (hd : 1 ≤ d) :
    m * u ≤ (c₁ * c₂) * linearPolyBox e n w d := by
  simpa only [pow_one] using mul_pow_le_linearPolyBox (e := e) hm hu hd

private theorem le_linearPolyBox_of_width {e n w u c d : ℕ}
    (hu : u ≤ c * (w + 1)) (hd : 1 ≤ d) : u ≤ c * linearPolyBox e n w d := by
  simpa only [pow_one] using pow_le_linearPolyBox (e := e) (n := n) hu hd

private theorem encList_le_linearPolyBox {α : Type} (enc : α ↪ List Bool) {e n w b c₁ c₂ d : ℕ}
    (l : List α) (hl : l.length ≤ c₁ * (n + 1)) (hm : ∀ a ∈ l, (enc a).length ≤ b)
    (hb : 2 * b + 1 ≤ c₂ * (w + 1)) (hd : 1 ≤ d) :
    (encList enc l).length ≤ (c₁ * c₂) * linearPolyBox e n w d :=
  (length_encList_le enc l hm).trans (mul_le_linearPolyBox hl hb hd)

private theorem log2_two_mul_add_one_le {k n : ℕ} (h : k ≤ 2 * (n + 1)) :
    (encNat k).length ≤ Nat.log2 (n + 1) + 2 := by
  have h1 := length_encNat_le_log2 h
  rw [Nat.log2_two_mul (Nat.succ_ne_zero n)] at h1
  exact h1

private theorem nat_size_two_mul_add_one_le {k n : ℕ} (h : k ≤ 2 * (n + 1)) :
    Nat.size k ≤ Nat.log2 (n + 1) + 2 := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using log2_two_mul_add_one_le h

private theorem mem_zipIdx_encPair_length_le {α : Type} (encA : α ↪ List Bool)
    {L : List α} {p : α × ℕ} (hp : p ∈ L.zipIdx) {n w : ℕ}
    (hn : L.length ≤ n)
    (hW : Nat.log2 (n + 1) + listMax (fun a => (encA a).length) L ≤ w) :
    (encProd encA encNat p).length ≤ 2 * w + 2 := by
  rcases p with ⟨a, i⟩
  obtain ⟨hi, _, rfl⟩ := mem_zipIdx_elim hp
  have ha := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hi)
  have hi' := length_encNat_le_log2 (by omega : i ≤ n + 1)
  rw [length_encProd]; dsimp only; omega

private theorem computableInO_prod_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {N W : ι → ℕ} {d₁ d₂ : ℕ} {f : ι → α} {g : ι → β}
    (hf : ComputableInO f encIn encA
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₁)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₁))
    (hg : ComputableInO g encIn encB
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₂)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₂)) :
    ComputableInO (fun q => (f q, g q)) encIn (encProd encA encB)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d₁ d₂))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d₁ d₂)) := by
  refine (hf.prod hg).weaken ⟨3, fun q => ?_⟩ ⟨3, fun q => ?_⟩ <;>
  · dsimp only
    have h1 := linearPolyBox_mono (e := (encIn q).length) (n := N q) (w := W q) (le_max_left d₁ d₂)
    have h2 := linearPolyBox_mono (e := (encIn q).length) (n := N q) (w := W q) (le_max_right d₁ d₂)
    have h3 := le_linearPolyBox_enc (encIn q).length (N q) (W q) (max d₁ d₂)
    omega

private theorem computableInO_append_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool}
    {N W : ι → ℕ} {d₁ d₂ : ℕ} {f g : ι → List α}
    (hf : ComputableInO f encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₁)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₁))
    (hg : ComputableInO g encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₂)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₂)) :
    ComputableInO (fun q => f q ++ g q) encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d₁ d₂))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d₁ d₂)) := by
  refine (hf.append hg fun q => by rw [encList_append]).weaken ⟨3, fun q => ?_⟩ ⟨3, fun q => ?_⟩ <;>
  · dsimp only
    have h1 := linearPolyBox_mono (e := (encIn q).length) (n := N q) (w := W q) (le_max_left d₁ d₂)
    have h2 := linearPolyBox_mono (e := (encIn q).length) (n := N q) (w := W q) (le_max_right d₁ d₂)
    have h3 := le_linearPolyBox_enc (encIn q).length (N q) (W q) (max d₁ d₂)
    omega

private theorem computableInO_comp_listBox {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {N W : ι → ℕ} {d : ℕ} {proj : ι → List α} {f : List α → γ}
    (hproj : ComputableInO proj encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) 1))
    (hf : ComputableInO f (encList encA) encOut
      (fun L => (encList encA L).length +
        (L.length + 1) * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d)
      (fun L => (encList encA L).length +
        (L.length + 1) * (Nat.log2 (L.length + 1) + listMax (fun a => (encA a).length) L + 1) ^ d))
    (henc : ∀ q, (encList encA (proj q)).length ≤ (encIn q).length)
    (hlen : ∀ q, (proj q).length ≤ N q)
    (hW : ∀ q, Nat.log2 (N q + 1) + listMax (fun a => (encA a).length) (proj q) ≤ W q) :
    ComputableInO (fun q => f (proj q)) encIn encOut
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d 1))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max d 1)) := by
  refine (hf.comp hproj).weaken ⟨3, fun q => ?_⟩ ⟨3, fun q => ?_⟩ <;>
  · set B := linearPolyBox (encIn q).length (N q) (W q) (max d 1)
    have h1 : (encList encA (proj q)).length ≤ B :=
      (henc q).trans (le_linearPolyBox_enc _ _ _ _)
    have h2 : ((proj q).length + 1) *
          (Nat.log2 ((proj q).length + 1) +
            listMax (fun a => (encA a).length) (proj q) + 1) ^ d ≤ B := by
      simpa only [Nat.one_mul, one_pow] using mul_pow_le_linearPolyBox (c₁ := 1) (c₂ := 1)
        (by have := hlen q; omega)
        (by have := log2_mono (by have := hlen q; omega : (proj q).length + 1 ≤ N q + 1)
            have := hW q; omega)
        (le_max_left d 1)
    have h3 : linearPolyBox (encIn q).length (N q) (W q) 1 ≤ B :=
      linearPolyBox_mono (le_max_right d 1)
    dsimp only [Function.comp_apply]
    omega

private theorem computableInO_comp_polyBox {ι α γ : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {N W : ι → ℕ} {d₁ d₂ c : ℕ} {g : ι → α} {h : α → γ}
    (hg : ComputableInO g encIn encA
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₁)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d₁))
    (hh : ComputableInO h encA encOut
      (fun a => ((encA a).length + 1) ^ d₂)
      (fun a => ((encA a).length + 1) ^ d₂))
    (hbound : ∀ q, (encA (g q)).length + 1 ≤ c * (W q + 1)) :
    ComputableInO (fun q => h (g q)) encIn encOut
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max (max d₁ d₂) 1))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) (max (max d₁ d₂) 1)) := by
  let D := max (max d₁ d₂) 1
  refine (hh.comp hg).weaken ⟨c ^ d₂ + c + 2, fun q => ?_⟩ ⟨c ^ d₂ + c + 2, fun q => ?_⟩ <;>
  · set B := linearPolyBox (encIn q).length (N q) (W q) D
    have h1 : linearPolyBox (encIn q).length (N q) (W q) d₁ ≤ B :=
      linearPolyBox_mono (by dsimp only [D]; omega)
    have h2 : ((encA (g q)).length + 1) ^ d₂ ≤ c ^ d₂ * B :=
      pow_le_linearPolyBox (hbound q) (by dsimp only [D]; omega)
    have h3 : (encA (g q)).length ≤ c * B :=
      le_linearPolyBox_of_width (by have := hbound q; omega) (by dsimp only [D]; omega)
    have hrhs : (c ^ d₂ + c + 2) * (B + 1) = c ^ d₂ * B + c * B + 2 * B + (c ^ d₂ + c + 2) := by
      ring
    dsimp only [Function.comp_apply]
    change _ ≤ (c ^ d₂ + c + 2) * (B + 1)
    rw [hrhs]
    exact (by omega : _ ≤ c ^ d₂ * B + c * B + 2 * B).trans (Nat.le_add_right _ _)

private theorem computableInO_streamMap_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {N W : ι → ℕ} {dL c₁ c₂ : ℕ} {LFn : ι → List α} {f : α → β}
    (hL : ComputableInO LFn encIn (encList encA)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) dL)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) dL))
    (hf : ComputableInPolyTime f encA encB)
    (hL_len : ∀ q, (LFn q).length + 1 ≤ c₁ * (N q + 1))
    (hL_mem : ∀ q, ∀ a ∈ LFn q, (encA a).length ≤ c₂ * (W q + 1)) :
    ∃ d, ComputableInO (fun q => (LFn q).map f) encIn (encList encB)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d) := by
  obtain ⟨dm, hm_raw⟩ := computableInO_streamMap f hf
  let D := max (max dL dm) 1
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  refine ⟨D, (hm_raw.comp hL).weaken
    ⟨c₁ * (c₂ + 1) ^ dm + 2 * (c₁ * (2 * c₂ + 1)) + 2, fun q => ?_⟩
    ⟨c₁ * (c₂ + 1) ^ dm + 2 * (c₁ * (2 * c₂ + 1)) + 2, fun q => ?_⟩⟩ <;>
  · set B := linearPolyBox (encIn q).length (N q) (W q) D
    have hbL : linearPolyBox (encIn q).length (N q) (W q) dL ≤ B :=
      linearPolyBox_mono (by dsimp only [D]; omega)
    have henc : (encList encA (LFn q)).length ≤ (c₁ * (2 * c₂ + 1)) * B :=
      encList_le_linearPolyBox encA (LFn q) (c₁ := c₁) (c₂ := 2 * c₂ + 1)
        (by have := hL_len q; omega) (hL_mem q)
        (by calc 2 * (c₂ * (W q + 1)) + 1 ≤ 2 * (c₂ * (W q + 1)) + 1 * (W q + 1) := by omega
              _ = (2 * c₂ + 1) * (W q + 1) := by ring)
        hD1
    have hpm : ((LFn q).length + 1) * (listMax (fun a => (encA a).length) (LFn q) + 1) ^ dm ≤
        (c₁ * (c₂ + 1) ^ dm) * B :=
      mul_pow_le_linearPolyBox (c₁ := c₁) (c₂ := c₂ + 1) (hL_len q)
        (by have hm := listMax_le (hL_mem q)
            calc listMax (fun a => (encA a).length) (LFn q) + 1
                ≤ c₂ * (W q + 1) + 1 * (W q + 1) := by omega
              _ = (c₂ + 1) * (W q + 1) := by ring)
        (by dsimp only [D]; omega)
    have hrhs : (c₁ * (c₂ + 1) ^ dm + 2 * (c₁ * (2 * c₂ + 1)) + 2) * (B + 1) =
        (c₁ * (c₂ + 1) ^ dm) * B + 2 * ((c₁ * (2 * c₂ + 1)) * B) + 2 * B +
          (c₁ * (c₂ + 1) ^ dm + 2 * (c₁ * (2 * c₂ + 1)) + 2) := by ring
    dsimp only [Function.comp_apply]
    change _ ≤ (c₁ * (c₂ + 1) ^ dm + 2 * (c₁ * (2 * c₂ + 1)) + 2) * (B + 1)
    rw [hrhs]
    exact (by omega : _ ≤ (c₁ * (c₂ + 1) ^ dm) * B + 2 * ((c₁ * (2 * c₂ + 1)) * B) + 2 * B).trans
      (Nat.le_add_right _ _)

private theorem computableInO_radixSortLSB_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encItem : α ↪ List Bool}
    {N W : ι → ℕ} {db dL cB cL cM : ℕ}
    {bFn : ι → ℕ} {LFn : ι → List (List Bool × α)}
    (hb : ComputableInO bFn encIn encNat
      (fun q => linearPolyBox (encIn q).length (N q) (W q) db)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) db))
    (hL : ComputableInO LFn encIn (encList (encProd encBits encItem))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) dL)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) dL))
    (hb_le : ∀ q, bFn q + 1 ≤ cB * (W q + 1))
    (hL_len : ∀ q, (LFn q).length + 1 ≤ cL * (N q + 1))
    (hL_mem : ∀ q, ∀ r ∈ LFn q, (encProd encBits encItem r).length ≤ cM * (W q + 1)) :
    ∃ d, 1 ≤ d ∧ ComputableInO (fun q => radixSortLSB (bFn q) (LFn q))
      encIn (encList (encProd encBits encItem))
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d)
      (fun q => linearPolyBox (encIn q).length (N q) (W q) d) := by
  obtain ⟨ds, hsort_raw⟩ := computableInO_radixSortLSB hb hL hL_mem
  let D := max (max db dL) (ds + 1)
  let C := cB + cM + 1
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  refine ⟨D, hD1, hsort_raw.weaken
    ⟨cB * cL * C ^ ds + C ^ ds + cB + cL * (cM + 1) + 4, fun q => ?_⟩
    ⟨cB * cL * C ^ ds + C ^ ds + cB + cL * (cM + 1) + 4, fun q => ?_⟩⟩ <;>
  · set B := linearPolyBox (encIn q).length (N q) (W q) D
    have hszl : (encNat (bFn q)).length ≤ bFn q := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self _
    have hu : (encNat (bFn q)).length + cM * (W q + 1) + 1 ≤ C * (W q + 1) := by
      have hbq := hb_le q
      calc (encNat (bFn q)).length + cM * (W q + 1) + 1
          ≤ cB * (W q + 1) + cM * (W q + 1) + 1 * (W q + 1) := by omega
        _ = C * (W q + 1) := by dsimp only [C]; ring
    have h1 : (encIn q).length ≤ B := le_linearPolyBox_enc _ _ _ _
    have hb1 : linearPolyBox (encIn q).length (N q) (W q) db ≤ B :=
      linearPolyBox_mono (by dsimp only [D]; omega)
    have hb2 : linearPolyBox (encIn q).length (N q) (W q) dL ≤ B :=
      linearPolyBox_mono (by dsimp only [D]; omega)
    have hpow : ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds ≤ C ^ ds * B :=
      pow_le_linearPolyBox hu (by dsimp only [D]; omega)
    have hmul : (bFn q + 1) *
          (((LFn q).length + 1) * ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds + 1) ≤
        (cB * cL * C ^ ds) * B + cB * B := by
      have hp1 : ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds ≤ C ^ ds * (W q + 1) ^ ds :=
        (Nat.pow_le_pow_left hu ds).trans_eq (Nat.mul_pow _ _ _)
      have ht1 : (bFn q + 1) *
            (((LFn q).length + 1) * ((encNat (bFn q)).length + cM * (W q + 1) + 1) ^ ds) ≤
          (cB * cL * C ^ ds) * B := by
        calc _ ≤ (cB * (W q + 1)) * ((cL * (N q + 1)) * (C ^ ds * (W q + 1) ^ ds)) :=
              Nat.mul_le_mul (hb_le q) (Nat.mul_le_mul (hL_len q) hp1)
          _ = (cB * cL * C ^ ds) * ((N q + 1) * (W q + 1) ^ (ds + 1)) := by ring
          _ ≤ (cB * cL * C ^ ds) * B := Nat.mul_le_mul_left _
              ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
                (by dsimp only [D]; omega))).trans (Nat.le_add_left _ _))
      have ht2 : bFn q + 1 ≤ cB * B := le_linearPolyBox_of_width (hb_le q) hD1
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add ht1 ht2
    have hsp : ((LFn q).length + 1) * (cM * (W q + 1) + 1) ≤ (cL * (cM + 1)) * B :=
      mul_le_linearPolyBox (hL_len q)
        (by calc cM * (W q + 1) + 1 ≤ cM * (W q + 1) + 1 * (W q + 1) := by omega
              _ = (cM + 1) * (W q + 1) := by ring)
        hD1
    have hrhs : (cB * cL * C ^ ds + C ^ ds + cB + cL * (cM + 1) + 4) * (B + 1) =
        (cB * cL * C ^ ds) * B + C ^ ds * B + cB * B + (cL * (cM + 1)) * B + 4 * B +
          (cB * cL * C ^ ds + C ^ ds + cB + cL * (cM + 1) + 4) := by ring
    dsimp only [Function.comp_apply]
    change _ ≤ (cB * cL * C ^ ds + C ^ ds + cB + cL * (cM + 1) + 4) * (B + 1)
    rw [hrhs]
    exact (by omega : _ ≤ (cB * cL * C ^ ds) * B + C ^ ds * B + cB * B +
      (cL * (cM + 1)) * B + 4 * B).trans (Nat.le_add_right _ _)

private abbrev gatherBox {β : Type} (encB : β ↪ List Bool) (d : ℕ)
    (q : (β × List β) × List ℕ) : ℕ :=
  linearPolyBox
    (encProd (encProd encB (encList encB)) (encList encNat) q).length
    (q.1.2.length + q.2.length)
    (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
      listMax (fun b => (encB b).length) q.1.2 + listMax (fun i => (encNat i).length) q.2)
    d

private def gatherTagged {β : Type*} (q : (β × List β) × List ℕ) :
    List (List Bool × (β ⊕ ℕ)) :=
  ((q.1.2.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
    [(Nat.bits (2 * q.1.2.length), Sum.inl q.1.1)]) ++
    (q.2.zipIdx.map fun p => (Nat.bits (2 * min p.1 q.1.2.length + 1), Sum.inr p.2))

private theorem gatherTagged_len {β : Type*} (q : (β × List β) × List ℕ) :
    (gatherTagged q).length = q.1.2.length + q.2.length + 1 := by
  simp [gatherTagged]; omega

private theorem gatherTagged_mem_len {β : Type} (encB : β ↪ List Bool)
    (q : (β × List β) × List ℕ) {p : List Bool × (β ⊕ ℕ)} (hp : p ∈ gatherTagged q) :
    (encProd encBits (encSum encB encNat) p).length ≤
      3 * (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
        listMax (fun b => (encB b).length) q.1.2 +
        listMax (fun i => (encNat i).length) q.2) + 8 := by
  set n := q.1.2.length + q.2.length
  set w := Nat.log2 (n + 1) + (encB q.1.1).length +
    listMax (fun b => (encB b).length) q.1.2 + listMax (fun i => (encNat i).length) q.2
  have hbits : ∀ k ≤ 2 * (n + 1), (Nat.bits k).length ≤ w + 2 := fun k hk => by
    simpa only [encNat_apply] using (log2_two_mul_add_one_le hk).trans (by omega)
  dsimp only [gatherTagged] at hp
  rw [List.mem_append] at hp
  rcases hp with ht | hq
  · rw [List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨⟨b, t⟩, ht', rfl⟩ | rfl
    · obtain ⟨ht_lt, _, rfl⟩ := mem_zipIdx_elim ht'
      have hk := hbits (2 * t) (by omega)
      have hb := le_listMax (f := fun b => (encB b).length) (List.getElem_mem ht_lt)
      rw [length_encProd, length_encSum]; dsimp only [encBits_apply, Sum.elim]; omega
    · have hk := hbits (2 * q.1.2.length) (by omega)
      rw [length_encProd, length_encSum]; dsimp only [encBits_apply, Sum.elim]; omega
  · rw [List.mem_map] at hq
    obtain ⟨⟨idx, i⟩, hi, rfl⟩ := hq
    obtain ⟨hi_lt, _, _⟩ := mem_zipIdx_elim hi
    have hm := Nat.min_le_right idx q.1.2.length
    have hk := hbits (2 * min idx q.1.2.length + 1) (by omega)
    have hi' := length_encNat_le_log2 (by omega : i ≤ n + 1)
    rw [length_encProd, length_encSum]; dsimp only [encBits_apply, Sum.elim]; omega

private theorem gatherBox_dflt {β : Type} (encB : β ↪ List Bool) :
    ComputableInO (fun q : (β × List β) × List ℕ => q.1.1)
      (encProd (encProd encB (encList encB)) (encList encNat)) encB
      (gatherBox encB 1) (gatherBox encB 1) :=
  ((ComputableInO.fst _ _).comp (ComputableInO.fst _ _)).weaken
    ⟨2, fun q => by
      dsimp only [gatherBox, linearPolyBox]; rw [length_encProd, length_encProd]; omega⟩
    ⟨2, fun q => by
      dsimp only [gatherBox, linearPolyBox]; rw [length_encProd, length_encProd]; omega⟩

private theorem gatherBox_table {β : Type} (encB : β ↪ List Bool) :
    ComputableInO (fun q : (β × List β) × List ℕ => q.1.2)
      (encProd (encProd encB (encList encB)) (encList encNat)) (encList encB)
      (gatherBox encB 1) (gatherBox encB 1) :=
  ((ComputableInO.snd _ _).comp (ComputableInO.fst _ _)).weaken
    ⟨2, fun q => by
      dsimp only [gatherBox, linearPolyBox]; rw [length_encProd, length_encProd]; omega⟩
    ⟨2, fun q => by
      dsimp only [gatherBox, linearPolyBox]; rw [length_encProd, length_encProd]; omega⟩

private theorem gatherBox_queries {β : Type} (encB : β ↪ List Bool) :
    ComputableInO (fun q : (β × List β) × List ℕ => q.2)
      (encProd (encProd encB (encList encB)) (encList encNat)) (encList encNat)
      (gatherBox encB 1) (gatherBox encB 1) :=
  (ComputableInO.snd _ _).weaken
    ⟨2, fun q => by dsimp only [gatherBox, linearPolyBox]; omega⟩
    ⟨2, fun q => by dsimp only [gatherBox, linearPolyBox]; omega⟩

private theorem computableInO_gatherTagged {β : Type} (encB : β ↪ List Bool) :
    ∃ d, ComputableInO (gatherTagged (β := β))
      (encProd (encProd encB (encList encB)) (encList encNat))
      (encList (encProd encBits (encSum encB encNat)))
      (gatherBox encB d) (gatherBox encB d) := by
  let encIn := encProd (encProd encB (encList encB)) (encList encNat)
  let encItem := encProd encBits (encSum encB encNat)
  have hlt_enc : ∀ q : (β × List β) × List ℕ, (encList encB q.1.2).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd, length_encProd]; omega
  have hlq_enc : ∀ q : (β × List β) × List ℕ, (encList encNat q.2).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd]; omega
  obtain ⟨dtl, htl_raw⟩ := computableInO_listLength_nat encB
  obtain ⟨dzt, hzt_raw⟩ := computableInO_listZipIdx encB
  obtain ⟨dzq, hzq_raw⟩ := computableInO_listZipIdx encNat
  have htlen := computableInO_comp_listBox (gatherBox_table encB) htl_raw hlt_enc
    (fun _ => by omega) (fun _ => by omega)
  have hzt := computableInO_comp_listBox (gatherBox_table encB) hzt_raw hlt_enc
    (fun _ => by omega) (fun _ => by omega)
  have hzq := computableInO_comp_listBox (gatherBox_queries encB) hzq_raw hlq_enc
    (fun _ => by omega) (fun _ => by omega)
  have htagT_poly : ComputableInPolyTime
      (fun p : β × ℕ => (Nat.bits (2 * p.2), (Sum.inl p.1 : β ⊕ ℕ)))
      (encProd encB encNat) encItem :=
    (natBits.comp (by fun_prop)).prod ((sumInl encB encNat).comp (fst encB encNat))
  obtain ⟨dmt, hmt⟩ := computableInO_streamMap_box hzt htagT_poly (c₁ := 1) (c₂ := 2)
    (fun q => by rw [List.length_zipIdx]; omega)
    (fun q p hp => by
      have h := mem_zipIdx_encPair_length_le encB hp (n := q.1.2.length + q.2.length)
        (w := Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
          listMax (fun b => (encB b).length) q.1.2 + listMax (fun i => (encNat i).length) q.2)
        (by omega) (by omega)
      omega)
  have hsent_poly : ComputableInPolyTime
      (fun p : ℕ × β => [(Nat.bits (2 * p.1), (Sum.inl p.2 : β ⊕ ℕ))])
      (encProd encNat encB) (encList encItem) :=
    ((natBits.comp (by fun_prop)).prod
      ((sumInl encB encNat).comp (snd encNat encB))).cons' (const [])
  obtain ⟨dsent, _, hsent_deg⟩ := hsent_poly.exists_degree
  have hsent := computableInO_comp_polyBox (computableInO_prod_box htlen (gatherBox_dflt encB))
    hsent_deg.inO (c := 4) fun q => by
      have htl := length_encNat_le_log2 (by omega : q.1.2.length ≤ q.1.2.length + q.2.length + 1)
      rw [length_encProd]; dsimp only; omega
  have htagQ_poly : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => (Nat.bits (2 * min p.2.1 p.1 + 1), (Sum.inr p.2.2 : β ⊕ ℕ)))
      (encProd encNat (encProd encNat encNat)) encItem := by
    have hmin : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => min p.2.1 p.1)
        (encProd encNat (encProd encNat encNat)) encNat :=
      binary_min' ((fst _ _).comp (snd _ _)) (fst _ _)
    have hodd : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => 2 * min p.2.1 p.1 + 1)
        (encProd encNat (encProd encNat encNat)) encNat :=
      binary_add' (binary_mul' (const 2) hmin) (const 1)
    exact (natBits.comp hodd).prod ((sumInr encB encNat).comp ((snd _ _).comp (snd _ _)))
  obtain ⟨dmq, hmq_raw⟩ := computableInO_streamMapWith _ htagQ_poly
  let d_q := max (max (max dtl 1) (max dzq 1)) dmq
  have hmq : ComputableInO (fun q : (β × List β) × List ℕ =>
      q.2.zipIdx.map fun p => (Nat.bits (2 * min p.1 q.1.2.length + 1), (Sum.inr p.2 : β ⊕ ℕ)))
      encIn (encList encItem) (gatherBox encB d_q) (gatherBox encB d_q) := by
    refine (hmq_raw.comp (computableInO_prod_box htlen hzq)).weaken
      ⟨5 ^ dmq + 12, fun q => ?_⟩ ⟨5 ^ dmq + 12, fun q => ?_⟩ <;>
    · set B := gatherBox encB d_q q
      have hD1 : 1 ≤ d_q := by dsimp only [d_q]; omega
      have hzq_mem : ∀ p ∈ q.2.zipIdx, (encProd encNat encNat p).length ≤
          2 * (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
            listMax (fun b => (encB b).length) q.1.2 +
            listMax (fun i => (encNat i).length) q.2) + 2 := fun p hp =>
        mem_zipIdx_encPair_length_le encNat hp (n := q.1.2.length + q.2.length)
          (by omega) (by omega)
      have hmq_max := listMax_le hzq_mem
      have he2 : (encList (encProd encNat encNat) q.2.zipIdx).length ≤ 5 * B := by
        simpa only [Nat.one_mul] using encList_le_linearPolyBox (encProd encNat encNat) q.2.zipIdx
          (c₁ := 1) (c₂ := 5) (by rw [List.length_zipIdx]; omega) hzq_mem (by omega) hD1
      have htl_l := length_encNat_le_log2 (by omega : q.1.2.length ≤ q.1.2.length + q.2.length + 1)
      have hp_pair : (encProd encNat (encList (encProd encNat encNat))
            (q.1.2.length, q.2.zipIdx)).length ≤ 8 * B := by
        rw [length_encProd]; dsimp only
        have h3 : 2 * (encNat q.1.2.length).length + 1 ≤ 3 * B :=
          le_linearPolyBox_of_width (c := 3) (by omega) hD1
        omega
      have hpmq : (q.2.zipIdx.length + 1) * ((encNat q.1.2.length).length +
            listMax (fun p => (encProd encNat encNat p).length) q.2.zipIdx + 1) ^ dmq ≤
          5 ^ dmq * B := by
        simpa only [Nat.one_mul] using mul_pow_le_linearPolyBox (c₁ := 1) (c₂ := 5)
          (by rw [List.length_zipIdx]; omega) (by omega) (by dsimp only [d_q]; omega)
      have hb_p : gatherBox encB (max (max dtl 1) (max dzq 1)) q ≤ B :=
        linearPolyBox_mono (by dsimp only [d_q]; omega)
      have hrhs : (5 ^ dmq + 12) * (B + 1) = 5 ^ dmq * B + 12 * B + (5 ^ dmq + 12) := by ring
      dsimp only [Function.comp_apply, gatherBox] at hb_p ⊢
      change _ ≤ (5 ^ dmq + 12) * (B + 1)
      rw [hrhs]
      exact (by omega : _ ≤ 5 ^ dmq * B + 12 * B).trans (Nat.le_add_right _ _)
  exact ⟨_, computableInO_append_box (computableInO_append_box hmt hsent) hmq⟩

/-- Batch indexed lookup `queries.map (table.getD · dflt)` via two LSB radix sorts and a single
streaming scan, running in `O((|table| + |queries| + 1) * poly(log + maxElemLen))` time and space
for arbitrary (possibly duplicate, unsorted, or out-of-range) queries. -/
theorem computableInO_listMap_getD {β : Type} (encB : β ↪ List Bool) :
    ∃ d, ComputableInO (fun q : (β × List β) × List ℕ => q.2.map fun idx => q.1.2.getD idx q.1.1)
      (encProd (encProd encB (encList encB)) (encList encNat)) (encList encB)
      (fun q => (encProd (encProd encB (encList encB)) (encList encNat) q).length +
        (q.1.2.length + q.2.length + 1) *
          (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
            listMax (fun b => (encB b).length) q.1.2 +
            listMax (fun i => (encNat i).length) q.2 + 1) ^ d)
      (fun q => (encProd (encProd encB (encList encB)) (encList encNat) q).length +
        (q.1.2.length + q.2.length + 1) *
          (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
            listMax (fun b => (encB b).length) q.1.2 +
            listMax (fun i => (encNat i).length) q.2 + 1) ^ d) := by
  let encIn := encProd (encProd encB (encList encB)) (encList encNat)
  let encItem := encProd encBits (encSum encB encNat)
  let encOut := encProd encBits encB
  have hlt_enc : ∀ q : (β × List β) × List ℕ, (encList encB q.1.2).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd, length_encProd]; omega
  have hlq_enc : ∀ q : (β × List β) × List ℕ, (encList encNat q.2).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd]; omega
  obtain ⟨dtl, htl_raw⟩ := computableInO_listLength_nat encB
  obtain ⟨dql, hql_raw⟩ := computableInO_listLength_nat encNat
  have htlen := computableInO_comp_listBox (gatherBox_table encB) htl_raw hlt_enc
    (fun _ => by omega) (fun _ => by omega)
  have hqlen := computableInO_comp_listBox (gatherBox_queries encB) hql_raw hlq_enc
    (fun _ => by omega) (fun _ => by omega)
  have hbkey_poly : ComputableInPolyTime (fun t : ℕ => Nat.size (2 * t + 1)) encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.binary_size.comp (by fun_prop))
  obtain ⟨dbk, _, hbk_deg⟩ := hbkey_poly.exists_degree
  obtain ⟨dbq, hbq_raw⟩ := computableInO_natSize_nat
  have hbkey := computableInO_comp_polyBox htlen hbk_deg.inO (c := 2) fun q => by
    have := length_encNat_le_log2 (by omega : q.1.2.length ≤ q.1.2.length + q.2.length + 1)
    omega
  have hbq := computableInO_comp_polyBox hqlen hbq_raw (c := 2) fun q => by
    have := length_encNat_le_log2 (by omega : q.2.length ≤ q.1.2.length + q.2.length + 1)
    omega
  obtain ⟨dtag, htag⟩ := computableInO_gatherTagged encB
  obtain ⟨d_s1, _, hsort1⟩ :=
    computableInO_radixSortLSB_box hbkey htag (cB := 3) (cL := 2) (cM := 8)
    (fun q => by
      have := nat_size_two_mul_add_one_le (n := q.1.2.length + q.2.length)
        (by omega : 2 * q.1.2.length + 1 ≤ 2 * (q.1.2.length + q.2.length + 1))
      omega)
    (fun q => by rw [gatherTagged_len]; omega)
    (fun q r hr => (gatherTagged_mem_len encB q hr).trans (by omega))
  let sorted (q : (β × List β) × List ℕ) :=
    radixSortLSB (Nat.size (2 * q.1.2.length + 1)) (gatherTagged q)
  obtain ⟨dg, hgsf⟩ := computableInO_gatherScan encB
  let matched (q : (β × List β) × List ℕ) := gatherScan q.1.1 (sorted q)
  let d_mat := max d_s1 (max dg 1)
  have hmat : ComputableInO matched encIn (encList encOut)
      (gatherBox encB d_mat) (gatherBox encB d_mat) := by
    refine (hgsf.comp ((gatherBox_dflt encB).prod hsort1)).weaken
      ⟨2 * 13 ^ dg + 50, fun q => ?_⟩ ⟨2 * 13 ^ dg + 50, fun q => ?_⟩ <;>
    · set B := gatherBox encB d_mat q
      set n := q.1.2.length + q.2.length
      set w := Nat.log2 (n + 1) + (encB q.1.1).length +
        listMax (fun b => (encB b).length) q.1.2 + listMax (fun i => (encNat i).length) q.2
      have hsl : (sorted q).length = n + 1 := (length_radixSortLSB _ _).trans (gatherTagged_len q)
      have hsm : ∀ r ∈ sorted q, (encItem r).length ≤ 3 * w + 8 := fun r hr =>
        gatherTagged_mem_len encB q (mem_radixSortLSB_iff.1 hr)
      have hmax := listMax_le hsm
      have henc_s : (encList encItem (sorted q)).length ≤ 17 * B := by
        simpa only [Nat.one_mul] using
          encList_le_linearPolyBox encItem (sorted q) (c₁ := 1) (c₂ := 17)
            (by dsimp only [n] at hsl ⊢; omega) hsm (by dsimp only [w, n]; omega)
            (by dsimp only [d_mat]; omega)
      have hpair_l : (encProd encB (encList encItem) (q.1.1, sorted q)).length ≤ 20 * B := by
        rw [length_encProd]; dsimp only
        have hd : 2 * (encB q.1.1).length + 1 ≤ 3 * B :=
          le_linearPolyBox_of_width (c := 3) (by omega) (by dsimp only [d_mat]; omega)
        omega
      have hu : (encB q.1.1).length + listMax (fun r => (encItem r).length) (sorted q) + 1 ≤
          13 * (w + 1) := by omega
      have hpm : ((sorted q).length + 1) *
            ((encB q.1.1).length + listMax (fun r => (encItem r).length) (sorted q) + 1) ^ dg ≤
          2 * 13 ^ dg * B :=
        mul_pow_le_linearPolyBox (c₁ := 2) (c₂ := 13)
          (by dsimp only [n] at hsl ⊢; omega) (by dsimp only [w, n] at hu ⊢; exact hu)
          (by dsimp only [d_mat]; omega)
      have hp1 : ((encB q.1.1).length + listMax (fun r => (encItem r).length) (sorted q) + 1) ^ dg ≤
          13 ^ dg * B :=
        pow_le_linearPolyBox (by dsimp only [w, n] at hu ⊢; exact hu) (by dsimp only [d_mat]; omega)
      have hlin : ((sorted q).length + 1) *
            ((encB q.1.1).length + listMax (fun r => (encItem r).length) (sorted q) + 1) ≤
          26 * B :=
        mul_le_linearPolyBox (c₁ := 2) (c₂ := 13)
          (by dsimp only [n] at hsl ⊢; omega) (by dsimp only [w, n] at hu ⊢; exact hu)
          (by dsimp only [d_mat]; omega)
      have hb1 : gatherBox encB 1 q ≤ B := linearPolyBox_mono (by dsimp only [d_mat]; omega)
      have hb2 : gatherBox encB d_s1 q ≤ B := linearPolyBox_mono (by dsimp only [d_mat]; omega)
      have hrhs : (2 * 13 ^ dg + 50) * (B + 1) =
          2 * 13 ^ dg * B + 50 * B + (2 * 13 ^ dg + 50) := by ring
      dsimp only [Function.comp_apply, encItem, gatherBox, sorted] at hpair_l hpm hp1 hlin hb1 hb2 ⊢
      have h2 : 2 * 13 ^ dg * B = 2 * (13 ^ dg * B) := by ring
      change _ ≤ (2 * 13 ^ dg + 50) * (B + 1)
      rw [hrhs]
      exact (by omega : _ ≤ 2 * 13 ^ dg * B + 50 * B).trans (Nat.le_add_right _ _)
  have hM_mat : ∀ q, ∀ r ∈ matched q, (encOut r).length ≤
      3 * (Nat.log2 (q.1.2.length + q.2.length + 1) + (encB q.1.1).length +
        listMax (fun b => (encB b).length) q.1.2 +
        listMax (fun i => (encNat i).length) q.2) + 4 := by
    intro q r hr
    set n := q.1.2.length + q.2.length
    set w := Nat.log2 (n + 1) + (encB q.1.1).length +
      listMax (fun b => (encB b).length) q.1.2 + listMax (fun i => (encNat i).length) q.2
    obtain ⟨⟨k, i, hi_mem, hk⟩, hv⟩ := (gatherScan_bounds q.1.1 (sorted q)).2 r hr
    have hi_all := mem_radixSortLSB_iff.1 hi_mem
    have hi_le : (Nat.bits i).length ≤ w + 1 := by
      dsimp only [gatherTagged] at hi_all
      rw [List.mem_append] at hi_all
      rcases hi_all with ht | hq
      · rw [List.mem_append, List.mem_map, List.mem_singleton] at ht
        rcases ht with ⟨_, _, h⟩ | h <;> cases h
      · rw [List.mem_map] at hq
        obtain ⟨⟨_, i'⟩, hi', heq⟩ := hq
        have h1 : i' = i := by injection heq with _ h2; injection h2
        subst h1
        obtain ⟨hi_lt, _, _⟩ := mem_zipIdx_elim hi'
        simpa only [encNat_apply] using
          (length_encNat_le_log2 (by omega : i' ≤ n + 1)).trans (by omega)
    have hv_le : (encB r.2).length ≤ w := by
      rcases hv with heq | ⟨k', hv_mem⟩
      · rw [heq]; omega
      · have hv_all := mem_radixSortLSB_iff.1 hv_mem
        dsimp only [gatherTagged] at hv_all
        rw [List.mem_append] at hv_all
        rcases hv_all with ht | hq
        · rw [List.mem_append, List.mem_map, List.mem_singleton] at ht
          rcases ht with ⟨⟨b, _⟩, hb, heq⟩ | heq
          · have h1 : b = r.2 := by injection heq with _ h2; injection h2
            obtain ⟨hb_lt, _, hbeq⟩ := mem_zipIdx_elim hb
            rw [← h1, hbeq]
            exact (le_listMax (f := fun b => (encB b).length)
              (List.getElem_mem hb_lt)).trans (by omega)
          · have h1 : r.2 = q.1.1 := by injection heq with _ h2; injection h2
            rw [h1]; omega
        · rw [List.mem_map] at hq; obtain ⟨_, _, h⟩ := hq; cases h
    dsimp only [encOut]; rw [length_encProd, hk]; dsimp only [encBits_apply]; omega
  have hlen_mat : ∀ q, (matched q).length ≤ q.1.2.length + q.2.length + 1 := fun q =>
    ((gatherScan_bounds _ _).1).trans ((length_radixSortLSB _ _).trans (gatherTagged_len q)).le
  obtain ⟨d_s2, _, hsort2⟩ := computableInO_radixSortLSB_box hbq hmat (cB := 2) (cL := 2) (cM := 4)
    (fun q => by
      have h1 := nat_size_le_log2_add_one q.2.length
      have h2 := log2_mono (by omega : q.2.length ≤ q.1.2.length + q.2.length + 1)
      omega)
    (fun q => by have := hlen_mat q; omega)
    (fun q r hr => (hM_mat q r hr).trans (by omega))
  obtain ⟨D, hstrip⟩ := computableInO_streamMap_box hsort2 (snd encBits encB) (c₁ := 2) (c₂ := 4)
    (fun q => by rw [length_radixSortLSB]; have := hlen_mat q; omega)
    (fun q r hr => (hM_mat q r (mem_radixSortLSB_iff.1 hr)).trans (by omega))
  exact ⟨D, hstrip.of_enc_eq fun q => congrArg (encList encB) (gatherImpl_eq q.1.1 q.1.2 q.2).symm⟩

/-! ### Radix-sort-backed linear-time `List.zipWith` -/

private def zipScan {α β γ : Type*} (f : α × β → γ) :
    Option α → List (List Bool × (α ⊕ β)) → List γ
  | _, [] => []
  | _, (_, .inl a) :: rest => zipScan f (some a) rest
  | some a, (_, .inr b) :: rest => f (a, b) :: zipScan f none rest
  | none, (_, .inr _) :: rest => zipScan f none rest

private theorem zipScan_no_inr {α β γ : Type*} (f : α × β → γ) (st : Option α)
    (L : List (List Bool × (α ⊕ β))) (h : ∀ p ∈ L, p.2.isLeft = true) :
    zipScan f st L = [] := by
  induction L generalizing st with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, a | b⟩
    · exact ih (some a) fun q hq => h q (List.mem_cons_of_mem _ hq)
    · have := h (k, Sum.inr b) (List.mem_cons_self ..); simp at this

private theorem zipScan_streamEmit {α β γ : Type} (encC : γ ↪ List Bool)
    (f : α × β → γ) (st : Option α) (L : List (List Bool × (α ⊕ β))) :
    encList encC (zipScan f st L) =
      streamEmit
        (fun p : Option α × (List Bool × (α ⊕ β)) => p.2.2.elim some fun _ => none)
        (fun p => encList encC
          (p.2.2.elim (fun _ => []) fun b => p.1.elim [] fun a => [f (a, b)]))
        st L := by
  induction L generalizing st with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, a | b⟩
    · simp [zipScan, streamEmit, encList_nil, ih]
    · cases st <;> simp [zipScan, streamEmit, encList_nil, encList_cons, ih]

private theorem zipScan_bounds {α β γ : Type*} (f : α × β → γ) (st : Option α)
    (L : List (List Bool × (α ⊕ β))) :
    (zipScan f st L).length ≤ L.length ∧
      ∀ c ∈ zipScan f st L, ∃ a b,
        (st = some a ∨ ∃ k, (k, Sum.inl a) ∈ L) ∧ (∃ k, (k, Sum.inr b) ∈ L) ∧ c = f (a, b) := by
  induction L generalizing st with
  | nil => simp [zipScan]
  | cons p t ih =>
    rcases p with ⟨k, a | b⟩
    · obtain ⟨hl, hm⟩ := ih (some a)
      refine ⟨by simp only [zipScan, List.length_cons]; omega, ?_⟩
      intro c hc
      obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
      refine ⟨a', b', ?_, ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩
      rcases ha' with h | ⟨k'', h''⟩
      · injection h with h; subst h; exact Or.inr ⟨k, List.mem_cons_self ..⟩
      · exact Or.inr ⟨k'', List.mem_cons_of_mem _ h''⟩
    · cases st with
      | none =>
        obtain ⟨hl, hm⟩ := ih none
        refine ⟨by simp only [zipScan, List.length_cons]; omega, ?_⟩
        intro c hc
        obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
        exact ⟨a', b', ha'.imp id fun ⟨k'', h''⟩ => ⟨k'', List.mem_cons_of_mem _ h''⟩,
          ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩
      | some a0 =>
        obtain ⟨hl, hm⟩ := ih none
        refine ⟨by simpa only [zipScan, List.length_cons] using Nat.succ_le_succ hl, ?_⟩
        intro c hc
        simp only [zipScan, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨a0, b, Or.inl rfl, ⟨k, List.mem_cons_self ..⟩, rfl⟩
        · obtain ⟨a', b', ha', ⟨k', hb'⟩, rfl⟩ := hm c hc
          rcases ha' with h | ⟨k'', h''⟩
          · cases h
          · exact ⟨a', b', Or.inr ⟨k'', List.mem_cons_of_mem _ h''⟩,
              ⟨k', List.mem_cons_of_mem _ hb'⟩, rfl⟩

private def zipWithImpl {α β γ : Type*} (f : α × β → γ) (xs : List α) (ys : List β) : List γ :=
  let aItems : List (List Bool × (α ⊕ β)) :=
    xs.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)
  let bItems : List (List Bool × (α ⊕ β)) :=
    ys.zipIdx.map fun p => (Nat.bits (2 * p.2 + 1), Sum.inr p.1)
  let sorted := radixSortLSB (Nat.size (2 * (xs.length + ys.length) + 1)) (aItems ++ bItems)
  zipScan f none sorted

private theorem filter_map_zipIdx_parity_ne {α β : Type*} (L : List α) (tag : α → β)
    (bKey off₁ off₂ i : ℕ) (hne : off₁ % 2 ≠ off₂ % 2)
    (hb : ∀ j < L.length, 2 * j + off₁ < 2 ^ bKey) :
    (L.zipIdx.map fun p => (Nat.bits (2 * p.2 + off₁), tag p.1)).filter
      (fun p => evalBits bKey p.1 == 2 * i + off₂) = [] :=
  List.filter_eq_nil_iff.2 fun p hp => by
    rw [List.mem_map] at hp
    obtain ⟨⟨_, j⟩, hj, rfl⟩ := hp
    obtain ⟨hj_lt, _, _⟩ := mem_zipIdx_elim hj
    simp only [evalBits_bits bKey (2 * j + off₁) (hb j hj_lt), beq_iff_eq]
    omega

private theorem filter_map_zipIdx_parity {α β : Type*} (L : List α) (tag : α → β)
    (bKey off i : ℕ) (hb : ∀ j < L.length, 2 * j + off < 2 ^ bKey) :
    (L.zipIdx.map fun p => (Nat.bits (2 * p.2 + off), tag p.1)).filter
      (fun p => evalBits bKey p.1 == 2 * i + off) =
    if hi : i < L.length then [(Nat.bits (2 * i + off), tag L[i])] else [] := by
  rw [List.filter_map]
  split_ifs with hi
  · have hz : L.zipIdx.filter (fun p => evalBits bKey (Nat.bits (2 * p.2 + off)) == 2 * i + off) =
        [(L[i], i)] := by
      have h : L.zipIdx = (List.finRange L.length).map fun j : Fin L.length => (L[j], j.val) :=
        List.ext_getElem (by simp) fun j hj1 _ => by simp [List.getElem_zipIdx]
      rw [h, List.filter_map]
      have hf : (List.finRange L.length).filter
          (fun j : Fin L.length => evalBits bKey (Nat.bits (2 * j.val + off)) == 2 * i + off) =
            [⟨i, hi⟩] := by
        have huniq := list_range_filter_unique hi
          (fun j => evalBits bKey (Nat.bits (2 * j + off)) == 2 * i + off)
          (by simp only [evalBits_bits bKey (2 * i + off) (hb i hi), beq_self_eq_true])
          (fun j hj hne => by
            simp only [evalBits_bits bKey (2 * j + off) (hb j hj), beq_eq_false_iff_ne, ne_eq]
            omega)
        have hm : ((List.finRange L.length).filter
            (fun j : Fin L.length =>
              evalBits bKey (Nat.bits (2 * j.val + off)) == 2 * i + off)).map Fin.val = [i] := by
          rw [← map_finRange_val_eq_range, List.filter_map] at huniq
          exact huniq
        cases hfl : (List.finRange L.length).filter
            (fun j : Fin L.length => evalBits bKey (Nat.bits (2 * j.val + off)) == 2 * i + off) with
        | nil => rw [hfl, List.map_nil] at hm; cases hm
        | cons a t =>
          simp only [hfl, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hm
          exact congrArg₂ List.cons (Fin.ext hm.1) hm.2
      have hf' : (List.finRange L.length).filter
          ((fun p : α × ℕ => evalBits bKey (Nat.bits (2 * p.2 + off)) == 2 * i + off) ∘
            fun j : Fin L.length => (L[j], j.val)) = [⟨i, hi⟩] := hf
      rw [hf', List.map_singleton]; rfl
    have hz' : L.zipIdx.filter
        ((fun p : List Bool × β => evalBits bKey p.1 == 2 * i + off) ∘
          fun p : α × ℕ => (Nat.bits (2 * p.2 + off), tag p.1)) = [(L[i], i)] := hz
    rw [hz', List.map_singleton]
  · have hz : L.zipIdx.filter (fun p => evalBits bKey (Nat.bits (2 * p.2 + off)) == 2 * i + off) =
        [] :=
      List.filter_eq_nil_iff.2 fun ⟨_, j⟩ hj => by
        obtain ⟨hj_lt, _, _⟩ := mem_zipIdx_elim hj
        simp only [evalBits_bits bKey (2 * j + off) (hb j hj_lt), beq_iff_eq]; omega
    have hz' : L.zipIdx.filter
        ((fun p : List Bool × β => evalBits bKey p.1 == 2 * i + off) ∘
          fun p : α × ℕ => (Nat.bits (2 * p.2 + off), tag p.1)) = [] := hz
    rw [hz', List.map_nil]

private theorem zipWithImpl_eq {α β γ : Type*} (f : α × β → γ) (xs : List α) (ys : List β) :
    zipWithImpl f xs ys = List.zipWith (Function.curry f) xs ys := by
  let bKey := Nat.size (2 * (xs.length + ys.length) + 1)
  have hb_pos : 0 < bKey := Nat.size_pos.mpr (by omega)
  have h2b : 2 ^ bKey = 2 * 2 ^ (bKey - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb_pos, pow_succ, Nat.mul_comm]
  have hlt_b : 2 * (xs.length + ys.length) + 1 < 2 ^ bKey := nat_lt_two_pow_size _
  let aItems : List (List Bool × (α ⊕ β)) :=
    xs.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)
  let bItems : List (List Bool × (α ⊕ β)) :=
    ys.zipIdx.map fun p => (Nat.bits (2 * p.2 + 1), Sum.inr p.1)
  have heven (i : ℕ) :
      (aItems ++ bItems).filter (fun p => evalBits bKey p.1 == 2 * i) =
        if hi : i < xs.length then [(Nat.bits (2 * i), Sum.inl xs[i])] else [] := by
    rw [List.filter_append]
    have hb_nil : bItems.filter (fun p => evalBits bKey p.1 == 2 * i) = [] := by
      simpa only [Nat.add_zero] using
        filter_map_zipIdx_parity_ne ys (Sum.inr (α := α)) bKey 1 0 i (by decide)
          (fun j hj => by omega)
    rw [hb_nil, List.append_nil]
    simpa only [Nat.add_zero] using
      filter_map_zipIdx_parity xs (Sum.inl (β := β)) bKey 0 i (fun j hj => by omega)
  have hodd (i : ℕ) :
      (aItems ++ bItems).filter (fun p => evalBits bKey p.1 == 2 * i + 1) =
        if hi : i < ys.length then [(Nat.bits (2 * i + 1), Sum.inr ys[i])] else [] := by
    rw [List.filter_append,
      show aItems = xs.zipIdx.map (fun p => (Nat.bits (2 * p.2 + 0), Sum.inl p.1)) from rfl,
      filter_map_zipIdx_parity_ne xs Sum.inl bKey 0 1 i (by decide) (fun j hj => by omega),
      List.nil_append]
    exact filter_map_zipIdx_parity ys (Sum.inr (α := α)) bKey 1 i (fun j hj => by omega)
  let pairBucket (i : ℕ) : List (List Bool × (α ⊕ β)) :=
    [2 * i, 2 * i + 1].flatMap fun k =>
      (aItems ++ bItems).filter fun p => evalBits bKey p.1 == k
  have hmain : ∀ (k : ℕ) (hk : k ≤ ys.length) (rest : List (List Bool × (α ⊕ β))),
      (∀ p ∈ rest, p.2.isLeft = true) →
      zipScan f none ((List.range k).flatMap pairBucket ++ rest) =
        (List.finRange (min k xs.length)).map fun j : Fin (min k xs.length) =>
          f (xs[j.val]'(by omega), ys[j.val]'(by omega)) := by
    intro k hk rest hrest
    induction k generalizing rest with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      exact zipScan_no_inr f none rest hrest
    | succ k ih =>
      have hk_lt : k < ys.length := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      by_cases hkx : k < xs.length
      · have hpb : pairBucket k =
            [(Nat.bits (2 * k), Sum.inl xs[k]), (Nat.bits (2 * k + 1), Sum.inr ys[k])] := by
          simp only [pairBucket, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            heven, hodd, dite_eq_left hkx, dite_eq_left hk_lt, List.singleton_append]
        have hstep_append : ∀ (l : List ℕ), (∀ i ∈ l, i < xs.length ∧ i < ys.length) →
            zipScan f none (l.flatMap pairBucket ++ (pairBucket k ++ rest)) =
              l.flatMap (fun i =>
                if h : i < xs.length ∧ i < ys.length then [f (xs[i], ys[i])] else []) ++
                zipScan f none (pairBucket k ++ rest) := by
          intro l hl
          induction l with
          | nil => simp
          | cons i t iht =>
            obtain ⟨hix, hiy⟩ := hl i (List.mem_cons_self ..)
            have hpbi : pairBucket i =
                [(Nat.bits (2 * i), Sum.inl xs[i]), (Nat.bits (2 * i + 1), Sum.inr ys[i])] := by
              simp only [pairBucket, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                heven, hodd, dite_eq_left hix, dite_eq_left hiy, List.singleton_append]
            rw [List.flatMap_cons, List.append_assoc, hpbi, List.cons_append, List.cons_append,
              List.nil_append, zipScan, zipScan, iht fun u hu => hl u (List.mem_cons_of_mem _ hu),
              List.flatMap_cons, dite_eq_left ⟨hix, hiy⟩, List.singleton_append, List.cons_append]
        rw [hstep_append (List.range k) fun i hi => by have := List.mem_range.1 hi; omega,
          hpb, List.cons_append, List.cons_append, List.nil_append, zipScan, zipScan,
          zipScan_no_inr f none rest hrest]
        refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
        · have hl1 : ((List.range k).flatMap fun i =>
              if h : i < xs.length ∧ i < ys.length then [f (xs[i], ys[i])] else []).length = k := by
            rw [List.length_flatMap]
            have hcongr : (List.range k).map (fun i =>
                (if h : i < xs.length ∧ i < ys.length then [f (xs[i], ys[i])] else []).length) =
                List.replicate k 1 :=
              List.ext_getElem (by simp) fun i hi1 _ => by
                have hi : i < k := by simpa using hi1
                simp [show i < xs.length by omega, show i < ys.length by omega]
            rw [hcongr, List.sum_replicate, smul_eq_mul, mul_one]
          simp [hl1]; omega
        · have hj : j < min (k + 1) xs.length := by simpa using hj2
          have hl1 : (List.range k).flatMap (fun i =>
              if h : i < xs.length ∧ i < ys.length then [f (xs[i], ys[i])] else []) =
              (List.finRange k).map fun i : Fin k =>
                f (xs[i.val]'(by omega), ys[i.val]'(by omega)) := by
            rw [← map_finRange_val_eq_range k, List.flatMap_map, List.map_eq_flatMap]
            refine List.flatMap_congr fun i _ => ?_
            simp [show i.val < xs.length by omega, show i.val < ys.length by omega]
          simp only [hl1]
          by_cases hjk : j < k
          · rw [List.getElem_append_left (by simp [hjk])]
            simp
          · have hjeq : j = k := by omega
            subst hjeq
            rw [List.getElem_append_right (by simp)]
            simp
      · have hpb : pairBucket k = [(Nat.bits (2 * k + 1), Sum.inr ys[k])] := by
          simp only [pairBucket, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            heven, hodd, dite_eq_right hkx, dite_eq_left hk_lt, List.nil_append]
        have hstep_drop : ∀ (l : List ℕ), (∀ i ∈ l, i < ys.length) →
            zipScan f none (l.flatMap pairBucket ++ (pairBucket k ++ rest)) =
              zipScan f none (l.flatMap pairBucket) := by
          intro l hl
          induction l with
          | nil =>
            simp [hpb, zipScan, zipScan_no_inr f none rest hrest]
          | cons i t iht =>
            have hiy := hl i (List.mem_cons_self ..)
            rw [List.flatMap_cons, List.append_assoc]
            by_cases hix : i < xs.length
            · have hpbi : pairBucket i =
                  [(Nat.bits (2 * i), Sum.inl xs[i]), (Nat.bits (2 * i + 1), Sum.inr ys[i])] := by
                simp only [pairBucket, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  heven, hodd, dite_eq_left hix, dite_eq_left hiy, List.singleton_append]
              simp only [hpbi, List.cons_append, List.nil_append, zipScan,
                iht fun u hu => hl u (List.mem_cons_of_mem _ hu)]
            · have hpbi : pairBucket i = [(Nat.bits (2 * i + 1), Sum.inr ys[i])] := by
                simp only [pairBucket, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  heven, hodd, dite_eq_right hix, dite_eq_left hiy, List.nil_append]
              simp only [hpbi, List.singleton_append, zipScan,
                iht fun u hu => hl u (List.mem_cons_of_mem _ hu)]
        rw [hstep_drop (List.range k) fun i hi => by have := List.mem_range.1 hi; omega]
        have hih := ih (by omega) [] (by simp)
        rw [List.append_nil] at hih
        rw [hih]
        have hmin_eq : min k xs.length = min (k + 1) xs.length := by omega
        refine List.ext_getElem (by simp [hmin_eq]) fun j hj1 hj2 => by simp
  dsimp only [zipWithImpl]
  change zipScan f none (radixSortLSB bKey (aItems ++ bItems)) = _
  rw [radixSortLSB_eq, h2b, range_two_mul, List.flatMap_assoc]
  have hsplit : List.range (2 ^ (bKey - 1)) =
      List.range ys.length ++
        (List.range (2 ^ (bKey - 1) - ys.length)).map (ys.length + ·) := by
    conv_lhs => rw [show 2 ^ (bKey - 1) = ys.length + (2 ^ (bKey - 1) - ys.length) by omega,
      List.range_add]
  rw [hsplit, List.flatMap_append]
  have hrest : ∀ p ∈ ((List.range (2 ^ (bKey - 1) - ys.length)).map
      (ys.length + ·)).flatMap pairBucket, p.2.isLeft = true := fun p hp => by
    rw [List.mem_flatMap] at hp
    obtain ⟨i, hi, hp'⟩ := hp
    rw [List.mem_map] at hi
    obtain ⟨u, _, rfl⟩ := hi
    simp only [pairBucket, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      heven, hodd, dite_eq_right (by omega : ¬ ys.length + u < ys.length), List.append_nil] at hp'
    split_ifs at hp'
    · rw [List.mem_singleton] at hp'; rw [hp']; rfl
    · simp at hp'
  change zipScan f none ((List.range ys.length).flatMap pairBucket ++ _) = _
  rw [hmain ys.length le_rfl _ hrest]
  refine List.ext_getElem (by simp [Nat.min_comm]) fun j hj1 hj2 => ?_
  have hj : j < min ys.length xs.length := by simpa using hj1
  simp [Function.curry]

private theorem computableInO_zipScan {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (f : α × β → γ) (hf : ComputableInPolyTime f (encProd encA encB) encC) :
    ∃ dz df_out, ComputableInO (fun p : Option α × List (List Bool × (α ⊕ β)) => zipScan f p.1 p.2)
      (encProd (encOption encA) (encList (encProd encBits (encSum encA encB))))
      (encList encC)
      (fun p => (encProd (encOption encA) (encList (encProd encBits (encSum encA encB))) p).length +
        (p.2.length + 1) *
          ((encOption encA p.1).length +
            listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^ dz)
      (fun p => ((encOption encA p.1).length +
          listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^ dz +
        (p.2.length + 1) *
          ((encOption encA p.1).length +
            listMax (fun r => (encProd encBits (encSum encA encB) r).length) p.2 + 1) ^
            df_out) := by
  let encVal := encSum encA encB
  let encItem := encProd encBits encVal
  let zNext : Option α × (List Bool × (α ⊕ β)) → Option α :=
    fun p => p.2.2.elim some fun _ => none
  let zEmit : Option α × (List Bool × (α ⊕ β)) → List γ :=
    fun p => p.2.2.elim (fun _ => []) fun b => p.1.elim [] fun a => [f (a, b)]
  have hzNext : ComputableInPolyTime zNext (encProd (encOption encA) encItem) (encOption encA) :=
    sumElimWithInput ((snd _ _).comp (snd _ _)) ((optionSome encA).comp (snd _ _)) (const none)
  have hzEmit : ComputableInPolyTime zEmit (encProd (encOption encA) encItem) (encList encC) := by
    have hright : ComputableInPolyTime
        (fun p : (Option α × (List Bool × (α ⊕ β))) × β =>
          p.1.1.elim ([] : List γ) fun a => [f (a, p.2)])
        (encProd (encProd (encOption encA) encItem) encB) (encList encC) := by
      have hopt : ComputableInPolyTime
          (fun p : (Option α × (List Bool × (α ⊕ β))) × β => p.1.1)
          (encProd (encProd (encOption encA) encItem) encB) (encOption encA) :=
        (fst _ _).comp (fst _ _)
      have hbody : ComputableInPolyTime
          (fun p : ((Option α × (List Bool × (α ⊕ β))) × β) × α => [f (p.2, p.1.2)])
          (encProd (encProd (encProd (encOption encA) encItem) encB) encA) (encList encC) :=
        (hf.comp ((snd _ _).prod ((snd _ _).comp (fst _ _)))).cons' (const [])
      exact hopt.optionElimWithInput (const []) hbody
    exact sumElimWithInput ((snd _ _).comp (snd _ _)) (const []) hright
  have hzState_le : ∀ (st : Option α) (L : List (List Bool × (α ⊕ β))) (j : ℕ),
      (encOption encA (streamState st zNext L j)).length ≤
        (encOption encA st).length + listMax (fun p => (encItem p).length) L := by
    intro st L j
    have hrec : ∀ (l : List (List Bool × (α ⊕ β))) (s : Option α),
        (encOption encA (l.foldl (fun a b => zNext (a, b)) s)).length ≤
          max (encOption encA s).length (listMax (fun p => (encItem p).length) l) := by
      intro l s
      induction l generalizing s with
      | nil => simp
      | cons p t ih =>
        rw [List.foldl_cons]
        have h1 := ih (zNext (s, p))
        have hmax_p := le_listMax (f := fun r => (encItem r).length)
          (List.mem_cons_self (a := p) (l := t))
        have hmax_t : listMax (fun r => (encItem r).length) t ≤
            listMax (fun r => (encItem r).length) (p :: t) :=
          listMax_le fun r hr => le_listMax (f := fun r => (encItem r).length)
            (List.mem_cons_of_mem _ hr)
        rcases p with ⟨k, a | b⟩
        · have ha : (encOption encA (some a)).length ≤ (encItem (k, Sum.inl a)).length := by
            dsimp only [encItem, encVal]
            rw [encOption_some, List.length_cons, length_encProd, length_encSum]
            dsimp only [Sum.elim]; omega
          simp only [zNext, Sum.elim_inl] at h1 ⊢; omega
        · simp only [zNext, Sum.elim_inr, encOption_none, List.length_nil] at h1 ⊢; omega
    have hmt : listMax (fun r => (encItem r).length) (L.take j) ≤
        listMax (fun r => (encItem r).length) L :=
      listMax_le fun r hr => le_listMax (f := fun r => (encItem r).length) (List.mem_of_mem_take hr)
    exact (hrec (L.take j) st).trans (by omega)
  obtain ⟨df_out, _, hdeg_f⟩ := hf.exists_degree
  obtain ⟨cf_out, hcf_out⟩ := hdeg_f.inO.length_le
  let lMaxZ : Option α × List (List Bool × (α ⊕ β)) → ℕ :=
    fun p => (encOption encA p.1).length + listMax (fun r => (encItem r).length) p.2
  obtain ⟨dz, hzsf⟩ := computableInO_streamFold (encA := encItem) (encS := encOption encA)
    (encB := encC) Prod.fst Prod.snd (fun _ => rfl) hzNext hzEmit
    (g := fun p : Option α × List (List Bool × (α ⊕ β)) => zipScan f p.1 p.2)
    (fun p => zipScan_streamEmit encC f p.1 p.2)
    (lMax := lMaxZ)
    (B := fun p => (p.2.length + 1) * (lMaxZ p + 1) ^ df_out)
    (fun p j _ => hzState_le p.1 p.2 j)
    (fun p j hj => (le_listMax (f := fun r => (encItem r).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
    ⟨4 * cf_out * 3 ^ df_out + 2, fun p => by
      obtain ⟨hl, hm⟩ := zipScan_bounds f p.1 p.2
      have hmem : ∀ c ∈ zipScan f p.1 p.2,
          (encC c).length ≤ 2 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out := by
        intro c hc
        obtain ⟨a, b, ha, ⟨k', hb⟩, rfl⟩ := hm c hc
        have ha_le : (encA a).length ≤ lMaxZ p := by
          rcases ha with heq | ⟨k, ha_mem⟩
          · dsimp only [lMaxZ]; rw [heq, encOption_some, List.length_cons]; omega
          · have h1 := le_listMax (f := fun r => (encItem r).length) ha_mem
            have hpair : (encItem (k, Sum.inl a)).length =
                2 * (encBits k).length + 1 + ((encA a).length + 1) := by
              dsimp only [encItem, encVal]; rw [length_encProd, length_encSum]; rfl
            dsimp only [lMaxZ]; omega
        have hb_le : (encB b).length ≤ lMaxZ p := by
          have h1 := le_listMax (f := fun r => (encItem r).length) hb
          have hpair : (encItem (k', Sum.inr b)).length =
              2 * (encBits k').length + 1 + ((encB b).length + 1) := by
            dsimp only [encItem, encVal]; rw [length_encProd, length_encSum]; rfl
          dsimp only [lMaxZ]; omega
        have hpair : (encProd encA encB (a, b)).length + 1 ≤ 3 * (lMaxZ p + 1) := by
          rw [length_encProd]; dsimp only; omega
        have hp : ((encProd encA encB (a, b)).length + 1) ^ df_out ≤
            3 ^ df_out * (lMaxZ p + 1) ^ df_out := by
          calc _ ≤ (3 * (lMaxZ p + 1)) ^ df_out := Nat.pow_le_pow_left hpair df_out
            _ = 3 ^ df_out * (lMaxZ p + 1) ^ df_out := Nat.mul_pow _ _ _
        have h1 := (hcf_out (a, b)).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp 1))
        have hpos : 1 ≤ 3 ^ df_out * (lMaxZ p + 1) ^ df_out :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
        nlinarith
      have hlen := length_encList_le encC (zipScan f p.1 p.2) hmem
      have hpos : 1 ≤ (lMaxZ p + 1) ^ df_out := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hcoef : 2 * (2 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out) + 1 ≤
          (4 * cf_out * 3 ^ df_out + 2) * (lMaxZ p + 1) ^ df_out := by
        calc 2 * (2 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out) + 1
            = 4 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out + 1 := by ring
          _ ≤ 4 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out +
              2 * (lMaxZ p + 1) ^ df_out := by omega
          _ = (4 * cf_out * 3 ^ df_out + 2) * (lMaxZ p + 1) ^ df_out := by ring
      calc (encList encC (zipScan f p.1 p.2)).length
          ≤ (zipScan f p.1 p.2).length *
              (2 * (2 * cf_out * 3 ^ df_out * (lMaxZ p + 1) ^ df_out) + 1) := hlen
        _ ≤ p.2.length * ((4 * cf_out * 3 ^ df_out + 2) * (lMaxZ p + 1) ^ df_out) :=
            Nat.mul_le_mul hl hcoef
        _ = (4 * cf_out * 3 ^ df_out + 2) * (p.2.length * (lMaxZ p + 1) ^ df_out) := by ring
        _ ≤ (4 * cf_out * 3 ^ df_out + 2) * ((p.2.length + 1) * (lMaxZ p + 1) ^ df_out + 1) :=
            Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right ((lMaxZ p + 1) ^ df_out)
              (Nat.le_succ p.2.length)).trans (Nat.le_succ _))⟩
  exact ⟨dz, df_out, hzsf⟩

private abbrev zipBox {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (d : ℕ)
    (q : List α × List β) : ℕ :=
  linearPolyBox
    (encProd (encList encA) (encList encB) q).length
    (q.1.length + q.2.length)
    (Nat.log2 (q.1.length + q.2.length + 1) +
      listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2)
    d

private def zipTagged {α β : Type*} (q : List α × List β) : List (List Bool × (α ⊕ β)) :=
  (q.1.zipIdx.map fun p => (Nat.bits (2 * p.2), Sum.inl p.1)) ++
    (q.2.zipIdx.map fun p => (Nat.bits (2 * p.2 + 1), Sum.inr p.1))

private theorem zipTagged_len {α β : Type*} (q : List α × List β) :
    (zipTagged q).length = q.1.length + q.2.length := by
  simp [zipTagged]

private theorem zipTagged_mem_len {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (q : List α × List β) {p : List Bool × (α ⊕ β)} (hp : p ∈ zipTagged q) :
    (encProd encBits (encSum encA encB) p).length ≤
      3 * (Nat.log2 (q.1.length + q.2.length + 1) +
        listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2) + 6 := by
  set n := q.1.length + q.2.length
  set w := Nat.log2 (n + 1) +
    listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2
  have hbits : ∀ k ≤ 2 * (n + 1), (Nat.bits k).length ≤ w + 2 := fun k hk => by
    simpa only [encNat_apply] using (log2_two_mul_add_one_le hk).trans (by omega)
  dsimp only [zipTagged] at hp
  rw [List.mem_append] at hp
  rcases hp with ha | hb
  · rw [List.mem_map] at ha
    obtain ⟨⟨a, i⟩, hi, rfl⟩ := ha
    obtain ⟨hi_lt, _, rfl⟩ := mem_zipIdx_elim hi
    have hk := hbits (2 * i) (by omega)
    have ha' := le_listMax (f := fun a => (encA a).length) (List.getElem_mem hi_lt)
    rw [length_encProd, length_encSum]; dsimp only [encBits_apply, Sum.elim]; omega
  · rw [List.mem_map] at hb
    obtain ⟨⟨b, i⟩, hi, rfl⟩ := hb
    obtain ⟨hi_lt, _, rfl⟩ := mem_zipIdx_elim hi
    have hk := hbits (2 * i + 1) (by omega)
    have hb' := le_listMax (f := fun b => (encB b).length) (List.getElem_mem hi_lt)
    rw [length_encProd, length_encSum]; dsimp only [encBits_apply, Sum.elim]; omega

private theorem zipBox_fst {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInO (Prod.fst : List α × List β → List α)
      (encProd (encList encA) (encList encB)) (encList encA)
      (zipBox encA encB 1) (zipBox encA encB 1) :=
  (ComputableInO.fst _ _).weaken
    ⟨2, fun q => by dsimp only [zipBox, linearPolyBox]; omega⟩
    ⟨2, fun q => by dsimp only [zipBox, linearPolyBox]; omega⟩

private theorem zipBox_snd {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInO (Prod.snd : List α × List β → List β)
      (encProd (encList encA) (encList encB)) (encList encB)
      (zipBox encA encB 1) (zipBox encA encB 1) :=
  (ComputableInO.snd _ _).weaken
    ⟨2, fun q => by dsimp only [zipBox, linearPolyBox]; omega⟩
    ⟨2, fun q => by dsimp only [zipBox, linearPolyBox]; omega⟩

private theorem computableInO_zipTagged {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ∃ d, ComputableInO (zipTagged (α := α) (β := β))
      (encProd (encList encA) (encList encB))
      (encList (encProd encBits (encSum encA encB)))
      (zipBox encA encB d) (zipBox encA encB d) := by
  let encIn := encProd (encList encA) (encList encB)
  have ha_enc : ∀ q : List α × List β, (encList encA q.1).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd]; omega
  have hb_enc : ∀ q : List α × List β, (encList encB q.2).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd]; omega
  obtain ⟨dza, hza_raw⟩ := computableInO_listZipIdx encA
  obtain ⟨dzb, hzb_raw⟩ := computableInO_listZipIdx encB
  have hza := computableInO_comp_listBox (zipBox_fst encA encB) hza_raw ha_enc
    (fun _ => by omega) (fun _ => by omega)
  have hzb := computableInO_comp_listBox (zipBox_snd encA encB) hzb_raw hb_enc
    (fun _ => by omega) (fun _ => by omega)
  obtain ⟨dma, hma⟩ := computableInO_streamMap_box hza
    (f := fun p : α × ℕ => (Nat.bits (2 * p.2), (Sum.inl p.1 : α ⊕ β)))
    ((natBits.comp (by fun_prop)).prod ((sumInl encA encB).comp (fst _ _))) (c₁ := 1) (c₂ := 2)
    (fun q => by rw [List.length_zipIdx]; omega)
    (fun q p hp => by
      have h := mem_zipIdx_encPair_length_le encA hp (n := q.1.length + q.2.length)
        (w := Nat.log2 (q.1.length + q.2.length + 1) +
          listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2)
        (by omega) (by omega)
      omega)
  obtain ⟨dmb, hmb⟩ := computableInO_streamMap_box hzb
    (f := fun p : β × ℕ => (Nat.bits (2 * p.2 + 1), (Sum.inr p.1 : α ⊕ β)))
    ((natBits.comp (by fun_prop)).prod ((sumInr encA encB).comp (fst _ _))) (c₁ := 1) (c₂ := 2)
    (fun q => by rw [List.length_zipIdx]; omega)
    (fun q p hp => by
      have h := mem_zipIdx_encPair_length_le encB hp (n := q.1.length + q.2.length)
        (w := Nat.log2 (q.1.length + q.2.length + 1) +
          listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2)
        (by omega) (by omega)
      omega)
  exact ⟨max dma dmb, computableInO_append_box hma hmb⟩

/-- Linear-times-polylog pointwise `List.zipWith` via one LSB radix sort and one streaming scan,
avoiding the quadratic time bound of `ComputableInO.zipFold`. -/
theorem computableInO_listZipWith {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (f : α × β → γ) (hf : ComputableInPolyTime f (encProd encA encB) encC) :
    ∃ d, ComputableInO (fun q : List α × List β => List.zipWith (Function.curry f) q.1 q.2)
      (encProd (encList encA) (encList encB)) (encList encC)
      (fun q => (encProd (encList encA) (encList encB) q).length +
        (q.1.length + q.2.length + 1) *
          (Nat.log2 (q.1.length + q.2.length + 1) +
            listMax (fun a => (encA a).length) q.1 +
            listMax (fun b => (encB b).length) q.2 + 1) ^ d)
      (fun q => (encProd (encList encA) (encList encB) q).length +
        (q.1.length + q.2.length + 1) *
          (Nat.log2 (q.1.length + q.2.length + 1) +
            listMax (fun a => (encA a).length) q.1 +
            listMax (fun b => (encB b).length) q.2 + 1) ^ d) := by
  let encIn := encProd (encList encA) (encList encB)
  let encItem := encProd encBits (encSum encA encB)
  have ha_enc : ∀ q : List α × List β, (encList encA q.1).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd]; omega
  have hb_enc : ∀ q : List α × List β, (encList encB q.2).length ≤ (encIn q).length :=
    fun q => by dsimp only [encIn]; rw [length_encProd]; omega
  obtain ⟨dal, hal_raw⟩ := computableInO_listLength_nat encA
  obtain ⟨dbl, hbl_raw⟩ := computableInO_listLength_nat encB
  have hal := computableInO_comp_listBox (zipBox_fst encA encB) hal_raw ha_enc
    (fun _ => by omega) (fun _ => by omega)
  have hbl := computableInO_comp_listBox (zipBox_snd encA encB) hbl_raw hb_enc
    (fun _ => by omega) (fun _ => by omega)
  have hbk_poly : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.size (2 * (p.1 + p.2) + 1))
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.binary_size.comp (by fun_prop))
  obtain ⟨dbk, _, hbk_deg⟩ := hbk_poly.exists_degree
  have hbkey := computableInO_comp_polyBox (computableInO_prod_box hal hbl) hbk_deg.inO (c := 5)
    fun q => by
      have h1 := length_encNat_le_log2 (by omega : q.1.length ≤ q.1.length + q.2.length + 1)
      have h2 := length_encNat_le_log2 (by omega : q.2.length ≤ q.1.length + q.2.length + 1)
      rw [length_encProd]; dsimp only; omega
  obtain ⟨dtag, htag⟩ := computableInO_zipTagged encA encB
  obtain ⟨d_s, hd_s, hsort⟩ :=
    computableInO_radixSortLSB_box hbkey htag (cB := 3) (cL := 1) (cM := 6)
    (fun q => by
      dsimp only
      have := nat_size_two_mul_add_one_le (n := q.1.length + q.2.length)
        (by omega : 2 * (q.1.length + q.2.length) + 1 ≤ 2 * (q.1.length + q.2.length + 1))
      omega)
    (fun q => by rw [zipTagged_len]; omega)
    (fun q r hr => (zipTagged_mem_len encA encB q hr).trans (by omega))
  let sorted (q : List α × List β) :=
    radixSortLSB (Nat.size (2 * (q.1.length + q.2.length) + 1)) (zipTagged q)
  obtain ⟨dz, df_out, hzsf⟩ := computableInO_zipScan f hf
  let D := max d_s (max dz df_out)
  refine ⟨D, ((hzsf.comp ((computableInO_pair_const_id (encS := encOption encA)
      (none : Option α)).comp hsort)).of_enc_eq
    fun q => congrArg (encList encC) (zipWithImpl_eq f q.1 q.2).symm).weaken
    ⟨7 ^ dz + 7 ^ df_out + 30, fun q => ?_⟩ ⟨7 ^ dz + 7 ^ df_out + 30, fun q => ?_⟩⟩ <;>
  · set B := zipBox encA encB D q
    have hsl : (sorted q).length = q.1.length + q.2.length :=
      (length_radixSortLSB _ _).trans (zipTagged_len q)
    have hsm : ∀ r ∈ sorted q, (encItem r).length ≤
        3 * (Nat.log2 (q.1.length + q.2.length + 1) +
          listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2) + 6 :=
      fun r hr => zipTagged_mem_len encA encB q (mem_radixSortLSB_iff.1 hr)
    have henc_s : (encList encItem (sorted q)).length ≤ 13 * B := by
      simpa only [Nat.one_mul] using
        encList_le_linearPolyBox encItem (sorted q) (c₁ := 1) (c₂ := 13)
        (by omega) hsm (by omega) (by dsimp only [D]; omega)
    have hpair_l : (encProd (encOption encA) (encList encItem) (none, sorted q)).length =
        (encList encItem (sorted q)).length + 1 := by
      rw [length_encProd]; dsimp only; rw [encOption_none, List.length_nil]; omega
    have hu : (encOption encA none).length + listMax (fun r => (encItem r).length) (sorted q) + 1 ≤
        7 * (Nat.log2 (q.1.length + q.2.length + 1) +
          listMax (fun a => (encA a).length) q.1 + listMax (fun b => (encB b).length) q.2 + 1) := by
      rw [encOption_none, List.length_nil]; have := listMax_le hsm; omega
    have hpz : ((sorted q).length + 1) *
          ((encOption encA none).length +
            listMax (fun r => (encItem r).length) (sorted q) + 1) ^ dz ≤
        7 ^ dz * B := by
      simpa only [Nat.one_mul] using mul_pow_le_linearPolyBox (c₁ := 1) (c₂ := 7) (by omega) hu
        (by dsimp only [D]; omega)
    have hpz1 : ((encOption encA none).length +
          listMax (fun r => (encItem r).length) (sorted q) + 1) ^ dz ≤
        7 ^ dz * B := pow_le_linearPolyBox hu (by dsimp only [D]; omega)
    have hpf : ((sorted q).length + 1) *
          ((encOption encA none).length +
            listMax (fun r => (encItem r).length) (sorted q) + 1) ^ df_out ≤
        7 ^ df_out * B := by
      simpa only [Nat.one_mul] using mul_pow_le_linearPolyBox (c₁ := 1) (c₂ := 7) (by omega) hu
        (by dsimp only [D]; omega)
    have hb : zipBox encA encB d_s q ≤ B := linearPolyBox_mono (le_max_left _ _)
    have hrhs : (7 ^ dz + 7 ^ df_out + 30) * (B + 1) =
        7 ^ dz * B + 7 ^ df_out * B + 30 * B + (7 ^ dz + 7 ^ df_out + 30) := by ring
    dsimp only [Function.comp_apply, encItem, zipBox, sorted] at henc_s hpair_l hpz hpz1 hpf hb ⊢
    change _ ≤ (7 ^ dz + 7 ^ df_out + 30) * (B + 1)
    try rw [hpair_l]
    rw [hrhs]
    exact (by omega : _ ≤ 7 ^ dz * B + 7 ^ df_out * B + 30 * B + 30).trans
      (Nat.add_le_add_left (Nat.le_add_left 30 _) _)

end Turing.MultiTapeTM
