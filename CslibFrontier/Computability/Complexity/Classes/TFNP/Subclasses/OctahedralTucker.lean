/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.KneserTucker
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin

/-!
# Octahedral Tucker's Lemma in `PPA`

We formalize the circuit search problem `Cslib.Complexity.OctahedralTucker` for the octahedral
Tucker lemma ([FreundTodd1981]; [Matousek2004, Lemma 1]) and place it in the TFNP subclass `PPA`
([Papadimitriou1994PPAD]; [AisenbergBonetBuss2020]).

## Scope

This module formalizes the zero-promise circuit search problem `OctahedralTucker`, its totality,
and the polynomial-time search reduction proving `OctahedralTucker ∈ PPA`. `PPA`-hardness and
`PPA`-completeness of `OctahedralTucker` are outside the scope of this module.

## References

* [J. Aisenberg, M. L. Bonet, and S. Buss, *2-D Tucker is PPA complete*][AisenbergBonetBuss2020].
* [R. M. Freund and M. J. Todd, *A constructive proof of Tucker's combinatorial
  lemma*][FreundTodd1981].
* [J. Matoušek, *A Combinatorial Proof of Kneser's Conjecture*][Matousek2004], Lemma 1.
* [C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs
  of existence*][Papadimitriou1994PPAD].
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Combinatorics Turing.MultiTapeTM

/-! ### Instances and canonical bit encodings -/

/-- A zero-promise instance of the octahedral Tucker search problem: ambient dimension `dim + 2`,
label bound `dim + 1`, and a Boolean circuit evaluating the canonical positive representative. -/
structure OctahedralTuckerInstance where
  /-- Dimension offset; ambient sign-vector dimension is `dim + 2` and label bound is `dim + 1`. -/
  dim : ℕ
  /-- Boolean circuit code evaluated on canonical sign-vector encodings. -/
  circuit : CircuitCode

/-- Canonical bit-string encoding of `OctahedralTuckerInstance`: `dim` in unary (framed),
followed by `circuit`. -/
enc_structure encOctahedralTucker : OctahedralTuckerInstance where
  dim : encUnary,
  circuit : encCode

/-! ### Sign-vector bit encoding and zero-promise antipodal wrapper -/

/-- Encode a sign vector `x : Fin n → Option Bool` into `2 * n` bits (`none ↦ [false, false]`,
`some b ↦ [true, b]`). -/
def encodeSignVec (n : ℕ) (x : Fin n → Option Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    if hi : i < n then
      match x ⟨i, hi⟩ with
      | none => [false, false]
      | some b => [true, b]
    else []

/-- Decode `2 * n` bits into a sign vector `Fin n → Option Bool`. -/
def decodeSignVec (n : ℕ) (u : List Bool) (i : Fin n) : Option Bool :=
  if u.getD (2 * i.val) false then some (u.getD (2 * i.val + 1) false) else none

/-- Definitional specification of `encodeSignVec`. -/
theorem encodeSignVec_eq (n : ℕ) (x : Fin n → Option Bool) :
    encodeSignVec n x =
      (List.range n).flatMap fun i =>
        if hi : i < n then
          match x ⟨i, hi⟩ with
          | none => [false, false]
          | some b => [true, b]
        else [] := by
  unfold encodeSignVec
  rfl

/-- Definitional specification of `decodeSignVec`. -/
theorem decodeSignVec_eq (n : ℕ) (u : List Bool) (i : Fin n) :
    decodeSignVec n u i =
      if u.getD (2 * i.val) false then some (u.getD (2 * i.val + 1) false) else none := by
  unfold decodeSignVec
  rfl

private lemma length_flatMap_two {α : Type*} (l : List α) (f : α → List Bool)
    (hf : ∀ a ∈ l, (f a).length = 2) : (l.flatMap f).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih fun b hb => hf b (by simp [hb])]
    omega

theorem length_encodeSignVec (n : ℕ) (x : Fin n → Option Bool) :
    (encodeSignVec n x).length = 2 * n := by
  have hlen : ∀ i ∈ List.range n,
      (if hi : i < n then
        match x ⟨i, hi⟩ with
        | none => [false, false]
        | some b => [true, b]
      else ([] : List Bool)).length = 2 := by
    intro i hi
    rw [List.mem_range] at hi
    simp only [hi, ↓reduceDIte]
    cases x ⟨i, hi⟩ <;> rfl
  rw [encodeSignVec, length_flatMap_two _ _ hlen, List.length_range]

private lemma getD_flatMap_two (m : ℕ) (f : ℕ → List Bool)
    (hf : ∀ j < m, (f j).length = 2) (i : ℕ) (hi : i < m) :
    ((List.range m).flatMap f).getD (2 * i) false = (f i).getD 0 false ∧
      ((List.range m).flatMap f).getD (2 * i + 1) false = (f i).getD 1 false := by
  induction m generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    have hpre_len : ((List.range m).flatMap f).length = 2 * m := by
      rw [length_flatMap_two _ _ fun j hj => hf j (Nat.lt_succ_of_lt (List.mem_range.1 hj)),
        List.length_range]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | rfl
    · have h0 : 2 * i < ((List.range m).flatMap f).length := by omega
      have h1 : 2 * i + 1 < ((List.range m).flatMap f).length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h0,
        List.getElem?_append_left h1]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i him
    · have hge0 : ((List.range i).flatMap f).length ≤ 2 * i := by omega
      have hge1 : ((List.range i).flatMap f).length ≤ 2 * i + 1 := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge0,
        List.getElem?_append_right hge1, hpre_len]
      have h20 : 2 * i - 2 * i = 0 := by omega
      have h21 : 2 * i + 1 - 2 * i = 1 := by omega
      rw [h20, h21]
      exact ⟨rfl, rfl⟩

private lemma getD_encodeSignVec (n : ℕ) (x : Fin n → Option Bool) (i : ℕ) (hi : i < n) :
    (encodeSignVec n x).getD (2 * i) false = (x ⟨i, hi⟩).isSome ∧
      (encodeSignVec n x).getD (2 * i + 1) false = (x ⟨i, hi⟩).getD false := by
  let f : ℕ → List Bool := fun j =>
    if hj : j < n then
      match x ⟨j, hj⟩ with
      | none => [false, false]
      | some b => [true, b]
    else []
  have hlen : ∀ j < n, (f j).length = 2 := fun j hj => by
    simp only [f, hj, ↓reduceDIte]
    cases x ⟨j, hj⟩ <;> rfl
  obtain ⟨h0, h1⟩ := getD_flatMap_two n f hlen i hi
  change (encodeSignVec n x).getD (2 * i) false = (f i).getD 0 false at h0
  change (encodeSignVec n x).getD (2 * i + 1) false = (f i).getD 1 false at h1
  simp only [f, hi, ↓reduceDIte] at h0 h1
  cases hxi : x ⟨i, hi⟩ <;> simp only [hxi] at h0 h1 <;> exact ⟨h0, h1⟩

@[simp]
theorem decodeSignVec_encodeSignVec (n : ℕ) (x : Fin n → Option Bool) :
    decodeSignVec n (encodeSignVec n x) = x := by
  funext i
  obtain ⟨h0, h1⟩ := getD_encodeSignVec n x i.val i.isLt
  simp only [decodeSignVec, h0, h1]
  cases hxi : x i <;> rfl

private def normSignBits (n : ℕ) (u : List Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    if u.getD (2 * i) false then [true, u.getD (2 * i + 1) false] else [false, false]

private def flipSignBits (n : ℕ) (u : List Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    if u.getD (2 * i) false then [true, !(u.getD (2 * i + 1) false)] else [false, false]

private def nonzeroIndices (n : ℕ) (u : List Bool) : List ℕ :=
  (List.range n).filter fun i => u.getD (2 * i) false

private def leadSignBits (n : ℕ) (u : List Bool) : Bool :=
  let idxs := nonzeroIndices n u
  if decide (idxs.length = 0) then true else u.getD (2 * idxs.headD 0 + 1) false

private def posRepBits (n : ℕ) (u : List Bool) : List Bool :=
  if leadSignBits n u then normSignBits n u else flipSignBits n u

private lemma normSignBits_eq_encode (n : ℕ) (u : List Bool) :
    normSignBits n u = encodeSignVec n (decodeSignVec n u) := by
  rw [normSignBits, encodeSignVec]
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [hi, ↓reduceDIte, decodeSignVec]
  split_ifs <;> rfl

private lemma normSignBits_encodeSignVec (n : ℕ) (x : Fin n → Option Bool) :
    normSignBits n (encodeSignVec n x) = encodeSignVec n x := by
  rw [normSignBits_eq_encode, decodeSignVec_encodeSignVec]

private lemma flipSignBits_encodeSignVec (n : ℕ) (x : Fin n → Option Bool) :
    flipSignBits n (encodeSignVec n x) = encodeSignVec n (fun i => (x i).map (!·)) := by
  conv_lhs => rw [flipSignBits]
  conv_rhs => rw [encodeSignVec]
  refine List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  obtain ⟨h0, h1⟩ := getD_encodeSignVec n x i hi
  simp only [hi, ↓reduceDIte]
  rw [h0, h1]
  cases x ⟨i, hi⟩ <;> rfl

private lemma nonzeroIndices_normSignBits (n : ℕ) (u : List Bool) :
    nonzeroIndices n (normSignBits n u) = nonzeroIndices n u := by
  rw [normSignBits_eq_encode]
  refine List.filter_congr fun i hi => ?_
  rw [List.mem_range] at hi
  obtain ⟨h0, _⟩ := getD_encodeSignVec n (decodeSignVec n u) i hi
  simp only [h0, decodeSignVec]
  cases u.getD (2 * i) false <;> rfl

private lemma leadSignBits_normSignBits (n : ℕ) (u : List Bool) :
    leadSignBits n (normSignBits n u) = leadSignBits n u := by
  simp only [leadSignBits, nonzeroIndices_normSignBits]
  cases h : decide ((nonzeroIndices n u).length = 0) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : nonzeroIndices n u ≠ [] := by
      intro hemp
      simp [hemp] at h
    have hmem : (nonzeroIndices n u).headD 0 ∈ nonzeroIndices n u := by
      cases hl : nonzeroIndices n u with
      | nil => contradiction
      | cons a t => simp
    simp only [nonzeroIndices, List.mem_filter, List.mem_range] at hmem
    rw [normSignBits_eq_encode]
    obtain ⟨_, h1⟩ := getD_encodeSignVec n (decodeSignVec n u) _ hmem.1
    dsimp only [nonzeroIndices] at h1 ⊢
    rw [h1]
    simp only [decodeSignVec, hmem.2, ↓reduceIte, Option.getD_some]

private lemma posRepBits_normSignBits (n : ℕ) (u : List Bool) :
    posRepBits n (normSignBits n u) = posRepBits n u := by
  have hnorm : normSignBits n (normSignBits n u) = normSignBits n u := by
    rw [normSignBits_eq_encode, normSignBits_eq_encode, decodeSignVec_encodeSignVec]
  have hflip : flipSignBits n (normSignBits n u) = flipSignBits n u := by
    rw [normSignBits_eq_encode, flipSignBits_encodeSignVec, flipSignBits, encodeSignVec]
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [hi, ↓reduceDIte, decodeSignVec]
    cases u.getD (2 * i) false <;> rfl
  simp only [posRepBits, leadSignBits_normSignBits, hnorm, hflip]

private lemma posRepBits_neg_encodeSignVec {n : ℕ} {x : Fin n → Option Bool}
    (hx : x ≠ fun _ => none) :
    posRepBits n (encodeSignVec n (fun i => (x i).map (!·))) =
      posRepBits n (encodeSignVec n x) ∧
      leadSignBits n (encodeSignVec n (fun i => (x i).map (!·))) =
        !(leadSignBits n (encodeSignVec n x)) := by
  let nx : Fin n → Option Bool := fun i => (x i).map (!·)
  have hfilt : nonzeroIndices n (encodeSignVec n nx) = nonzeroIndices n (encodeSignVec n x) := by
    refine List.filter_congr fun i hi => ?_
    rw [List.mem_range] at hi
    obtain ⟨h0, _⟩ := getD_encodeSignVec n x i hi
    obtain ⟨h0n, _⟩ := getD_encodeSignVec n nx i hi
    simp only [h0, h0n, nx, Option.isSome_map]
  have hne_idx : nonzeroIndices n (encodeSignVec n x) ≠ [] := by
    have hex : ∃ i : Fin n, x i ≠ none := by
      by_contra hnone
      push Not at hnone
      exact hx (funext hnone)
    obtain ⟨i, hi⟩ := hex
    have hmem : i.val ∈ nonzeroIndices n (encodeSignVec n x) := by
      simp only [nonzeroIndices, List.mem_filter, List.mem_range, i.isLt, true_and]
      obtain ⟨h0, _⟩ := getD_encodeSignVec n x i.val i.isLt
      rw [h0]
      cases hxi : x i <;> simp_all
    exact List.ne_nil_of_mem hmem
  have hhead_mem : (nonzeroIndices n (encodeSignVec n x)).headD 0 ∈
      nonzeroIndices n (encodeSignVec n x) := by
    cases hl : nonzeroIndices n (encodeSignVec n x) with
    | nil => contradiction
    | cons a t => simp
  have hmem' := hhead_mem
  simp only [nonzeroIndices, List.mem_filter, List.mem_range] at hmem'
  set i0 := (nonzeroIndices n (encodeSignVec n x)).headD 0
  obtain ⟨h0x, h1x⟩ := getD_encodeSignVec n x i0 hmem'.1
  obtain ⟨h0nx, h1nx⟩ := getD_encodeSignVec n nx i0 hmem'.1
  have his : (x ⟨i0, hmem'.1⟩).isSome = true := by
    rw [← h0x]
    exact hmem'.2
  have hlen0 : decide ((nonzeroIndices n (encodeSignVec n x)).length = 0) = false := by
    simp [List.length_eq_zero_iff, hne_idx]
  have hlead : leadSignBits n (encodeSignVec n nx) = !(leadSignBits n (encodeSignVec n x)) := by
    simp only [leadSignBits, hfilt, hlen0, Bool.false_eq_true, ↓reduceIte]
    change (encodeSignVec n nx).getD (2 * i0 + 1) false =
      !((encodeSignVec n x).getD (2 * i0 + 1) false)
    rw [h1x, h1nx]
    cases hx0 : x ⟨i0, hmem'.1⟩ with
    | none => simp [hx0] at his
    | some b => simp [nx, hx0]
  refine ⟨?_, hlead⟩
  rw [posRepBits, hlead]
  have hnn : (fun i => ((nx i).map (!·))) = x := by
    funext i
    dsimp only [nx]
    cases x i <;> simp
  cases hls : leadSignBits n (encodeSignVec n x)
  · simp [posRepBits, hls, normSignBits_encodeSignVec, flipSignBits_encodeSignVec]
  · change flipSignBits n (encodeSignVec n nx) = posRepBits n (encodeSignVec n x)
    rw [flipSignBits_encodeSignVec, hnn]
    simp [posRepBits, hls, normSignBits_encodeSignVec]

private def chunkBits (n : ℕ) : ℕ := n.size

private lemma chunkBits_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => chunkBits (n a)) enc encUnary :=
  ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hn)

private lemma lt_two_pow_chunkBits (n : ℕ) : n < 2 ^ chunkBits n :=
  Nat.lt_size_self n

private def labelMagRaw (inst : OctahedralTuckerInstance) (u : List Bool) : ℕ :=
  1 + binaryValue (evalCircuitOutputs inst.circuit (posRepBits (inst.dim + 2) u)).tail %
    (inst.dim + 1)

/-- Bounded natural-number label magnitude in `{1, …, inst.dim + 1}` computable in `encUnary`. -/
private def labelMagUnary (inst : OctahedralTuckerInstance) (u : List Bool) : ℕ :=
  min (inst.dim + 1) (labelMagRaw inst u)

private lemma labelMagRaw_le (inst : OctahedralTuckerInstance) (u : List Bool) :
    labelMagRaw inst u ≤ inst.dim + 1 := by
  have hmod :
      binaryValue (evalCircuitOutputs inst.circuit (posRepBits (inst.dim + 2) u)).tail %
        (inst.dim + 1) < inst.dim + 1 :=
    Nat.mod_lt _ (Nat.succ_pos _)
  unfold labelMagRaw
  omega

private lemma labelMagUnary_eq (inst : OctahedralTuckerInstance) (u : List Bool) :
    labelMagUnary inst u = labelMagRaw inst u :=
  Nat.min_eq_right (labelMagRaw_le inst u)

private lemma labelMagUnary_pos (inst : OctahedralTuckerInstance) (u : List Bool) :
    0 < labelMagUnary inst u := by
  rw [labelMagUnary_eq]
  unfold labelMagRaw
  omega

private lemma labelMagUnary_le (inst : OctahedralTuckerInstance) (u : List Bool) :
    labelMagUnary inst u ≤ inst.dim + 1 := by
  rw [labelMagUnary_eq]
  exact labelMagRaw_le inst u

private def labelSignBits (inst : OctahedralTuckerInstance) (u : List Bool) : Bool :=
  leadSignBits (inst.dim + 2) u ==
    (evalCircuitOutputs inst.circuit (posRepBits (inst.dim + 2) u)).headD true

private lemma labelSignBits_normSignBits (inst : OctahedralTuckerInstance) (u : List Bool) :
    labelSignBits inst (normSignBits (inst.dim + 2) u) = labelSignBits inst u := by
  simp only [labelSignBits, leadSignBits_normSignBits, posRepBits_normSignBits]

/-- Canonical unconditional antipodal, zero-free, `(dim + 1)`-bounded labeling induced by
`inst.circuit`: bit `0` of `evalCircuitOutputs` (defaulting to `true` when empty) controls the sign
on positive representatives while the remaining bits `.tail` control the magnitude in
`{1, …, inst.dim + 1}`. -/
def OctahedralTuckerInstance.label (inst : OctahedralTuckerInstance)
    (x : Fin (inst.dim + 2) → Option Bool) : ℤ :=
  let u := encodeSignVec (inst.dim + 2) x
  let m : ℤ := labelMagUnary inst u
  if labelSignBits inst u then m else -m

/-- Explicit evaluation formula for `OctahedralTuckerInstance.label` via the positive
representative circuit input. -/
theorem OctahedralTuckerInstance.label_eq (inst : OctahedralTuckerInstance)
    (x : Fin (inst.dim + 2) → Option Bool) :
    inst.label x =
      let u := encodeSignVec (inst.dim + 2) x
      let idxs := (List.range (inst.dim + 2)).filter fun i => u.getD (2 * i) false
      let lead := if decide (idxs.length = 0) then true else u.getD (2 * idxs.headD 0 + 1) false
      let rep := if lead then u else encodeSignVec (inst.dim + 2) fun i => (x i).map (!·)
      let out := evalCircuitOutputs inst.circuit rep
      let mag : ℤ := ((1 + binaryValue out.tail % (inst.dim + 1) : ℕ) : ℤ)
      if lead == out.headD true then mag else -mag := by
  simp only [OctahedralTuckerInstance.label, labelMagUnary_eq, labelMagRaw, labelSignBits,
    posRepBits, leadSignBits, nonzeroIndices, normSignBits_encodeSignVec,
    flipSignBits_encodeSignVec]
  rfl

/-- `OctahedralTuckerInstance.label` is unconditionally antipodal on all nonzero sign vectors. -/
theorem OctahedralTuckerInstance.label_antipodal (inst : OctahedralTuckerInstance)
    {x : Fin (inst.dim + 2) → Option Bool} (hx : x ≠ fun _ => none) :
    inst.label (fun i => (x i).map (!·)) = -inst.label x := by
  obtain ⟨hpos, hlead⟩ := posRepBits_neg_encodeSignVec hx
  have hmag : labelMagUnary inst (encodeSignVec (inst.dim + 2) (fun i => (x i).map (!·))) =
      labelMagUnary inst (encodeSignVec (inst.dim + 2) x) := by
    simp only [labelMagUnary, labelMagRaw, hpos]
  have hsgn : labelSignBits inst (encodeSignVec (inst.dim + 2) (fun i => (x i).map (!·))) =
      !(labelSignBits inst (encodeSignVec (inst.dim + 2) x)) := by
    simp only [labelSignBits, hpos, hlead]
    cases leadSignBits (inst.dim + 2) (encodeSignVec (inst.dim + 2) x) <;>
      cases (evalCircuitOutputs inst.circuit
        (posRepBits (inst.dim + 2) (encodeSignVec (inst.dim + 2) x))).headD true <;> rfl
  simp only [OctahedralTuckerInstance.label, hmag, hsgn]
  cases labelSignBits inst (encodeSignVec (inst.dim + 2) x) <;> simp

/-- `OctahedralTuckerInstance.label` never takes the value `0`. -/
theorem OctahedralTuckerInstance.label_ne_zero (inst : OctahedralTuckerInstance)
    (x : Fin (inst.dim + 2) → Option Bool) : inst.label x ≠ 0 := by
  have hm := labelMagUnary_pos inst (encodeSignVec (inst.dim + 2) x)
  simp only [OctahedralTuckerInstance.label]
  split_ifs <;> omega

/-- `OctahedralTuckerInstance.label` has magnitude at most `inst.dim + 1`. -/
theorem OctahedralTuckerInstance.label_natAbs_le (inst : OctahedralTuckerInstance)
    (x : Fin (inst.dim + 2) → Option Bool) : (inst.label x).natAbs ≤ inst.dim + 1 := by
  have hm := labelMagUnary_le inst (encodeSignVec (inst.dim + 2) x)
  simp only [OctahedralTuckerInstance.label]
  split_ifs <;> simp [hm]

/-- The **octahedral Tucker search problem**: given `inst`, find `4 * (inst.dim + 2)` bits
encoding nonzero `x, y : Fin (inst.dim + 2) → Option Bool` with `x ≼ y` and
`inst.label x + inst.label y = 0`. -/
def OctahedralTucker (inst : OctahedralTuckerInstance) (w : List Bool) : Prop :=
  let n := inst.dim + 2
  let x := decodeSignVec n (w.take (2 * n))
  let y := decodeSignVec n (w.drop (2 * n))
  w.length = 4 * n ∧ x ≠ (fun _ => none) ∧ y ≠ (fun _ => none) ∧
    (∀ i, x i ≠ none → x i = y i) ∧ inst.label x + inst.label y = 0

/-- Equivalence expanding `OctahedralTucker inst w` into decoded sign-vector conditions. -/
theorem OctahedralTucker_iff (inst : OctahedralTuckerInstance) (w : List Bool) :
    OctahedralTucker inst w ↔
      let n := inst.dim + 2
      let x := decodeSignVec n (w.take (2 * n))
      let y := decodeSignVec n (w.drop (2 * n))
      w.length = 4 * n ∧ x ≠ (fun _ => none) ∧ y ≠ (fun _ => none) ∧
        (∀ i, x i ≠ none → x i = y i) ∧ inst.label x + inst.label y = 0 :=
  Iff.rfl

private lemma OctahedralTucker_encodeSignVec_append {inst : OctahedralTuckerInstance}
    {x y : Fin (inst.dim + 2) → Option Bool}
    (hx : x ≠ fun _ => none) (hy : y ≠ fun _ => none)
    (hsub : ∀ i, x i ≠ none → x i = y i) (hsum : inst.label x + inst.label y = 0) :
    OctahedralTucker inst
      (encodeSignVec (inst.dim + 2) x ++ encodeSignVec (inst.dim + 2) y) := by
  have hlen1 : (encodeSignVec (inst.dim + 2) x).length = 2 * (inst.dim + 2) :=
    length_encodeSignVec _ x
  have hlen2 : (encodeSignVec (inst.dim + 2) y).length = 2 * (inst.dim + 2) :=
    length_encodeSignVec _ y
  simp only [OctahedralTucker]
  rw [List.length_append, hlen1, hlen2, List.take_left' hlen1, List.drop_left' hlen1,
    decodeSignVec_encodeSignVec, decodeSignVec_encodeSignVec]
  exact ⟨by omega, hx, hy, hsub, hsum⟩

/-- **`OctahedralTucker` is total** ([FreundTodd1981]; [Matousek2004, Lemma 1]), directly from
`Cslib.Combinatorics.octahedral_tucker`. -/
theorem OctahedralTucker_isTotalSearch : IsTotalSearch OctahedralTucker := by
  intro inst
  obtain ⟨x, y, hx, hy, hsub, hsum⟩ :=
    Cslib.Combinatorics.octahedral_tucker (Nat.lt_succ_self (inst.dim + 1)) inst.label
      (fun _ hx => inst.label_antipodal hx) (fun x _ => inst.label_natAbs_le x)
  exact ⟨encodeSignVec (inst.dim + 2) x ++ encodeSignVec (inst.dim + 2) y,
    OctahedralTucker_encodeSignVec_append hx hy hsub hsum⟩

/-! ### Rank characterization and `{0, 1, 2}` alternating-ridge cardinality law -/

private def altSign (startPos : Bool) (r : ℕ) : Bool :=
  if r % 2 = 0 then startPos else !startPos

private lemma altSign_succ (startPos : Bool) (r : ℕ) :
    altSign startPos (r + 1) = !(altSign startPos r) := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [Nat.add_mod, h]

private lemma card_filter_lt_fin {k : ℕ} (a : Fin k) :
    (Finset.univ.filter fun b : Fin k => b < a).card = a.val := by
  rw [← Fintype.card_fin a.val, ← Finset.card_univ]
  refine Finset.card_bij
      (fun (b : Fin k) (hb : b ∈ Finset.univ.filter fun x : Fin k => x < a) =>
        (⟨b.val, (Finset.mem_filter.1 hb).2⟩ : Fin a.val))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val a.val) h))
      fun c _ => ⟨⟨c.val, c.isLt.trans a.isLt⟩, ?_, Fin.ext rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  exact c.isLt

private lemma card_filter_lt_of_orderIso {k : ℕ} {f : Fin k → ℕ}
    (_hf : Function.Injective f) (e : Fin k ≃ Fin k)
    (he : ∀ a b : Fin k, a < b → f (e a) < f (e b)) (a : Fin k) :
    (Finset.univ.filter fun j : Fin k => f j < f (e a)).card = a.val := by
  trans (Finset.univ.filter fun b : Fin k => b < a).card
  · refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with h | h
      · have heq : e a = j := by rw [Fin.ext h, e.apply_symm_apply]
        rw [heq] at hj
        exact Nat.lt_irrefl _ hj
      · have hlt := he a (e.symm j) h
        rw [e.apply_symm_apply] at hlt
        exact Nat.lt_asymm hj hlt
    · intro j₁ _ j₂ _ h
      exact e.symm.injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨e b, he b a hb, e.symm_apply_apply b⟩
  · exact card_filter_lt_fin a

private lemma isAltSeq_iff_rank {k : ℕ} (startPos : Bool) {g : Fin k → ℤ}
    (hg : ∀ i, g i ≠ 0) :
    IsAltSeq startPos g ↔
      (∀ i j : Fin k, i ≠ j → (g i).natAbs ≠ (g j).natAbs) ∧
      ∀ i : Fin k, decide (0 < g i) =
        altSign startPos
          (Finset.univ.filter fun j : Fin k => (g j).natAbs < (g i).natAbs).card := by
  rw [isAltSeq_iff]
  constructor
  · rintro ⟨_, e, hmono, hsgn⟩
    have hinj_ne : ∀ i j : Fin k, i ≠ j → (g i).natAbs ≠ (g j).natAbs := by
      intro i j hij heq
      have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · have hlt := hmono _ _ h
        simp only [e.apply_symm_apply] at hlt
        exact Nat.ne_of_lt hlt heq
      · have hlt := hmono _ _ h
        simp only [e.apply_symm_apply] at hlt
        exact Nat.ne_of_lt hlt heq.symm
    have hinj : Function.Injective (fun j : Fin k => (g j).natAbs) := fun a b hab =>
      by_contra fun hne => hinj_ne a b hne hab
    refine ⟨hinj_ne, fun i => ?_⟩
    have hcard := card_filter_lt_of_orderIso hinj e hmono (e.symm i)
    simp only [e.apply_symm_apply] at hcard
    rw [hcard]
    simpa [altSign] using hsgn (e.symm i)
  · rintro ⟨hinj_ne, hrank⟩
    have hinj : Function.Injective (fun j : Fin k => (g j).natAbs) := fun a b hab =>
      by_contra fun hne => hinj_ne a b hne hab
    let e : Fin k ≃ Fin k := Tuple.sort fun j => (g j).natAbs
    have he : ∀ a b : Fin k, a < b → (g (e a)).natAbs < (g (e b)).natAbs :=
      (Tuple.monotone_sort fun j => (g j).natAbs).strictMono_of_injective (hinj.comp e.injective)
    refine ⟨hg, e, he, fun a => ?_⟩
    have hcard := card_filter_lt_of_orderIso hinj e he a
    have hr := hrank (e a)
    rw [hcard] at hr
    simpa [altSign] using hr

private lemma succAbove_altSign_subset_min_pair {k : ℕ} (b : Fin (k + 1) → Bool)
    (hne : (Finset.univ.filter fun t : Fin (k + 1) => b t ≠ altSign true t.val).Nonempty) :
    let mism := Finset.univ.filter fun t : Fin (k + 1) => b t ≠ altSign true t.val
    let m := mism.min' hne
    let mPred : Fin (k + 1) := ⟨m.val - 1, by omega⟩
    (Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val) ⊆ {m, mPred} := by
  intro mism m mPred t ht
  have hm_ne : b m ≠ altSign true m.val := (Finset.mem_filter.1 (Finset.min'_mem mism hne)).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at ht ⊢
  by_contra hnot
  push Not at hnot
  rcases lt_or_gt_of_ne hnot.1 with htm | hmt
  · have ht1 : t.val + 1 < m.val := by
      have hne2 : t.val ≠ mPred.val := fun heq => hnot.2 (Fin.ext heq)
      have hm_eq : mPred.val = m.val - 1 := rfl
      omega
    have hsucc : t.succAbove ⟨t.val, by omega⟩ = ⟨t.val + 1, by omega⟩ := by
      rw [Fin.succAbove]
      split_ifs with h
      · exact absurd h (Nat.lt_irrefl _)
      · rfl
    have heq1 := ht ⟨t.val, by omega⟩
    rw [hsucc] at heq1
    have hnot_mem : (⟨t.val + 1, by omega⟩ : Fin (k + 1)) ∉ mism := fun h =>
      Nat.not_lt.2 (Finset.min'_le mism _ h) (by dsimp; omega)
    have hb_succ : b ⟨t.val + 1, by omega⟩ = altSign true (t.val + 1) := by
      by_contra hne_b
      exact hnot_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne_b⟩)
    rw [hb_succ, altSign_succ] at heq1
    cases altSign true t.val <;> simp at heq1
  · have hmk : m.val < k := lt_of_lt_of_le hmt (Nat.le_of_lt_succ t.isLt)
    have hsucc : t.succAbove ⟨m.val, hmk⟩ = m := by
      rw [Fin.succAbove]
      split_ifs with h
      · exact Fin.ext rfl
      · exact absurd hmt h
    have heq1 := ht ⟨m.val, hmk⟩
    rw [hsucc] at heq1
    exact hm_ne heq1

private lemma succAbove_altSign_eq_last_of_all {k : ℕ} (b : Fin (k + 1) → Bool)
    (hall : ∀ t : Fin (k + 1), b t = altSign true t.val) :
    (Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val) = {Fin.last k} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro ht
    by_contra hne
    have hlt : t.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) (Fin.val_ne_of_ne hne)
    have hsucc : t.succAbove ⟨t.val, hlt⟩ = ⟨t.val + 1, by omega⟩ := by
      rw [Fin.succAbove]
      split_ifs with h
      · exact absurd h (Nat.lt_irrefl _)
      · rfl
    have heq1 := ht ⟨t.val, hlt⟩
    rw [hsucc, hall ⟨t.val + 1, by omega⟩, altSign_succ] at heq1
    cases altSign true t.val <;> simp at heq1
  · rintro rfl j
    rw [Fin.succAbove_last, hall j.castSucc]
    rfl

private lemma card_succAbove_altBool_le_two {k : ℕ} (b : Fin (k + 1) → Bool) :
    (Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val).card ≤ 2 := by
  classical
  let mism : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun t => b t ≠ altSign true t.val
  by_cases hemp : mism = ∅
  · have hall : ∀ t : Fin (k + 1), b t = altSign true t.val := by
      intro t
      by_contra hne
      have hmem : t ∈ mism := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    rw [succAbove_altSign_eq_last_of_all b hall, Finset.card_singleton]
    omega
  · exact (Finset.card_le_card
      (succAbove_altSign_subset_min_pair b (Finset.ne_empty_iff_nonempty.1 hemp))).trans
      Finset.card_le_two

private lemma card_filter_natAbs_lt_succAbove {m : ℕ} {g : Fin (m + 1) → ℤ}
    {e : Fin (m + 1) ≃ Fin (m + 1)}
    (he : ∀ a b : Fin (m + 1), a < b → (g (e a)).natAbs < (g (e b)).natAbs)
    (r : Fin (m + 1)) (q j : Fin m)
    (hq : r.succAbove q = e ((e.symm r).succAbove j)) :
    (Finset.univ.filter fun q' : Fin m =>
      (g (r.succAbove q')).natAbs < (g (r.succAbove q)).natAbs).card = j.val := by
  classical
  set t := e.symm r
  have hne_t (q' : Fin m) : e.symm (r.succAbove q') ≠ t :=
    fun heq => r.succAbove_ne q' (e.symm.injective heq)
  let f : Fin m → Fin m := fun q' => (Fin.exists_succAbove_eq (hne_t q')).choose
  have hf_spec (q' : Fin m) : t.succAbove (f q') = e.symm (r.succAbove q') :=
    (Fin.exists_succAbove_eq (hne_t q')).choose_spec
  rw [hq]
  trans (Finset.univ.filter fun j' : Fin m => j' < j).card
  · refine Finset.card_bij (fun q' _ => f q') ?_ ?_ ?_
    · intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hEq | hlt
      · have hspec := hf_spec q'
        rw [← Fin.ext hEq] at hspec
        have hreq : r.succAbove q' = e (t.succAbove j) := by rw [hspec, e.apply_symm_apply]
        rw [hreq] at hq'
        exact Nat.lt_irrefl _ hq'
      · have hmono := he (t.succAbove j) (t.succAbove (f q')) (Fin.strictMono_succAbove t hlt)
        rw [hf_spec q', e.apply_symm_apply] at hmono
        exact Nat.lt_asymm hq' hmono
    · intro q₁ _ q₂ _ heq
      have : t.succAbove (f q₁) = t.succAbove (f q₂) := congrArg t.succAbove heq
      rw [hf_spec q₁, hf_spec q₂] at this
      exact Fin.succAbove_right_injective (e.symm.injective this)
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have hne_r : e (t.succAbove j') ≠ r := fun heq =>
        t.succAbove_ne j' (by rw [← e.symm_apply_apply (t.succAbove j'), heq])
      obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq hne_r
      refine ⟨q', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq']
        exact he _ _ (Fin.strictMono_succAbove t hj')
      · have hj'_eq := hf_spec q'
        rw [hq', e.symm_apply_apply] at hj'_eq
        exact Fin.succAbove_right_injective hj'_eq
  · exact card_filter_lt_fin j

private lemma strictMono_sort_natAbs {k : ℕ} {g : Fin k → ℤ}
    (hinj : Function.Injective (fun i : Fin k => (g i).natAbs)) :
    let e : Fin k ≃ Fin k := Tuple.sort fun i => (g i).natAbs
    ∀ a b : Fin k, a < b → (g (e a)).natAbs < (g (e b)).natAbs :=
  (Tuple.monotone_sort fun i => (g i).natAbs).strictMono_of_injective
    (hinj.comp (Tuple.sort fun i => (g i).natAbs).injective)

private lemma card_succAbove_IsAltSeq_le_two {m : ℕ} (g : Fin (m + 1) → ℤ)
    [DecidablePred fun r : Fin (m + 1) => IsAltSeq true (g ∘ r.succAbove)] :
    (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (g ∘ r.succAbove)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (g ∘ r.succAbove)
  change S.card ≤ 2
  by_cases hg : ∀ r : Fin (m + 1), g r ≠ 0
  swap
  · push Not at hg
    obtain ⟨r₀, hr₀⟩ := hg
    have hsub : S ⊆ {r₀} := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_singleton]
      by_contra hne
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have hnz := ((isAltSeq_iff true _).1 hr).1 q
      simp only [Function.comp_apply, hq, hr₀] at hnz
      exact hnz rfl
    exact (Finset.card_le_card hsub).trans (by simp)
  by_contra hgt
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.1 (Nat.lt_of_not_ge hgt)
  have hinj : Function.Injective (fun i : Fin (m + 1) => (g i).natAbs) := by
    intro i j hij
    by_contra hne
    have hex : ∃ r ∈ ({r₁, r₂, r₃} : Finset (Fin (m + 1))), r ≠ i ∧ r ≠ j := by
      by_cases h1 : r₁ ≠ i ∧ r₁ ≠ j
      · exact ⟨r₁, by simp, h1⟩
      · by_cases h2 : r₂ ≠ i ∧ r₂ ≠ j
        · exact ⟨r₂, by simp, h2⟩
        · exact ⟨r₃, by simp, by by_contra h3'; omega⟩
    obtain ⟨r, hr_in, hri, hrj⟩ := hex
    have hrS : r ∈ S := by
      rcases Finset.mem_insert.1 hr_in with rfl | hr_in
      · exact hr₁
      · rcases Finset.mem_insert.1 hr_in with rfl | hr_in
        · exact hr₂
        · rcases Finset.mem_singleton.1 hr_in with rfl
          exact hr₃
    have halt := (Finset.mem_filter.1 hrS).2
    rcases Fin.exists_succAbove_eq hri.symm with ⟨i', hi'⟩
    rcases Fin.exists_succAbove_eq hrj.symm with ⟨j', hj'⟩
    have hne' : i' ≠ j' := fun heq => hne (by rw [← hi', ← hj', heq])
    have halt' := (isAltSeq_iff_rank true fun q => hg (r.succAbove q)).1 halt
    have := halt'.1 i' j' hne'
    simp only [hi', hj'] at this
    exact this hij
  let e : Fin (m + 1) ≃ Fin (m + 1) := Tuple.sort fun j => (g j).natAbs
  have he := strictMono_sort_natAbs hinj
  let b : Fin (m + 1) → Bool := fun t => decide (0 < g (e t))
  let T := Finset.univ.filter fun t : Fin (m + 1) =>
    ∀ j : Fin m, b (t.succAbove j) = altSign true j.val
  have hS_le : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun r => e.symm r) ?_ fun _ _ _ _ h => e.symm.injective h
    intro r hr
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have halt := (isAltSeq_iff_rank true fun q => hg (r.succAbove q)).1 hr |>.2
    intro j
    set t := e.symm r
    have hne_rt : e (t.succAbove j) ≠ r := fun heq =>
      t.succAbove_ne j (by rw [← e.symm_apply_apply (t.succAbove j), heq])
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne_rt
    have hrank := halt q
    rw [card_filter_natAbs_lt_succAbove he r q j hq] at hrank
    simpa [b, hq] using hrank
  exact hgt (hS_le.trans (card_succAbove_altBool_le_two b))

private lemma card_mod_two_eq_zero_of_subset_pair_iff {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (hab : a ≠ b) (hsub : S ⊆ {a, b}) (hiff : a ∈ S ↔ b ∈ S) :
    S.card % 2 = 0 := by
  by_cases ha : a ∈ S
  · have hSeq : S = {a, b} := Finset.Subset.antisymm hsub fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.1 hx]
        exact hiff.1 ha
    rw [hSeq, Finset.card_pair hab]
  · have hSeq : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases Finset.mem_insert.1 (hsub hx) with rfl | hx'
      · exact ha hx
      · rw [Finset.mem_singleton.1 hx'] at hx
        exact ha (hiff.2 hx)
    rw [hSeq, Finset.card_empty]

private lemma card_succAbove_altSign_mod_two_of_min_zero {k : ℕ} (b : Fin (k + 1) → Bool)
    (hb0 : b 0 = false) :
    (Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val).card % 2 =
      (if ∀ t : Fin (k + 1), b t = altSign false t.val then 1 else 0) % 2 := by
  classical
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val
  change S.card % 2 = _
  have hsub : S ⊆ {0} := by
    intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_singleton]
    by_contra hne0
    have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h => hne0 (Fin.ext h)
    cases k with
    | zero => omega
    | succ k' =>
      have h0 := ht 0
      have hs0 : t.succAbove (0 : Fin (k' + 1)) = 0 := by
        rw [Fin.succAbove]
        split_ifs with h
        · rfl
        · exact absurd hpos h
      rw [hs0, hb0] at h0
      simp only [Fin.val_zero, altSign, Nat.zero_mod, ↓reduceIte, Bool.false_eq_true] at h0
  have h0_iff : (0 : Fin (k + 1)) ∈ S ↔ ∀ t : Fin (k + 1), b t = altSign false t.val := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h0 t
      refine Fin.cases ?_ (fun j => ?_) t
      · simp only [hb0, Fin.val_zero, altSign, Nat.zero_mod, ↓reduceIte]
      · have hj := h0 j
        rw [Fin.succAbove_zero] at hj
        rw [hj, Fin.val_succ, altSign_succ]
        simp only [altSign]
        split_ifs <;> rfl
    · intro hf j
      rw [Fin.succAbove_zero, hf j.succ, Fin.val_succ, altSign_succ]
      simp only [altSign]
      split_ifs <;> rfl
  by_cases hf : ∀ t : Fin (k + 1), b t = altSign false t.val
  · have hSeq : S = {0} := Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.2 (h0_iff.2 hf))
    rw [hSeq, Finset.card_singleton]
    split_ifs
    rfl
  · have hSeq : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun t ht =>
      hf (h0_iff.1 ((Finset.mem_singleton.1 (hsub ht)) ▸ ht))
    rw [hSeq, Finset.card_empty]
    simp only [hf, ↓reduceIte]

private lemma card_succAbove_altSign_mod_two {k : ℕ} (b : Fin (k + 1) → Bool) :
    (Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val).card % 2 =
      ((if ∀ t : Fin (k + 1), b t = altSign true t.val then 1 else 0) +
        (if ∀ t : Fin (k + 1), b t = altSign false t.val then 1 else 0)) % 2 := by
  classical
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun t : Fin (k + 1) =>
      ∀ j : Fin k, b (t.succAbove j) = altSign true j.val
  let mism : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun t => b t ≠ altSign true t.val
  change S.card % 2 = _
  by_cases hemp : mism = ∅
  · have hall : ∀ t : Fin (k + 1), b t = altSign true t.val := by
      intro t
      by_contra hne
      have hmem : t ∈ mism := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    have hnotF : ¬ ∀ t : Fin (k + 1), b t = altSign false t.val := fun hf => by
      have h0t := hall 0
      have h0f := hf 0
      simp only [Fin.val_zero, altSign, Nat.zero_mod, ↓reduceIte] at h0t h0f
      rw [h0t] at h0f
      cases h0f
    dsimp only [S]
    rw [succAbove_altSign_eq_last_of_all b hall, Finset.card_singleton]
    simp only [hnotF, ↓reduceIte]
    split_ifs
    rfl
  · have hne : mism.Nonempty := Finset.ne_empty_iff_nonempty.1 hemp
    let m := mism.min' hne
    have hm_ne : b m ≠ altSign true m.val := (Finset.mem_filter.1 (Finset.min'_mem mism hne)).2
    have hnotT : ¬ ∀ t : Fin (k + 1), b t = altSign true t.val := fun h => hm_ne (h m)
    by_cases hm0 : m.val = 0
    · have hb0 : b 0 = false := by
        rw [show m = 0 from Fin.ext hm0] at hm_ne
        simp only [Fin.val_zero, altSign, Nat.zero_mod, ↓reduceIte] at hm_ne
        exact Bool.eq_false_iff.2 hm_ne
      simp only [hnotT, ↓reduceIte, zero_add]
      exact card_succAbove_altSign_mod_two_of_min_zero b hb0
    · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
      have hb0 : b 0 = true := by
        have h0_not : (0 : Fin (k + 1)) ∉ mism := fun h =>
          Nat.not_lt.2 (Finset.min'_le mism _ h) hm_pos
        by_contra hne0
        exact h0_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa only [Fin.val_zero, altSign, Nat.zero_mod, ↓reduceIte] using hne0⟩)
      have hnotF : ¬ ∀ t : Fin (k + 1), b t = altSign false t.val := fun hf => by
        have h0f := hf 0
        rw [hb0] at h0f
        simp only [Fin.val_zero, altSign, Nat.zero_mod, ↓reduceIte, Bool.true_eq_false] at h0f
      let mPred : Fin (k + 1) := ⟨m.val - 1, by omega⟩
      have hne_mp : m ≠ mPred := fun h => by
        have := congrArg Fin.val h
        dsimp only [mPred] at this
        omega
      have hbm_eq : ∀ j : Fin k, b (m.succAbove j) = b (mPred.succAbove j) := by
        intro j
        by_cases hlt : j.val < m.val - 1
        · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
            Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, mPred]; omega)]
        · by_cases heq : j.val = m.val - 1
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, mPred]; omega),
              show j.castSucc = mPred from Fin.ext heq,
              show j.succ = m from Fin.ext (by simp; omega)]
            have hmp_not : mPred ∉ mism := fun h =>
              Nat.not_lt.2 (Finset.min'_le mism _ h) (by dsimp [mPred]; omega)
            have hbmp : b mPred = altSign true mPred.val := by
              by_contra hne_b
              exact hmp_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne_b⟩)
            have hbm : b m = altSign true mPred.val := by
              have hms : altSign true m.val = !(altSign true mPred.val) := by
                rw [show m.val = mPred.val + 1 by dsimp [mPred]; omega, altSign_succ]
              rw [hms] at hm_ne
              cases hbv : b m <;> cases hav : altSign true mPred.val <;> simp_all
            rw [hbmp, hbm]
          · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
              Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, mPred]; omega)]
      simp only [hnotT, hnotF, ↓reduceIte, add_zero, Nat.zero_mod]
      exact card_mod_two_eq_zero_of_subset_pair_iff hne_mp
        (succAbove_altSign_subset_min_pair b hne)
        (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h j => by rw [← hbm_eq j]; exact h j,
            fun h j => by rw [hbm_eq j]; exact h j⟩)

private lemma card_succAbove_IsAltSeq_mod_two_of_not_inj {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hnocomp : ∀ i j, f i + f j ≠ 0)
    (hinj : ¬ Function.Injective (fun i : Fin (m + 1) => (f i).natAbs)) :
    letI := Classical.decPred fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)
    (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)).card % 2 = 0 := by
  classical
  have hne : ∀ i, f i ≠ 0 := fun i h => hnocomp i i (by simp [h])
  have hex : ∃ u v : Fin (m + 1), u ≠ v ∧ (f u).natAbs = (f v).natAbs := by
    by_contra h
    push Not at h
    exact hinj fun u v huv => by_contra fun hne_uv => h u v hne_uv huv
  obtain ⟨u, v, huv, habs⟩ := hex
  have hfeq : f u = f v := by
    have hnc := hnocomp u v
    have := Int.natAbs_eq_natAbs_iff.1 habs
    omega
  let S := Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)
  change S.card % 2 = 0
  have hsub : S ⊆ {u, v} := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot_r
    push Not at hnot_r
    obtain ⟨iu, hiu⟩ := Fin.exists_succAbove_eq (Ne.symm hnot_r.1)
    obtain ⟨iv, hiv⟩ := Fin.exists_succAbove_eq (Ne.symm hnot_r.2)
    have hne_i : iu ≠ iv := fun h => huv (by rw [← hiu, ← hiv, h])
    have hinj_r := ((isAltSeq_iff_rank true fun q => hne (r.succAbove q)).1 hr).1
    exact hinj_r iu iv hne_i (by simpa only [Function.comp_apply, hiu, hiv] using habs)
  have hcomp_equiv : ∀ (g : Fin m → ℤ) (σ : Fin m ≃ Fin m),
      IsAltSeq true (g ∘ σ) ↔ IsAltSeq true g := by
    intro g σ
    constructor <;> intro hAlt <;> rw [isAltSeq_iff] at hAlt ⊢
    · rcases hAlt with ⟨hgn, e, hmono, halt⟩
      refine ⟨fun i => by
          simpa only [Function.comp_apply, σ.apply_symm_apply] using hgn (σ.symm i),
        e.trans σ, fun a c hac => hmono a c hac, fun a => halt a⟩
    · rcases hAlt with ⟨hgn, e, hmono, halt⟩
      refine ⟨fun i => hgn (σ i), e.trans σ.symm,
        fun a c hac => by simpa only [Function.comp_apply, Equiv.trans_apply,
          σ.apply_symm_apply] using hmono a c hac,
        fun a => by simpa only [Function.comp_apply, Equiv.trans_apply,
          σ.apply_symm_apply] using halt a⟩
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap u v
  have hτf : ∀ x, f (τ x) = f x := by
    intro x
    by_cases hxu : x = u
    · subst hxu
      simp only [τ, Equiv.swap_apply_left]
      exact hfeq.symm
    · by_cases hxv : x = v
      · subst hxv
        simp only [τ, Equiv.swap_apply_right]
        exact hfeq
      · simp only [τ, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have hmem_v (q : Fin m) : ∃ j : Fin m, v.succAbove j = τ (u.succAbove q) :=
    Fin.exists_succAbove_eq fun h =>
      u.succAbove_ne q (τ.injective (by rw [h]; simp [τ]))
  let σfun : Fin m → Fin m := fun q => (hmem_v q).choose
  have hσ_spec (q : Fin m) : v.succAbove (σfun q) = τ (u.succAbove q) :=
    (hmem_v q).choose_spec
  have hσ_inj : Function.Injective σfun := fun q₁ q₂ h =>
    Fin.succAbove_right_injective (τ.injective (by rw [← hσ_spec q₁, ← hσ_spec q₂, h]))
  let σ : Fin m ≃ Fin m := Equiv.ofBijective σfun (Finite.injective_iff_bijective.1 hσ_inj)
  have hfun_eq : (f ∘ v.succAbove) ∘ σ = f ∘ u.succAbove := by
    funext q
    change f (v.succAbove (σfun q)) = f (u.succAbove q)
    rw [hσ_spec q, hτf]
  exact card_mod_two_eq_zero_of_subset_pair_iff huv hsub (by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hfun_eq, hcomp_equiv])

private lemma card_succAbove_IsAltSeq_mod_two {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hnocomp : ∀ i j, f i + f j ≠ 0) :
    letI := Classical.decPred fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)
    letI := Classical.dec (IsAltSeq true f)
    letI := Classical.dec (IsAltSeq false f)
    (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)).card % 2 =
      ((if IsAltSeq true f then 1 else 0) + (if IsAltSeq false f then 1 else 0)) % 2 := by
  classical
  have hne : ∀ i, f i ≠ 0 := fun i h => hnocomp i i (by simp [h])
  by_cases hinj : Function.Injective (fun i : Fin (m + 1) => (f i).natAbs)
  · let e : Fin (m + 1) ≃ Fin (m + 1) := Tuple.sort fun i => (f i).natAbs
    have he := strictMono_sort_natAbs hinj
    let b : Fin (m + 1) → Bool := fun t => decide (0 < f (e t))
    have hfull_iff : ∀ s : Bool, IsAltSeq s f ↔ ∀ t : Fin (m + 1), b t = altSign s t.val := by
      intro s
      rw [isAltSeq_iff_rank s hne]
      constructor
      · rintro ⟨_, hrank⟩ t
        have hc := card_filter_lt_of_orderIso hinj e he t
        have hr := hrank (e t)
        rw [hc] at hr
        exact hr
      · intro hb
        refine ⟨fun i j hij hEq => hij (hinj hEq), fun i => ?_⟩
        have hc := card_filter_lt_of_orderIso hinj e he (e.symm i)
        simp only [e.apply_symm_apply] at hc
        rw [hc]
        simpa [b] using hb (e.symm i)
    have hsub_iff : ∀ r : Fin (m + 1),
        IsAltSeq true (f ∘ r.succAbove) ↔
          ∀ j : Fin m, b ((e.symm r).succAbove j) = altSign true j.val := by
      intro r
      rw [isAltSeq_iff_rank true (g := f ∘ r.succAbove) fun q => hne (r.succAbove q)]
      set t := e.symm r
      constructor
      · rintro ⟨_, hrank⟩ j
        have hne_rt : e (t.succAbove j) ≠ r := fun heq =>
          t.succAbove_ne j (by rw [← e.symm_apply_apply (t.succAbove j), heq])
        obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne_rt
        have hr := hrank q
        simp only [Function.comp_apply] at hr
        rw [card_filter_natAbs_lt_succAbove he r q j hq] at hr
        simpa [b, hq] using hr
      · intro hb
        refine ⟨fun i j hij hEq => hij (Fin.succAbove_right_injective (hinj hEq)), fun q => ?_⟩
        have hne_t : e.symm (r.succAbove q) ≠ t := fun heq =>
          r.succAbove_ne q (e.symm.injective heq)
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne_t
        have hq : r.succAbove q = e (t.succAbove j) := by rw [hj, e.apply_symm_apply]
        simp only [Function.comp_apply]
        rw [card_filter_natAbs_lt_succAbove he r q j hq]
        simpa [b, hq] using hb j
    have hcard_eq :
        (Finset.univ.filter fun r : Fin (m + 1) => IsAltSeq true (f ∘ r.succAbove)).card =
        (Finset.univ.filter fun t : Fin (m + 1) =>
          ∀ j : Fin m, b (t.succAbove j) = altSign true j.val).card := by
      refine Finset.card_bij (fun r _ => e.symm r) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact (hsub_iff r).1 hr
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨e t, ?_, e.symm_apply_apply t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsub_iff (e t)).2 (by simpa only [e.symm_apply_apply] using ht)
    rw [hcard_eq]
    simp only [hfull_iff true, hfull_iff false]
    exact card_succAbove_altSign_mod_two b
  · have hnot : ∀ s : Bool, ¬ IsAltSeq s f := fun s hAlt =>
      hinj fun i j hij =>
        by_contra fun hne_ij => ((isAltSeq_iff_rank s hne).1 hAlt).1 i j hne_ij hij
    simp only [hnot true, hnot false, ↓reduceIte, add_zero, Nat.zero_mod]
    exact card_succAbove_IsAltSeq_mod_two_of_not_inj f hnocomp hinj

/-! ### Bit-level graph primitives and modular `PolyTime` proofs -/

/-- Bit width of vertices in the dimensional flag graph for `inst`: `1 + b + n * b + n` where
`n = inst.dim + 2` and `b = n.size`. -/
private def tuckerVertexWidth (inst : OctahedralTuckerInstance) : ℕ :=
  let n := inst.dim + 2
  let b := chunkBits n
  1 + b + n * b + n

private def flagK (n : ℕ) (w : List Bool) : ℕ :=
  if w.headD false then binaryValue ((w.drop 1).take (chunkBits n)) else 1

private def flagPerm (n : ℕ) (w : List Bool) : List ℕ :=
  let b := chunkBits n
  if w.headD false then
    (List.range n).map fun i => binaryValue ((w.drop (1 + b + i * b)).take b)
  else List.replicate n 0

private def flagSigns (n : ℕ) (w : List Bool) : List Bool :=
  let b := chunkBits n
  if w.headD false then (w.drop (1 + b + n * b)).take n
  else [true] ++ List.replicate (n - 1) false

private def encodeFlagLists (n k : ℕ) (ps : List ℕ) (sgs : List Bool) : List Bool :=
  let b := chunkBits n
  if k == 1 then List.replicate (1 + b + n * b + n) false
  else
    [true] ++ binaryWord b k ++
      ((List.range n).flatMap fun i => binaryWord b (ps.getD i 0)) ++
      ((List.range n).map fun i => sgs.getD i false)

private def flagDim (n : ℕ) (w : List Bool) : ℕ := min (n + 1) (flagK n w)

private def flagVecBits (n k r : ℕ) (ps : List ℕ) (sgs : List Bool) : List Bool :=
  (List.range n).flatMap fun c =>
    if decide (c < k) && (List.range (r + 1)).any (fun q => decide (ps.getD q 0 = c)) then
      [true, sgs.getD c false]
    else [false, false]

private def flagMags (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List ℕ :=
  (List.range k).map fun r => labelMagUnary inst (flagVecBits n k r ps sgs)

private def flagLabSigns (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List Bool :=
  (List.range k).map fun r => labelSignBits inst (flagVecBits n k r ps sgs)

private def altSkipRank (k : ℕ) (mags : List ℕ) (skip i : ℕ) : ℕ :=
  ((List.range k).filter fun j =>
    decide (j ≠ skip) && decide (mags.getD j 0 < mags.getD i 0)).length

private def isAltSkipping (startPos : Bool) (k : ℕ) (mags : List ℕ) (sgns : List Bool)
    (skip : ℕ) : Bool :=
  (List.range k).all fun i =>
    if i == skip then true
    else
      decide (0 < mags.getD i 0) &&
      ((List.range k).all fun j =>
        if j == skip || j == i then true
        else decide (mags.getD i 0 ≠ mags.getD j 0)) &&
      (sgns.getD i false == altSign startPos (altSkipRank k mags skip i))

private def isValidFlagBits (n : ℕ) (w : List Bool) : Bool :=
  let b := chunkBits n
  let k := flagDim n w
  let ps := flagPerm n w
  let sgs := flagSigns n w
  decide (w.length = 1 + b + n * b + n) &&
  decide (1 ≤ k) &&
  decide (k ≤ n) &&
  ((List.range k).all fun i =>
    decide (min n (ps.getD i 0) + 1 ≤ k) &&
    ((List.range i).all fun j => decide (ps.getD j 0 ≠ ps.getD i 0))) &&
  ((List.range n).all fun i =>
    if decide (i < k) then true else decide (ps.getD i 0 = 0) && !(sgs.getD i false)) &&
  sgs.getD (k - 1) false &&
  (w == encodeFlagLists n k ps sgs)

private def swapInList (l : List ℕ) (r : ℕ) : List ℕ :=
  (List.range l.length).map fun i =>
    if i == r then l.getD (r + 1) 0
    else if i == r + 1 then l.getD r 0
    else l.getD i 0

private def flipBitAt (sgs : List Bool) (pos : ℕ) : List Bool :=
  (List.range sgs.length).map fun i =>
    if i == pos then !(sgs.getD pos false) else sgs.getD i false

private def downPermList (n k : ℕ) (ps : List ℕ) : List ℕ :=
  (List.range n).map fun i => if decide (i < k - 1) then ps.getD i 0 else 0

private def downSignList (n k : ℕ) (sgs : List Bool) : List Bool :=
  let flip := !(sgs.getD (k - 2) false)
  (List.range n).map fun i =>
    if decide (i < k - 1) then
      if flip then !(sgs.getD i false) else sgs.getD i false
    else false

private def upPermList (n k : ℕ) (ps : List ℕ) : List ℕ :=
  (List.range n).map fun i =>
    if decide (i < k) then ps.getD i 0 else if i == k then k else 0

private def upSignList (n k : ℕ) (sgs : List Bool) (posAlt : Bool) : List Bool :=
  (List.range n).map fun i =>
    if decide (i < k) then if posAlt then sgs.getD i false else !(sgs.getD i false)
    else if i == k then true else false

private def tuckerRidgePort (n k : ℕ) (ps : List ℕ) (sgs : List Bool) (r : ℕ) :
    List (List Bool) :=
  if decide (r + 1 < k) then [encodeFlagLists n k (swapInList ps r) sgs]
  else if decide (ps.getD (k - 1) 0 = k - 1) then
    if decide (2 ≤ k) then
      [encodeFlagLists n (k - 1) (downPermList n k ps) (downSignList n k sgs)]
    else []
  else [encodeFlagLists n k ps (flipBitAt sgs (min n (ps.getD (k - 1) 0)))]

private def upPortList (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List (List Bool) :=
  let mags := flagMags inst n k ps sgs
  let lsgs := flagLabSigns inst n k ps sgs
  let upPos := isAltSkipping true k mags lsgs k
  let upNeg := isAltSkipping false k mags lsgs k
  if decide (k < n) && (upPos || upNeg) then
    [encodeFlagLists n (k + 1) (upPermList n k ps) (upSignList n k sgs upPos)]
  else []

private def tuckerFlagPortsBits (inst : OctahedralTuckerInstance) (w : List Bool) :
    List (List Bool) :=
  let n := inst.dim + 2
  if !isValidFlagBits n w then []
  else
    let k := flagDim n w
    let ps := flagPerm n w
    let sgs := flagSigns n w
    let mags := flagMags inst n k ps sgs
    let lsgs := flagLabSigns inst n k ps sgs
    let ridgePorts := (List.range k).flatMap fun r =>
      if isAltSkipping true k mags lsgs r then tuckerRidgePort n k ps sgs r else []
    ridgePorts ++ upPortList inst n k ps sgs

/-- First neighbor function of the octahedral Tucker flag graph `G_Tucker`. -/
private def tuckerN₁ (p : OctahedralTuckerInstance × List Bool) : List Bool :=
  let ports := tuckerFlagPortsBits p.1 p.2
  if ports.length == 0 then p.2 else ports.getD 0 []

/-- Second neighbor function of the octahedral Tucker flag graph `G_Tucker`. -/
private def tuckerN₂ (p : OctahedralTuckerInstance × List Bool) : List Bool :=
  let ports := tuckerFlagPortsBits p.1 p.2
  if decide (ports.length ≤ 1) then p.2 else ports.getD 1 []

private def tuckerCompPairs (inst : OctahedralTuckerInstance) (n k : ℕ)
    (ps : List ℕ) (sgs : List Bool) : List (ℕ × ℕ) :=
  let mags := flagMags inst n k ps sgs
  let lsgs := flagLabSigns inst n k ps sgs
  (List.range k).flatMap fun a =>
    ((List.range k).filter fun b =>
      decide (a < b) && (mags.getD a 0 == mags.getD b 0) &&
        (lsgs.getD a false != lsgs.getD b false)).map fun b => (a, b)

/-- Extract a `4 * (p.1.dim + 2)`-bit complementary pair from an odd-degree vertex of
`G_Tucker`. -/
private def tuckerExtractSolution (p : OctahedralTuckerInstance × List Bool) : List Bool :=
  let inst := p.1
  let w := p.2
  let n := inst.dim + 2
  let k := flagDim n w
  let ps := flagPerm n w
  let sgs := flagSigns n w
  let ab := (tuckerCompPairs inst n k ps sgs).getD 0 (0, 0)
  flagVecBits n k ab.1 ps sgs ++ flagVecBits n k ab.2 ps sgs

attribute [local fun_prop, local program_certificate] binaryWord_polyTime

@[local fun_prop]
private theorem bitsBeq_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun a => f a == g a) enc encBool := by
  have h1 : ComputableInPolyTime f enc (encList encBool) := ComputableInPolyTime.bitsToList.comp hf
  have h2 : ComputableInPolyTime g enc (encList encBool) := ComputableInPolyTime.bitsToList.comp hg
  fun_prop

@[local fun_prop]
private theorem chunkBits_polyTime_rule {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => chunkBits (n a)) enc encUnary :=
  chunkBits_polyTime hn

private theorem signBitsMap_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : α → List Bool} {g : Bool → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits)
    (hg : ComputableInPolyTime (fun p : α × ℕ => g ((u p.1).getD (2 * p.2 + 1) false))
      (encProd enc encUnary) encBool) :
    ComputableInPolyTime
      (fun a => (List.range (n a)).flatMap fun i =>
        if (u a).getD (2 * i) false then [true, g ((u a).getD (2 * i + 1) false)]
        else [false, false])
      enc encBits := by
  apply ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.unary_range' hn)
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hsnd := ComputableInPolyTime.snd enc encUnary
  have hget0 : ComputableInPolyTime (fun p : α × ℕ => (u p.1).getD (2 * p.2) false)
      (encProd enc encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.ite hget0
    ((ComputableInPolyTime.const true).bitsCons (hg.bitsCons (ComputableInPolyTime.const [])))
    (ComputableInPolyTime.const [false, false])

@[local fun_prop]
private theorem normSignBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => normSignBits (n a) (u a)) enc encBits := by
  unfold normSignBits
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hsnd := ComputableInPolyTime.snd enc encUnary
  exact signBitsMap_polyTime (g := id) hn hu (by fun_prop)

@[local fun_prop]
private theorem flipSignBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => flipSignBits (n a) (u a)) enc encBits := by
  unfold flipSignBits
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hsnd := ComputableInPolyTime.snd enc encUnary
  exact signBitsMap_polyTime (g := (!·)) hn hu (by fun_prop)

@[local fun_prop]
private theorem nonzeroIndices_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => nonzeroIndices (n a) (u a)) enc (encList encUnary) := by
  unfold nonzeroIndices
  apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hn)
  fun_prop

@[local fun_prop]
private theorem leadSignBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => leadSignBits (n a) (u a)) enc encBool := by
  unfold leadSignBits
  fun_prop

@[local fun_prop]
private theorem posRepBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => posRepBits (n a) (u a)) enc encBits := by
  unfold posRepBits
  fun_prop

@[local fun_prop]
private theorem labelMagUnary_polyTime {α : Type} {enc : α ↪ List Bool}
    {inst : α → OctahedralTuckerInstance} {u : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => labelMagUnary (inst a) (u a)) enc encUnary := by
  unfold labelMagUnary labelMagRaw
  have heval : ComputableInPolyTime
      (fun a => evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))) enc encBits :=
    computableInPolyTime_evalCircuitOutputs (encOctahedralTucker_circuit_polyTime hinst)
      (posRepBits_polyTime (by fun_prop) hu)
  have htail : ComputableInPolyTime
      (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).tail) enc encBits := by
    have heq : (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).tail) =
        (fun a => (evalCircuitOutputs (inst a).circuit
          (posRepBits ((inst a).dim + 2) (u a))).drop 1) := by
      funext a
      cases evalCircuitOutputs (inst a).circuit (posRepBits ((inst a).dim + 2) (u a)) <;> rfl
    rw [heq]; fun_prop
  have hval := computableInPolyTime_binaryValue_comp htail
  have hraw : ComputableInPolyTime
      (fun a => 1 + binaryValue (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).tail % ((inst a).dim + 1)) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.binary_mod' hval (by fun_prop))
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) hraw

@[local fun_prop]
private theorem labelSignBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {inst : α → OctahedralTuckerInstance} {u : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hu : ComputableInPolyTime u enc encBits) :
    ComputableInPolyTime (fun a => labelSignBits (inst a) (u a)) enc encBool := by
  unfold labelSignBits
  have heval : ComputableInPolyTime
      (fun a => evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))) enc encBits :=
    computableInPolyTime_evalCircuitOutputs (encOctahedralTucker_circuit_polyTime hinst)
      (posRepBits_polyTime (by fun_prop) hu)
  have hhead : ComputableInPolyTime
      (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).headD true) enc encBool := by
    have heq : (fun a => (evalCircuitOutputs (inst a).circuit
        (posRepBits ((inst a).dim + 2) (u a))).headD true) =
        (fun a => (evalCircuitOutputs (inst a).circuit
          (posRepBits ((inst a).dim + 2) (u a))).getD 0 true) := by
      funext a
      cases evalCircuitOutputs (inst a).circuit (posRepBits ((inst a).dim + 2) (u a)) <;> rfl
    rw [heq]; fun_prop
  fun_prop

@[local fun_prop]
private theorem bitsHeadD_polyTime {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) (d : Bool) :
    ComputableInPolyTime (fun a => (w a).headD d) enc encBool := by
  have heq : (fun a => (w a).headD d) = (fun a => (w a).getD 0 d) := by
    funext a
    cases w a <;> rfl
  rw [heq]
  fun_prop

@[local fun_prop]
private theorem listGetD_polyTime {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList encB))
    (hi : ComputableInPolyTime i enc encUnary) (d : β) :
    ComputableInPolyTime (fun a => (l a).getD (i a) d) enc encB :=
  ComputableInPolyTime.listGetDWithInput hl hi d

@[local fun_prop]
private theorem flagK_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagK (n a) (w a)) enc encNat := by
  unfold flagK
  exact ComputableInPolyTime.ite (by fun_prop)
    (computableInPolyTime_binaryValue_comp (by fun_prop)) (ComputableInPolyTime.const 1)

@[local fun_prop]
private theorem flagPerm_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagPerm (n a) (w a)) enc (encList encNat) := by
  unfold flagPerm
  have hmap : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun i =>
        binaryValue (((w a).drop (1 + chunkBits (n a) + i * chunkBits (n a))).take
          (chunkBits (n a)))) enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn)
      (computableInPolyTime_binaryValue_comp (by fun_prop))
  exact ComputableInPolyTime.ite (by fun_prop) hmap
    (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0))

@[local fun_prop]
private theorem flagSigns_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagSigns (n a) (w a)) enc encBits := by
  unfold flagSigns
  have helse : ComputableInPolyTime (fun a => [true] ++ List.replicate (n a - 1) false)
      enc encBits :=
    (ComputableInPolyTime.const [true]).bitsAppend
      ((ComputableInPolyTime.bitsReplicate false).comp (by fun_prop))
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) helse

@[local fun_prop]
private theorem encodeFlagLists_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {k : α → ℕ} {ps : α → List ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => encodeFlagLists (n a) (k a) (ps a) (sgs a)) enc encBits := by
  unfold encodeFlagLists
  have hzero : ComputableInPolyTime
      (fun a => List.replicate (1 + chunkBits (n a) + n a * chunkBits (n a) + n a) false)
      enc encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp (by fun_prop)
  have hchunks : ComputableInPolyTime
      (fun a => (List.range (n a)).flatMap fun i =>
        binaryWord (chunkBits (n a)) ((ps a).getD i 0)) enc encBits := by
    apply ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.unary_range' hn)
    have hps_i : ComputableInPolyTime (fun p : α × ℕ => (ps p.1).getD p.2 0)
        (encProd enc encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hps.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary) 0
    exact binaryWord_polyTime
      (chunkBits_polyTime (hn.comp (ComputableInPolyTime.fst enc encUnary))) hps_i
  have hsall : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun i => (sgs a).getD i false) enc encBits := by
    apply ComputableInPolyTime.listToBits.comp
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn)
    fun_prop
  have hk_bin : ComputableInPolyTime k enc encNat := ComputableInPolyTime.unary_to_binary.comp hk
  have hpre : ComputableInPolyTime
      (fun a => [true] ++ binaryWord (chunkBits (n a)) (k a)) enc encBits :=
    (ComputableInPolyTime.const [true]).bitsAppend
      (binaryWord_polyTime (chunkBits_polyTime hn) hk_bin)
  exact ComputableInPolyTime.ite (by fun_prop) hzero ((hpre.bitsAppend hchunks).bitsAppend hsall)

@[local fun_prop]
private theorem flagVecBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {n k r : α → ℕ} {ps : α → List ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => flagVecBits (n a) (k a) (r a) (ps a) (sgs a))
      enc encBits := by
  unfold flagVecBits
  apply ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.unary_range' hn)
  have hps_q : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => (ps p.1.1).getD p.2 0)
      (encProd (encProd enc encUnary) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput
      (hps.comp ((ComputableInPolyTime.fst enc encUnary).comp
        (ComputableInPolyTime.fst (encProd enc encUnary) encUnary)))
      (ComputableInPolyTime.snd (encProd enc encUnary) encUnary) 0
  have hc_bin : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => p.1.2)
      (encProd (encProd enc encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd enc encUnary).comp
        (ComputableInPolyTime.fst (encProd enc encUnary) encUnary))
  have hany : ComputableInPolyTime
      (fun p : α × ℕ =>
        (List.range (r p.1 + 1)).any fun q => decide ((ps p.1).getD q 0 = p.2))
      (encProd enc encUnary) encBool := by
    apply ComputableInPolyTime.anyWithInput (ComputableInPolyTime.unary_range' (by fun_prop))
    exact hps_q.decide_eq' hc_bin
  have hlt : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 < k p.1))
      (encProd enc encUnary) encBool := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : α × ℕ =>
        decide (p.2 < k p.1) &&
          (List.range (r p.1 + 1)).any fun q => decide ((ps p.1).getD q 0 = p.2))
      (encProd enc encUnary) encBool := by fun_prop
  have hget : ComputableInPolyTime (fun p : α × ℕ => (sgs p.1).getD p.2 false)
      (encProd enc encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.ite hcond
    ((ComputableInPolyTime.const true).bitsCons (hget.bitsCons (ComputableInPolyTime.const [])))
    (ComputableInPolyTime.const [false, false])

@[local fun_prop]
private theorem flagMags_polyTime {α : Type} {enc : α ↪ List Bool}
    {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => flagMags (inst a) (n a) (k a) (ps a) (sgs a))
      enc (encList encUnary) := by
  unfold flagMags
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hk)
  fun_prop

@[local fun_prop]
private theorem flagLabSigns_polyTime {α : Type} {enc : α ↪ List Bool}
    {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => flagLabSigns (inst a) (n a) (k a) (ps a) (sgs a))
      enc encBits := by
  unfold flagLabSigns
  apply ComputableInPolyTime.listToBits.comp
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hk)
  fun_prop

@[local fun_prop]
private theorem altSign_polyTime {α : Type} {enc : α ↪ List Bool}
    (startPos : Bool) {r : α → ℕ} (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => altSign startPos (r a)) enc encBool := by
  have heq : (fun a => altSign startPos (r a)) =
      (fun a => if r a % 2 = 0 then startPos else !startPos) := by
    funext a; rfl
  rw [heq]
  fun_prop

@[local fun_prop]
private theorem flagDim_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => flagDim (n a) (w a)) enc encUnary := by
  unfold flagDim
  exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (flagK_polyTime hn hw)

@[local fun_prop]
private theorem altSkipRank_polyTime {α : Type} {enc : α ↪ List Bool}
    {k skip i : α → ℕ} {mags : α → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hmags : ComputableInPolyTime mags enc (encList encUnary))
    (hskip : ComputableInPolyTime skip enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => altSkipRank (k a) (mags a) (skip a) (i a)) enc encUnary := by
  unfold altSkipRank
  have hfilt : ComputableInPolyTime
      (fun a => (List.range (k a)).filter fun j =>
        decide (j ≠ skip a) && decide ((mags a).getD j 0 < (mags a).getD (i a) 0))
      enc (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hk) (by fun_prop)
  fun_prop

@[local fun_prop]
private theorem isAltSkipping_polyTime {α : Type} {enc : α ↪ List Bool}
    (startPos : Bool) {k skip : α → ℕ} {mags : α → List ℕ} {sgns : α → List Bool}
    (hk : ComputableInPolyTime k enc encUnary)
    (hmags : ComputableInPolyTime mags enc (encList encUnary))
    (hsgns : ComputableInPolyTime sgns enc encBits)
    (hskip : ComputableInPolyTime skip enc encUnary) :
    ComputableInPolyTime (fun a => isAltSkipping startPos (k a) (mags a) (sgns a) (skip a))
      enc encBool := by
  unfold isAltSkipping
  apply ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hk)
  have hne : ComputableInPolyTime
      (fun p : α × ℕ =>
        (sgns p.1).getD p.2 false ==
          altSign startPos (altSkipRank (k p.1) (mags p.1) (skip p.1) p.2))
      (encProd enc encUnary) encBool := by fun_prop
  have hallj : ComputableInPolyTime
      (fun p : α × ℕ =>
        (List.range (k p.1)).all fun j =>
          if j == skip p.1 || j == p.2 then true
          else decide ((mags p.1).getD p.2 0 ≠ (mags p.1).getD j 0))
      (encProd enc encUnary) encBool := by
    apply ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' (by fun_prop))
    have hm_j : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (mags q.1.1).getD q.2 0)
        (encProd (encProd enc encUnary) encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
    have hm_i : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (mags q.1.1).getD q.1.2 0)
        (encProd (encProd enc encUnary) encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
    fun_prop
  have hm_i : ComputableInPolyTime (fun p : α × ℕ => (mags p.1).getD p.2 0)
      (encProd enc encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have hpos : ComputableInPolyTime (fun p : α × ℕ => decide (0 < (mags p.1).getD p.2 0))
      (encProd enc encUnary) encBool := by fun_prop
  have hbody : ComputableInPolyTime
      (fun p : α × ℕ =>
        decide (0 < (mags p.1).getD p.2 0) &&
          ((List.range (k p.1)).all fun j =>
            if j == skip p.1 || j == p.2 then true
            else decide ((mags p.1).getD p.2 0 ≠ (mags p.1).getD j 0)) &&
          ((sgns p.1).getD p.2 false ==
            altSign startPos (altSkipRank (k p.1) (mags p.1) (skip p.1) p.2)))
      (encProd enc encUnary) encBool := by fun_prop
  exact ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const true) hbody

@[local fun_prop]
private theorem isValidFlagBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {w : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => isValidFlagBits (n a) (w a)) enc encBool := by
  unfold isValidFlagBits
  have hk : ComputableInPolyTime (fun a => flagDim (n a) (w a)) enc encUnary := by fun_prop
  have hps : ComputableInPolyTime (fun a => flagPerm (n a) (w a)) enc (encList encNat) := by
    fun_prop
  have hsgs : ComputableInPolyTime (fun a => flagSigns (n a) (w a)) enc encBits := by fun_prop
  have hchk1 : ComputableInPolyTime
      (fun a =>
        (List.range (flagDim (n a) (w a))).all fun i =>
          decide (min (n a) ((flagPerm (n a) (w a)).getD i 0) + 1 ≤ flagDim (n a) (w a)) &&
          ((List.range i).all fun j =>
            decide ((flagPerm (n a) (w a)).getD j 0 ≠ (flagPerm (n a) (w a)).getD i 0)))
      enc encBool := by
    apply ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hk)
    have hmin : ComputableInPolyTime
        (fun p : α × ℕ => min (n p.1) ((flagPerm (n p.1) (w p.1)).getD p.2 0))
        (encProd enc encUnary) encUnary :=
      ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)
    have hallj : ComputableInPolyTime
        (fun p : α × ℕ =>
          (List.range p.2).all fun j =>
            decide ((flagPerm (n p.1) (w p.1)).getD j 0 ≠
              (flagPerm (n p.1) (w p.1)).getD p.2 0))
        (encProd enc encUnary) encBool :=
      ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' (by fun_prop))
        (ComputableInPolyTime.decide_ne (by fun_prop) (by fun_prop))
    fun_prop
  have hchk2 : ComputableInPolyTime
      (fun a =>
        (List.range (n a)).all fun i =>
          if decide (i < flagDim (n a) (w a)) then true
          else decide ((flagPerm (n a) (w a)).getD i 0 = 0) &&
            !((flagSigns (n a) (w a)).getD i false))
      enc encBool :=
    ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn)
      (ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const true)
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const 0))
          (by fun_prop)))
  have henc : ComputableInPolyTime
      (fun a =>
        w a == encodeFlagLists (n a) (flagDim (n a) (w a))
          (flagPerm (n a) (w a)) (flagSigns (n a) (w a)))
      enc encBool :=
    bitsBeq_polyTime hw (encodeFlagLists_polyTime hn hk hps hsgs)
  fun_prop

@[local fun_prop]
private theorem swapInList_polyTime {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} {r : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList encNat))
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => swapInList (l a) (r a)) enc (encList encNat) := by
  unfold swapInList
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' (by fun_prop))
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)))

@[local fun_prop]
private theorem flipBitAt_polyTime {α : Type} {enc : α ↪ List Bool}
    {sgs : α → List Bool} {pos : α → ℕ}
    (hsgs : ComputableInPolyTime sgs enc encBits)
    (hpos : ComputableInPolyTime pos enc encUnary) :
    ComputableInPolyTime (fun a => flipBitAt (sgs a) (pos a)) enc encBits := by
  unfold flipBitAt
  exact ComputableInPolyTime.listToBits.comp
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' (by fun_prop))
      (by fun_prop))

@[local fun_prop]
private theorem downPermList_polyTime {α : Type} {enc : α ↪ List Bool}
    {n k : α → ℕ} {ps : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat)) :
    ComputableInPolyTime (fun a => downPermList (n a) (k a) (ps a)) enc (encList encNat) := by
  unfold downPermList
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn)
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (ComputableInPolyTime.const 0))

@[local fun_prop]
private theorem downSignList_polyTime {α : Type} {enc : α ↪ List Bool}
    {n k : α → ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => downSignList (n a) (k a) (sgs a)) enc encBits := by
  unfold downSignList
  exact ComputableInPolyTime.listToBits.comp
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn) (by fun_prop))

@[local fun_prop]
private theorem upPermList_polyTime {α : Type} {enc : α ↪ List Bool}
    {n k : α → ℕ} {ps : α → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat)) :
    ComputableInPolyTime (fun a => upPermList (n a) (k a) (ps a)) enc (encList encNat) := by
  unfold upPermList
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn)
    (ComputableInPolyTime.ite (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite (by fun_prop)
        (ComputableInPolyTime.unary_to_binary.comp
          (hk.comp (ComputableInPolyTime.fst enc encUnary)))
        (ComputableInPolyTime.const 0)))

@[local fun_prop]
private theorem upSignList_polyTime {α : Type} {enc : α ↪ List Bool}
    {n k : α → ℕ} {sgs : α → List Bool} {posAlt : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hsgs : ComputableInPolyTime sgs enc encBits)
    (hpos : ComputableInPolyTime posAlt enc encBool) :
    ComputableInPolyTime (fun a => upSignList (n a) (k a) (sgs a) (posAlt a)) enc encBits := by
  unfold upSignList
  apply ComputableInPolyTime.listToBits.comp
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn)
  fun_prop

@[local fun_prop]
private theorem tuckerRidgePort_polyTime {α : Type} {enc : α ↪ List Bool}
    {n k r : α → ℕ} {ps : α → List ℕ} {sgs : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => tuckerRidgePort (n a) (k a) (ps a) (sgs a) (r a))
      enc (encList encBits) := by
  unfold tuckerRidgePort
  have hswap : ComputableInPolyTime
      (fun a => [encodeFlagLists (n a) (k a) (swapInList (ps a) (r a)) (sgs a)])
      enc (encList encBits) := by fun_prop
  have hdown : ComputableInPolyTime
      (fun a => [encodeFlagLists (n a) (k a - 1) (downPermList (n a) (k a) (ps a))
        (downSignList (n a) (k a) (sgs a))])
      enc (encList encBits) := by fun_prop
  have hp_last : ComputableInPolyTime (fun a => (ps a).getD (k a - 1) 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput hps (by fun_prop) 0
  have hbin : ComputableInPolyTime (fun a => k a - 1) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have heq_last : ComputableInPolyTime (fun a => decide ((ps a).getD (k a - 1) 0 = k a - 1))
      enc encBool :=
    hp_last.decide_eq' hbin
  have hmin_pos : ComputableInPolyTime (fun a => min (n a) ((ps a).getD (k a - 1) 0))
      enc encUnary :=
    ComputableInPolyTime.binary_min_unary' hn hp_last
  have hflip : ComputableInPolyTime
      (fun a => [encodeFlagLists (n a) (k a) (ps a)
        (flipBitAt (sgs a) (min (n a) ((ps a).getD (k a - 1) 0)))])
      enc (encList encBits) := by
    have hbits : ComputableInPolyTime
        (fun a => encodeFlagLists (n a) (k a) (ps a)
          (flipBitAt (sgs a) (min (n a) ((ps a).getD (k a - 1) 0)))) enc encBits :=
      encodeFlagLists_polyTime hn hk hps (flipBitAt_polyTime hsgs hmin_pos)
    fun_prop
  have h2le : ComputableInPolyTime (fun a => decide (2 ≤ k a)) enc encBool := by fun_prop
  have hrk : ComputableInPolyTime (fun a => decide (r a + 1 < k a)) enc encBool := by fun_prop
  have hbranch2 := ComputableInPolyTime.ite heq_last
    (ComputableInPolyTime.ite h2le hdown (ComputableInPolyTime.const [])) hflip
  exact ComputableInPolyTime.ite hrk hswap hbranch2

@[local fun_prop]
private theorem upPortList_polyTime {α : Type} {enc : α ↪ List Bool}
    {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => upPortList (inst a) (n a) (k a) (ps a) (sgs a))
      enc (encList encBits) := by
  unfold upPortList
  have hmags := flagMags_polyTime hinst hn hk hps hsgs
  have hlsgs := flagLabSigns_polyTime hinst hn hk hps hsgs
  have hupPos := isAltSkipping_polyTime true hk hmags hlsgs hk
  have hupNeg := isAltSkipping_polyTime false hk hmags hlsgs hk
  have hcond : ComputableInPolyTime
      (fun a => decide (k a < n a) &&
        (isAltSkipping true (k a) (flagMags (inst a) (n a) (k a) (ps a) (sgs a))
            (flagLabSigns (inst a) (n a) (k a) (ps a) (sgs a)) (k a) ||
          isAltSkipping false (k a) (flagMags (inst a) (n a) (k a) (ps a) (sgs a))
            (flagLabSigns (inst a) (n a) (k a) (ps a) (sgs a)) (k a)))
      enc encBool := by fun_prop
  have hbits : ComputableInPolyTime
      (fun a =>
        encodeFlagLists (n a) (k a + 1) (upPermList (n a) (k a) (ps a))
          (upSignList (n a) (k a) (sgs a)
            (isAltSkipping true (k a) (flagMags (inst a) (n a) (k a) (ps a) (sgs a))
              (flagLabSigns (inst a) (n a) (k a) (ps a) (sgs a)) (k a))))
      enc encBits := by fun_prop
  have hval : ComputableInPolyTime
      (fun a => [encodeFlagLists (n a) (k a + 1) (upPermList (n a) (k a) (ps a))
        (upSignList (n a) (k a) (sgs a)
          (isAltSkipping true (k a) (flagMags (inst a) (n a) (k a) (ps a) (sgs a))
            (flagLabSigns (inst a) (n a) (k a) (ps a) (sgs a)) (k a)))])
      enc (encList encBits) := by fun_prop
  exact ComputableInPolyTime.ite hcond hval (ComputableInPolyTime.const [])

private theorem flagFields_polyTime :
    ComputableInPolyTime (fun p : OctahedralTuckerInstance × List Bool => p.1)
        (encProd encOctahedralTucker encBits) encOctahedralTucker ∧
    ComputableInPolyTime (fun p : OctahedralTuckerInstance × List Bool => p.1.dim + 2)
        (encProd encOctahedralTucker encBits) encUnary ∧
    ComputableInPolyTime (fun p : OctahedralTuckerInstance × List Bool => flagDim (p.1.dim + 2) p.2)
        (encProd encOctahedralTucker encBits) encUnary ∧
    ComputableInPolyTime (fun p : OctahedralTuckerInstance × List Bool =>
        flagPerm (p.1.dim + 2) p.2)
        (encProd encOctahedralTucker encBits) (encList encNat) ∧
    ComputableInPolyTime (fun p : OctahedralTuckerInstance × List Bool =>
        flagSigns (p.1.dim + 2) p.2)
        (encProd encOctahedralTucker encBits) encBits :=
  ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

@[local fun_prop]
private theorem tuckerFlagPortsBits_polyTime :
    ComputableInPolyTime (fun p : OctahedralTuckerInstance × List Bool =>
      tuckerFlagPortsBits p.1 p.2) (encProd encOctahedralTucker encBits) (encList encBits) := by
  unfold tuckerFlagPortsBits
  obtain ⟨hinst, hn, hk, hps, hsgs⟩ := flagFields_polyTime
  have hmags := flagMags_polyTime hinst hn hk hps hsgs
  have hlsgs := flagLabSigns_polyTime hinst hn hk hps hsgs
  have hridge : ComputableInPolyTime
      (fun p : OctahedralTuckerInstance × List Bool =>
        let n := p.1.dim + 2
        let k := flagDim n p.2
        let ps := flagPerm n p.2
        let sgs := flagSigns n p.2
        let mags := flagMags p.1 n k ps sgs
        let lsgs := flagLabSigns p.1 n k ps sgs
        (List.range k).flatMap fun r =>
          if isAltSkipping true k mags lsgs r then tuckerRidgePort n k ps sgs r else [])
      (encProd encOctahedralTucker encBits) (encList encBits) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hk)
    have hfst : ComputableInPolyTime
        (fun q : (OctahedralTuckerInstance × List Bool) × ℕ => q.1)
        (encProd (encProd encOctahedralTucker encBits) encUnary)
        (encProd encOctahedralTucker encBits) :=
      ComputableInPolyTime.fst (encProd encOctahedralTucker encBits) encUnary
    have halt : ComputableInPolyTime
        (fun q : (OctahedralTuckerInstance × List Bool) × ℕ =>
          let n := q.1.1.dim + 2
          let k := flagDim n q.1.2
          let ps := flagPerm n q.1.2
          let sgs := flagSigns n q.1.2
          isAltSkipping true k (flagMags q.1.1 n k ps sgs) (flagLabSigns q.1.1 n k ps sgs) q.2)
        (encProd (encProd encOctahedralTucker encBits) encUnary) encBool :=
      isAltSkipping_polyTime true (hk.comp hfst) (hmags.comp hfst) (hlsgs.comp hfst)
        (ComputableInPolyTime.snd (encProd encOctahedralTucker encBits) encUnary)
    have hport := tuckerRidgePort_polyTime (hn.comp hfst) (hk.comp hfst)
      (hps.comp hfst) (hsgs.comp hfst)
      (ComputableInPolyTime.snd (encProd encOctahedralTucker encBits) encUnary)
    exact ComputableInPolyTime.ite halt hport (ComputableInPolyTime.const [])
  have hup := upPortList_polyTime hinst hn hk hps hsgs
  have hboth : ComputableInPolyTime
      (fun p : OctahedralTuckerInstance × List Bool =>
        ((List.range (flagDim (p.1.dim + 2) p.2)).flatMap fun r =>
          if isAltSkipping true (flagDim (p.1.dim + 2) p.2)
              (flagMags p.1 (p.1.dim + 2) (flagDim (p.1.dim + 2) p.2)
                (flagPerm (p.1.dim + 2) p.2) (flagSigns (p.1.dim + 2) p.2))
              (flagLabSigns p.1 (p.1.dim + 2) (flagDim (p.1.dim + 2) p.2)
                (flagPerm (p.1.dim + 2) p.2) (flagSigns (p.1.dim + 2) p.2)) r then
            tuckerRidgePort (p.1.dim + 2) (flagDim (p.1.dim + 2) p.2)
              (flagPerm (p.1.dim + 2) p.2) (flagSigns (p.1.dim + 2) p.2) r
          else []) ++
          upPortList p.1 (p.1.dim + 2) (flagDim (p.1.dim + 2) p.2)
            (flagPerm (p.1.dim + 2) p.2) (flagSigns (p.1.dim + 2) p.2))
      (encProd encOctahedralTucker encBits) (encList encBits) := by fun_prop
  exact ComputableInPolyTime.ite (by fun_prop) (ComputableInPolyTime.const []) hboth

private theorem computableInPolyTime_tuckerVertexWidth :
    ComputableInPolyTime tuckerVertexWidth encOctahedralTucker encUnary := by
  unfold tuckerVertexWidth
  fun_prop

private theorem computableInPolyTime_tuckerN₁ :
    ComputableInPolyTime tuckerN₁ (encProd encOctahedralTucker encBits) encBits := by
  unfold tuckerN₁
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_tuckerN₂ :
    ComputableInPolyTime tuckerN₂ (encProd encOctahedralTucker encBits) encBits := by
  unfold tuckerN₂
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

@[local fun_prop]
private theorem tuckerCompPairs_polyTime {α : Type} {enc : α ↪ List Bool}
    {inst : α → OctahedralTuckerInstance} {n k : α → ℕ}
    {ps : α → List ℕ} {sgs : α → List Bool}
    (hinst : ComputableInPolyTime inst enc encOctahedralTucker)
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encNat))
    (hsgs : ComputableInPolyTime sgs enc encBits) :
    ComputableInPolyTime (fun a => tuckerCompPairs (inst a) (n a) (k a) (ps a) (sgs a))
      enc (encList (encProd encUnary encUnary)) := by
  unfold tuckerCompPairs
  apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hk)
  have hfst : ComputableInPolyTime (fun q : α × ℕ => q.1) (encProd enc encUnary) enc :=
    ComputableInPolyTime.fst enc encUnary
  have hfilt : ComputableInPolyTime
      (fun q : α × ℕ =>
        (List.range (k q.1)).filter fun b =>
          decide (q.2 < b) &&
            ((flagMags (inst q.1) (n q.1) (k q.1) (ps q.1) (sgs q.1)).getD q.2 0 ==
              (flagMags (inst q.1) (n q.1) (k q.1) (ps q.1) (sgs q.1)).getD b 0) &&
            ((flagLabSigns (inst q.1) (n q.1) (k q.1) (ps q.1) (sgs q.1)).getD q.2 false !=
              (flagLabSigns (inst q.1) (n q.1) (k q.1) (ps q.1) (sgs q.1)).getD b false))
      (encProd enc encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' (hk.comp hfst))
      (by fun_prop)
  exact ComputableInPolyTime.mapWithInput hfilt (by fun_prop)

private theorem computableInPolyTime_tuckerExtractSolution :
    ComputableInPolyTime tuckerExtractSolution (encProd encOctahedralTucker encBits) encBits := by
  unfold tuckerExtractSolution
  obtain ⟨hinst, hn, hk, hps, hsgs⟩ := flagFields_polyTime
  have hpairs := tuckerCompPairs_polyTime hinst hn hk hps hsgs
  have hab : ComputableInPolyTime
      (fun p : OctahedralTuckerInstance × List Bool =>
        (tuckerCompPairs p.1 (p.1.dim + 2) (flagDim (p.1.dim + 2) p.2)
          (flagPerm (p.1.dim + 2) p.2) (flagSigns (p.1.dim + 2) p.2)).getD 0 (0, 0))
      (encProd encOctahedralTucker encBits) (encProd encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hpairs (ComputableInPolyTime.const 0) (0, 0)
  have h1 := flagVecBits_polyTime hn hk (ComputableInPolyTime.fst encUnary encUnary |>.comp hab)
    hps hsgs
  have h2 := flagVecBits_polyTime hn hk (ComputableInPolyTime.snd encUnary encUnary |>.comp hab)
    hps hsgs
  exact h1.bitsAppend h2

/-! ### Bit-encoding roundtrip, `PreservesWidth`, and `TuckerVertex` equivalence -/

private lemma length_flatMap_const {α β : Type*} (l : List α) (b : ℕ) (f : α → List β)
    (hf : ∀ a ∈ l, (f a).length = b) : (l.flatMap f).length = l.length * b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih fun x hx => hf x (by simp [hx])]
    ring

private lemma take_drop_flatMap_const {α : Type*} (m b : ℕ) (f : ℕ → List α)
    (hf : ∀ j < m, (f j).length = b) (i : ℕ) (hi : i < m) :
    (((List.range m).flatMap f).drop (i * b)).take b = f i := by
  induction m generalizing i with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    have hpre_len : ((List.range m).flatMap f).length = m * b := by
      rw [length_flatMap_const _ b _ fun j hj => hf j (Nat.lt_succ_of_lt (List.mem_range.1 hj)),
        List.length_range]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with him | rfl
    · have hle : i * b ≤ ((List.range m).flatMap f).length := by rw [hpre_len]; nlinarith
      rw [List.drop_append_of_le_length hle]
      have hblen : b ≤ (((List.range m).flatMap f).drop (i * b)).length := by
        have hmb : i * b + b ≤ m * b := by nlinarith
        rw [List.length_drop, hpre_len]
        omega
      rw [List.take_append_of_le_length hblen]
      exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i him
    · have hdrop : ((List.range i).flatMap f ++ f i).drop (i * b) = f i := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega),
          show i * b - ((List.range i).flatMap f).length = 0 by omega, List.drop_zero,
          List.nil_append]
      rw [hdrop, List.take_of_length_le (Nat.le_of_eq (hf i hi))]

private lemma length_encodeFlagLists (n k : ℕ) (ps : List ℕ) (sgs : List Bool)
    (hk : k < 2 ^ chunkBits n) (hps : ∀ i < n, ps.getD i 0 < 2 ^ chunkBits n) :
    (encodeFlagLists n k ps sgs).length = 1 + chunkBits n + n * chunkBits n + n := by
  unfold encodeFlagLists
  dsimp only
  split_ifs
  · simp
  · have hchunks : ((List.range n).flatMap fun i => binaryWord (chunkBits n) (ps.getD i 0)).length =
        n * chunkBits n := by
      rw [length_flatMap_const _ (chunkBits n) _ fun j hj =>
          length_binaryWord (hps j (List.mem_range.1 hj)),
        List.length_range]
    simp only [List.length_append, List.length_cons, List.length_nil, length_binaryWord hk,
      hchunks, List.length_map, List.length_range]

private lemma flagPerm_getD_lt_two_pow (n : ℕ) (w : List Bool) (i : ℕ) :
    (flagPerm n w).getD i 0 < 2 ^ chunkBits n := by
  unfold flagPerm
  dsimp only
  split_ifs
  · by_cases hi : i < n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
      exact lt_of_lt_of_le (binaryValue_lt_two_pow _)
        (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
    · have hle : ((List.range n).map fun j =>
          binaryValue
            ((w.drop (1 + chunkBits n + j * chunkBits n)).take (chunkBits n))).length ≤ i := by
        simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
      exact Nat.two_pow_pos _
  · by_cases hi : i < n
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte,
        Option.getD_some]
      exact Nat.two_pow_pos _
    · have hle : (List.replicate n 0).length ≤ i := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
      exact Nat.two_pow_pos _

private lemma swapInList_getD_lt (ps : List ℕ) (r B : ℕ)
    (hps : ∀ j, ps.getD j 0 < B) (hB : 0 < B) (i : ℕ) :
    (swapInList ps r).getD i 0 < B := by
  unfold swapInList
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs <;> exact hps _
  · have hle : ((List.range ps.length).map fun j =>
        if j == r then ps.getD (r + 1) 0
        else if j == r + 1 then ps.getD r 0 else ps.getD j 0).length ≤ i := by
      simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
    exact hB

private lemma downPermList_getD_lt (n k : ℕ) (ps : List ℕ) (B : ℕ)
    (hps : ∀ j, ps.getD j 0 < B) (hB : 0 < B) (i : ℕ) :
    (downPermList n k ps).getD i 0 < B := by
  unfold downPermList
  by_cases hi : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs
    · exact hps i
    · exact hB
  · have hle : ((List.range n).map fun j =>
        if decide (j < k - 1) then ps.getD j 0 else 0).length ≤ i := by
      simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
    exact hB

private lemma upPermList_getD_lt (n k : ℕ) (ps : List ℕ) (B : ℕ)
    (hps : ∀ j, ps.getD j 0 < B) (hk : k < B) (hB : 0 < B) (i : ℕ) :
    (upPermList n k ps).getD i 0 < B := by
  unfold upPermList
  by_cases hi : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    split_ifs
    · exact hps i
    · exact hk
    · exact hB
  · have hle : ((List.range n).map fun j =>
        if decide (j < k) then ps.getD j 0 else if j == k then k else 0).length ≤ i := by
      simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, Option.getD_none]
    exact hB

private lemma length_mem_tuckerFlagPortsBits (inst : OctahedralTuckerInstance)
    {w v : List Bool} (hv : v ∈ tuckerFlagPortsBits inst w) :
    v.length = tuckerVertexWidth inst := by
  unfold tuckerFlagPortsBits at hv
  dsimp only at hv
  split_ifs at hv with hval
  · simp at hv
  · have hvalid : isValidFlagBits (inst.dim + 2) w = true := by simpa using hval
    have hkn : flagDim (inst.dim + 2) w ≤ inst.dim + 2 := by
      unfold isValidFlagBits at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid.1.1.1.1.2
    have hpow := lt_two_pow_chunkBits (inst.dim + 2)
    have hB : 0 < 2 ^ chunkBits (inst.dim + 2) := Nat.two_pow_pos _
    simp only [List.mem_append] at hv
    rcases hv with hv | hv
    · simp only [List.mem_flatMap, List.mem_range] at hv
      obtain ⟨r, _, hvr⟩ := hv
      split_ifs at hvr
      · unfold tuckerRidgePort at hvr
        split_ifs at hvr <;> simp only [List.mem_singleton, List.not_mem_nil] at hvr
        · subst hvr
          exact length_encodeFlagLists _ _ _ _ (lt_of_le_of_lt hkn hpow) fun i _ =>
            swapInList_getD_lt _ r _ (flagPerm_getD_lt_two_pow _ w) hB i
        · subst hvr
          exact length_encodeFlagLists _ _ _ _ (by omega) fun i _ =>
            downPermList_getD_lt _ _ _ _ (flagPerm_getD_lt_two_pow _ w) hB i
        · subst hvr
          exact length_encodeFlagLists _ _ _ _ (lt_of_le_of_lt hkn hpow) fun i _ =>
            flagPerm_getD_lt_two_pow _ w i
      · simp at hvr
    · unfold upPortList at hv
      dsimp only at hv
      split_ifs at hv with hup
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hup
        simp only [List.mem_singleton] at hv
        subst hv
        exact length_encodeFlagLists _ _ _ _ (by omega) fun i _ =>
          upPermList_getD_lt _ _ _ _ (flagPerm_getD_lt_two_pow _ w)
            (lt_of_le_of_lt hkn hpow) hB i
      · simp at hv

private theorem length_tuckerN₁ : PreservesWidth tuckerVertexWidth tuckerN₁ := by
  intro inst w hw
  simp only [tuckerN₁]
  split_ifs with hz
  · exact hw
  · have hpos : 0 < (tuckerFlagPortsBits inst w).length :=
      Nat.pos_of_ne_zero fun h => by simp [h] at hz
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact length_mem_tuckerFlagPortsBits inst (List.getElem_mem hpos)

private theorem length_tuckerN₂ : PreservesWidth tuckerVertexWidth tuckerN₂ := by
  intro inst w hw
  simp only [tuckerN₂]
  split_ifs with hle
  · exact hw
  · have hlt : 1 < (tuckerFlagPortsBits inst w).length := by
      simp only [decide_eq_true_eq] at hle; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact length_mem_tuckerFlagPortsBits inst (List.getElem_mem hlt)

private structure TuckerVertex (n : ℕ) where
  m : ℕ
  hm : m + 1 ≤ n
  perm : Equiv.Perm (Fin (m + 1))
  sgn : Fin (m + 1) → Bool
  hsgn : sgn (Fin.last m) = true

private lemma tuckerVertex_ext {n : ℕ} {v₁ v₂ : TuckerVertex n}
    (hm : v₁.m = v₂.m)
    (hperm : ∀ i : ℕ, (hi1 : i < v₁.m + 1) → (hi2 : i < v₂.m + 1) →
      (v₁.perm ⟨i, hi1⟩).val = (v₂.perm ⟨i, hi2⟩).val)
    (hsgn : ∀ i : ℕ, (hi1 : i < v₁.m + 1) → (hi2 : i < v₂.m + 1) →
      v₁.sgn ⟨i, hi1⟩ = v₂.sgn ⟨i, hi2⟩) : v₁ = v₂ := by
  rcases v₁ with ⟨m₁, hm₁, p₁, s₁, hs₁⟩
  rcases v₂ with ⟨m₂, hm₂, p₂, s₂, hs₂⟩
  dsimp only at hm
  subst hm
  have hp : p₁ = p₂ := Equiv.Perm.ext fun i => Fin.ext (hperm i.val i.isLt i.isLt)
  have hs : s₁ = s₂ := funext fun i => hsgn i.val i.isLt i.isLt
  subst hp hs
  rfl

private def psOfPerm (n : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : List ℕ :=
  (List.range n).map fun i => if h : i < m + 1 then (π ⟨i, h⟩).val else 0

private def sgsOfSgn (n : ℕ) {m : ℕ} (s : Fin (m + 1) → Bool) : List Bool :=
  (List.range n).map fun i => if h : i < m + 1 then s ⟨i, h⟩ else false

private lemma length_psOfPerm (n : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (psOfPerm n π).length = n := by
  simp [psOfPerm]

private lemma length_sgsOfSgn (n : ℕ) {m : ℕ} (s : Fin (m + 1) → Bool) :
    (sgsOfSgn n s).length = n := by
  simp [sgsOfSgn]

private lemma getD_psOfPerm (n : ℕ) {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (i : ℕ) :
    (psOfPerm n π).getD i 0 =
      if _ : i < n then if h : i < m + 1 then (π ⟨i, h⟩).val else 0 else 0 := by
  by_cases hi : i < n
  · simp only [psOfPerm, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, hi, ↓reduceDIte]
  · have hge : (psOfPerm n π).length ≤ i := by rw [length_psOfPerm]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    simp only [hi, ↓reduceDIte]

private lemma getD_sgsOfSgn (n : ℕ) {m : ℕ} (s : Fin (m + 1) → Bool) (i : ℕ) :
    (sgsOfSgn n s).getD i false =
      if _ : i < n then if h : i < m + 1 then s ⟨i, h⟩ else false else false := by
  by_cases hi : i < n
  · simp only [sgsOfSgn, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some, hi, ↓reduceDIte]
  · have hge : (sgsOfSgn n s).length ≤ i := by rw [length_sgsOfSgn]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    simp only [hi, ↓reduceDIte]

private def encodeTuckerVertex {n : ℕ} (v : TuckerVertex n) : List Bool :=
  encodeFlagLists n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn)

private lemma flagK_encodeFlagLists {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (sgs : List Bool) :
    flagK n (encodeFlagLists n k ps sgs) = k := by
  by_cases hk : k = 1
  · subst hk
    have henc : encodeFlagLists n 1 ps sgs =
        false :: List.replicate (chunkBits n + n * chunkBits n + n) false := by
      unfold encodeFlagLists; dsimp only
      simp only [show (1 == 1) = true from rfl, ↓reduceIte,
        show 1 + chunkBits n + n * chunkBits n + n = (chunkBits n + n * chunkBits n + n) + 1
          by omega, List.replicate_succ]
    unfold flagK
    rw [henc]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
  · unfold flagK encodeFlagLists
    dsimp only
    have hbeq : (k == 1) = false := beq_false_of_ne hk
    have hk_pow : k < 2 ^ chunkBits n := hkn.trans_lt (lt_two_pow_chunkBits n)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc, List.headD_cons, List.drop_one, List.tail_cons]
    rw [List.take_append_of_le_length (Nat.le_of_eq (length_binaryWord hk_pow).symm),
      List.take_of_length_le (Nat.le_of_eq (length_binaryWord hk_pow))]
    exact binaryValue_binaryWord _ _

private lemma flagDim_encodeFlagLists {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (sgs : List Bool) :
    flagDim n (encodeFlagLists n k ps sgs) = k := by
  simp only [flagDim, flagK_encodeFlagLists hk1 hkn]
  omega

private lemma encodeFlagLists_one (n : ℕ) (ps : List ℕ) (sgs : List Bool) :
    encodeFlagLists n 1 ps sgs =
      false :: List.replicate (chunkBits n + n * chunkBits n + n) false := by
  unfold encodeFlagLists
  dsimp only
  simp only [show (1 == 1) = true from rfl, ↓reduceIte,
    show 1 + chunkBits n + n * chunkBits n + n = (chunkBits n + n * chunkBits n + n) + 1 by omega,
    List.replicate_succ]

private lemma length_encodeFlagLists_chunks {n : ℕ} {ps : List ℕ}
    (hps_lt : ∀ i < n, ps.getD i 0 ≤ n) :
    ((List.range n).flatMap fun j => binaryWord (chunkBits n) (ps.getD j 0)).length =
      n * chunkBits n := by
  rw [length_flatMap_const _ (chunkBits n) _ fun j hj =>
      length_binaryWord ((hps_lt j (List.mem_range.1 hj)).trans_lt (lt_two_pow_chunkBits n)),
    List.length_range]

private lemma flagPerm_encodeFlagLists {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (hps_len : ps.length = n) (hps_lt : ∀ i < n, ps.getD i 0 ≤ n)
    (hps1 : k = 1 → ps = List.replicate n 0) (sgs : List Bool) :
    flagPerm n (encodeFlagLists n k ps sgs) = ps := by
  by_cases hk : k = 1
  · subst hk
    unfold flagPerm
    dsimp only
    rw [encodeFlagLists_one]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
    exact (hps1 rfl).symm
  · unfold flagPerm encodeFlagLists
    dsimp only
    have hbeq : (k == 1) = false := beq_false_of_ne hk
    have hk_pow : k < 2 ^ chunkBits n := hkn.trans_lt (lt_two_pow_chunkBits n)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc, List.headD_cons]
    refine List.ext_getElem (by simp [hps_len]) fun i hi _ => ?_
    have hi_n : i < n := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range]
    set b := chunkBits n
    have hchunks_len :
        ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)).length = n * b :=
      length_encodeFlagLists_chunks hps_lt
    have hpre_len : (true :: binaryWord b k).length = 1 + b := by
      simp only [List.length_cons, length_binaryWord hk_pow]
      omega
    have hdrop1 : ((true :: (binaryWord b k ++
        ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)) ++
        ((List.range n).map fun j => sgs.getD j false))).drop (1 + b + i * b)).take b =
        binaryWord b (ps.getD i 0) := by
      rw [List.append_assoc (binaryWord b k), ← List.cons_append,
        show 1 + b + i * b = (true :: binaryWord b k).length + i * b by omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega),
        show (true :: binaryWord b k).length + i * b - (true :: binaryWord b k).length = i * b
          by omega, List.nil_append]
      have hblen : b ≤ (((List.range n).flatMap fun j =>
          binaryWord b (ps.getD j 0)).drop (i * b)).length := by
        have hni : i * b + b ≤ n * b := by nlinarith
        rw [List.length_drop, hchunks_len]
        omega
      rw [List.drop_append_of_le_length (by rw [hchunks_len]; nlinarith),
        List.take_append_of_le_length hblen]
      exact take_drop_flatMap_const n b _
        (fun j hj => length_binaryWord ((hps_lt j hj).trans_lt (lt_two_pow_chunkBits n))) i hi_n
    rw [List.append_assoc] at hdrop1
    rw [hdrop1, binaryValue_binaryWord,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma flagSigns_encodeFlagLists {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ps : List ℕ) (hps_lt : ∀ i < n, ps.getD i 0 ≤ n)
    (sgs : List Bool) (hsgs_len : sgs.length = n)
    (hsgs1 : k = 1 → sgs = [true] ++ List.replicate (n - 1) false) :
    flagSigns n (encodeFlagLists n k ps sgs) = sgs := by
  by_cases hk : k = 1
  · subst hk
    unfold flagSigns
    dsimp only
    rw [encodeFlagLists_one]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
    exact (hsgs1 rfl).symm
  · unfold flagSigns encodeFlagLists
    dsimp only
    have hbeq : (k == 1) = false := beq_false_of_ne hk
    have hk_pow : k < 2 ^ chunkBits n := hkn.trans_lt (lt_two_pow_chunkBits n)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.append_assoc, List.headD_cons]
    set b := chunkBits n
    have hchunks_len :
        ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)).length = n * b :=
      length_encodeFlagLists_chunks hps_lt
    have hpre_len :
        ((true :: binaryWord b k) ++
          ((List.range n).flatMap fun j => binaryWord b (ps.getD j 0))).length = 1 + b + n * b := by
      simp only [List.length_append, List.length_cons, length_binaryWord hk_pow, hchunks_len]
      omega
    have hdrop_sgs : (true :: (binaryWord b k ++
        (((List.range n).flatMap fun j => binaryWord b (ps.getD j 0)) ++
          ((List.range n).map fun j => sgs.getD j false)))).drop (1 + b + n * b) =
        ((List.range n).map fun j => sgs.getD j false) := by
      rw [← List.cons_append, ← List.append_assoc, ← hpre_len,
        List.drop_append, List.drop_eq_nil_of_le (le_refl _), Nat.sub_self,
        List.drop_zero, List.nil_append]
    rw [hdrop_sgs, List.take_of_length_le (by simp)]
    refine List.ext_getElem (by simp [hsgs_len]) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma psOfPerm_getD_le {n : ℕ} (v : TuckerVertex n) (i : ℕ) :
    (psOfPerm n v.perm).getD i 0 ≤ n := by
  rw [getD_psOfPerm]
  by_cases h1 : i < n
  · by_cases h2 : i < v.m + 1
    · simp only [h1, h2, ↓reduceDIte]
      exact le_trans (Nat.le_of_lt (v.perm ⟨i, h2⟩).isLt) v.hm
    · simp only [h1, h2, ↓reduceDIte]
      omega
  · simp only [h1, ↓reduceDIte]
    omega

private lemma flagDim_encodeTuckerVertex {n : ℕ} (v : TuckerVertex n) :
    flagDim n (encodeTuckerVertex v) = v.m + 1 :=
  flagDim_encodeFlagLists (by omega) v.hm _ _

private lemma flagPerm_encodeTuckerVertex {n : ℕ} (v : TuckerVertex n) :
    flagPerm n (encodeTuckerVertex v) = psOfPerm n v.perm := by
  refine flagPerm_encodeFlagLists (by omega) v.hm (psOfPerm n v.perm) (length_psOfPerm n v.perm)
    (fun i _ => psOfPerm_getD_le v i) (fun h => ?_) (sgsOfSgn n v.sgn)
  have hm0 : v.m = 0 := by omega
  refine List.ext_getElem (by simp [length_psOfPerm]) fun i hi _ => ?_
  rw [length_psOfPerm] at hi
  simp only [psOfPerm, List.getElem_map, List.getElem_range, List.getElem_replicate]
  split_ifs with h1
  · have := (v.perm ⟨i, h1⟩).isLt
    omega
  · rfl

private lemma flagSigns_encodeTuckerVertex {n : ℕ} (v : TuckerVertex n) :
    flagSigns n (encodeTuckerVertex v) = sgsOfSgn n v.sgn := by
  refine flagSigns_encodeFlagLists (by omega) v.hm (psOfPerm n v.perm)
    (fun i _ => psOfPerm_getD_le v i) _ (length_sgsOfSgn n v.sgn) fun h => ?_
  have hm0 : v.m = 0 := by omega
  refine List.ext_getElem (by simp [length_sgsOfSgn]; have := v.hm; omega) fun i hi _ => ?_
  rw [length_sgsOfSgn] at hi
  simp only [sgsOfSgn, List.getElem_map, List.getElem_range, List.singleton_append]
  cases i with
  | zero =>
    have hlt : 0 < v.m + 1 := by omega
    simp only [hlt, ↓reduceDIte, List.getElem_cons_zero]
    have hs := v.hsgn
    have heq : (⟨0, hlt⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext (by omega)
    rw [heq]
    exact hs
  | succ j =>
    have hnot : ¬ (j + 1 < v.m + 1) := by omega
    simp only [hnot, ↓reduceDIte, List.getElem_cons_succ, List.getElem_replicate]

private lemma isValidFlagBits_encodeTuckerVertex {n : ℕ} (v : TuckerVertex n) :
    isValidFlagBits n (encodeTuckerVertex v) = true := by
  unfold isValidFlagBits
  rw [flagDim_encodeTuckerVertex, flagPerm_encodeTuckerVertex, flagSigns_encodeTuckerVertex]
  have hlen : (encodeTuckerVertex v).length = 1 + chunkBits n + n * chunkBits n + n :=
    length_encodeFlagLists _ _ _ _ (lt_of_le_of_lt v.hm (lt_two_pow_chunkBits n)) fun i _ =>
      (psOfPerm_getD_le v i).trans_lt (lt_two_pow_chunkBits n)
  have hs_last : (sgsOfSgn n v.sgn).getD (v.m + 1 - 1) false = true := by
    have hm_n : v.m + 1 - 1 < n := by have := v.hm; omega
    have hm_m : v.m + 1 - 1 < v.m + 1 := by omega
    rw [getD_sgsOfSgn]
    simp only [hm_n, hm_m, ↓reduceDIte]
    simpa [Fin.last] using v.hsgn
  have hchk1 : ((List.range (v.m + 1)).all fun i =>
      decide (min n ((psOfPerm n v.perm).getD i 0) + 1 ≤ v.m + 1) &&
      ((List.range i).all fun j =>
        decide ((psOfPerm n v.perm).getD j 0 ≠ (psOfPerm n v.perm).getD i 0))) = true := by
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro i hi
    have hi_n : i < n := lt_of_lt_of_le hi v.hm
    rw [getD_psOfPerm]
    simp only [hi_n, hi, ↓reduceDIte]
    refine ⟨by have := (v.perm ⟨i, hi⟩).isLt; omega, fun j hj => ?_⟩
    have hj' : j < v.m + 1 := hj.trans hi
    rw [getD_psOfPerm]
    simp only [lt_of_lt_of_le hj' v.hm, hj', ↓reduceDIte]
    intro heq
    have : j = i := congrArg Fin.val (v.perm.injective (Fin.ext heq))
    omega
  have hchk2 : ((List.range n).all fun i =>
      if decide (i < v.m + 1) then true
      else decide ((psOfPerm n v.perm).getD i 0 = 0) &&
        !((sgsOfSgn n v.sgn).getD i false)) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro i hi
    by_cases hik : i < v.m + 1
    · simp [hik]
    · simp only [hik, decide_false, Bool.false_eq_true, ↓reduceIte, getD_psOfPerm, getD_sgsOfSgn,
        hi, ↓reduceDIte]
      simp
  simp only [hlen, decide_true, Bool.true_and, hs_last, hchk1, hchk2]
  have h1 : 1 ≤ v.m + 1 := by omega
  have h2 : v.m + 1 ≤ n := v.hm
  have henc : (encodeTuckerVertex v ==
      encodeFlagLists n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn)) = true :=
    beq_iff_eq.mpr rfl
  simp [h1, h2, henc]

private lemma list_map_range_eq_of_getD {α : Type} (n : ℕ) (l : List α) (d : α) (hl : l.length = n)
    (f : ℕ → α) (hf : ∀ i < n, f i = l.getD i d) :
    (List.range n).map f = l := by
  refine List.ext_getElem (by simp [hl]) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, hf i hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

private lemma exists_tuckerVertex_of_isValidFlagBits {n : ℕ} {w : List Bool}
    (hw : isValidFlagBits n w = true) :
    ∃ v : TuckerVertex n, encodeTuckerVertex v = w := by
  unfold isValidFlagBits at hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨hlen_w, hk1⟩, hkn⟩, hchk1⟩, hchk2⟩, hlast⟩, henc⟩
  set k := flagDim n w
  set ps := flagPerm n w
  set sgs := flagSigns n w
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm_le : m + 1 ≤ n := by omega
  have hps_lt : ∀ i : Fin (m + 1), ps.getD i.val 0 < m + 1 := fun i => by
    have hmem := (hchk1 i.val (by omega)).1
    omega
  have hp_inj : Function.Injective (fun i : Fin (m + 1) =>
      (⟨ps.getD i.val 0, hps_lt i⟩ : Fin (m + 1))) := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hij | hji
    · exact (hchk1 j.val (by omega)).2 i.val hij (congrArg Fin.val heq)
    · exact (hchk1 i.val (by omega)).2 j.val hji (congrArg Fin.val heq).symm
  let perm : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective (fun i => ⟨ps.getD i.val 0, hps_lt i⟩)
      (Finite.injective_iff_bijective.mp hp_inj)
  let sgn : Fin (m + 1) → Bool := fun i => sgs.getD i.val false
  have hsgn : sgn (Fin.last m) = true := by
    dsimp only [sgn, Fin.last]
    have hkm : k - 1 = m := by omega
    rw [← hkm]
    exact hlast
  let v : TuckerVertex n := ⟨m, hm_le, perm, sgn, hsgn⟩
  refine ⟨v, ?_⟩
  have hps_len : ps.length = n := by
    dsimp only [ps, flagPerm]
    split_ifs <;> simp
  have hsgs_len : sgs.length = n := by
    dsimp only [sgs, flagSigns]
    split_ifs
    · rw [List.length_take, List.length_drop, hlen_w]
      omega
    · simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hps_eq : psOfPerm n v.perm = ps :=
    list_map_range_eq_of_getD n ps 0 hps_len _ fun i hi => by
      split_ifs with him
      · rfl
      · have h0 := hchk2 i hi
        have hik : ¬ (i < k) := by rw [hm]; exact him
        simp only [hik, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h0
        exact h0.1.symm
  have hsgs_eq : sgsOfSgn n v.sgn = sgs :=
    list_map_range_eq_of_getD n sgs false hsgs_len _ fun i hi => by
      split_ifs with him
      · rfl
      · have h0 := hchk2 i hi
        have hik : ¬ (i < k) := by rw [hm]; exact him
        simp only [hik, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h0
        exact h0.2.symm
  dsimp only [encodeTuckerVertex, v]
  rw [hps_eq, hsgs_eq, ← hm]
  exact henc.symm

private def rootTuckerVertex (n : ℕ) (hn : 1 ≤ n) : TuckerVertex n where
  m := 0
  hm := hn
  perm := Equiv.refl _
  sgn := fun _ => true
  hsgn := rfl

private lemma zeroVertex_eq_encodeTuckerVertex (inst : OctahedralTuckerInstance) :
    zeroVertex (tuckerVertexWidth inst) =
      encodeTuckerVertex (rootTuckerVertex (inst.dim + 2) (by omega)) := by
  simp only [zeroVertex, encodeTuckerVertex, encodeFlagLists, rootTuckerVertex, tuckerVertexWidth,
    chunkBits]
  rfl

/-! ### Semantic bridge from `TuckerVertex` flags to `OctahedralTucker` -/

private def embedVec (n k : ℕ) (x : Fin k → Option Bool) : Fin n → Option Bool :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else none

private lemma embedVec_ne_zero {n k : ℕ} (hk : k ≤ n) {x : Fin k → Option Bool}
    (hx : x ≠ fun _ => none) : embedVec n k x ≠ fun _ => none := by
  intro h
  apply hx
  funext i
  have hi := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  simpa [embedVec, i.isLt] using hi

private lemma embedVec_mono {n k : ℕ} {x y : Fin k → Option Bool}
    (hxy : ∀ i, x i ≠ none → x i = y i) :
    ∀ c : Fin n, embedVec n k x c ≠ none → embedVec n k x c = embedVec n k y c := by
  intro c hc
  by_cases hck : c.val < k
  · simp only [embedVec, hck, ↓reduceDIte] at hc ⊢
    exact hxy ⟨c.val, hck⟩ hc
  · simp only [embedVec, hck, ↓reduceDIte] at hc
    exact absurd rfl hc

private lemma flagVecBits_eq_encodeSignVec {n : ℕ} (v : TuckerVertex n) (r : Fin (v.m + 1)) :
    flagVecBits n (v.m + 1) r.val (psOfPerm n v.perm) (sgsOfSgn n v.sgn) =
      encodeSignVec n (embedVec n (v.m + 1) (flagVec v.perm v.sgn r)) := by
  rw [flagVecBits, encodeSignVec]
  refine List.flatMap_congr fun c hc => ?_
  rw [List.mem_range] at hc
  simp only [hc, ↓reduceDIte, embedVec]
  by_cases hck : c < v.m + 1
  · simp only [hck, ↓reduceDIte, decide_true, Bool.true_and, flagVec_apply]
    have hany_iff : ((List.range (r.val + 1)).any fun q =>
        decide ((psOfPerm n v.perm).getD q 0 = c)) = true ↔
        (v.perm.symm ⟨c, hck⟩).val ≤ r.val := by
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨q, hqr, hq⟩
        have hqn : q < n := lt_of_lt_of_le (by omega) v.hm
        have hqk : q < v.m + 1 := by omega
        rw [getD_psOfPerm] at hq
        simp only [hqn, hqk, ↓reduceDIte] at hq
        have hpeq : v.perm ⟨q, hqk⟩ = ⟨c, hck⟩ := Fin.ext hq
        have hsymm : v.perm.symm ⟨c, hck⟩ = ⟨q, hqk⟩ :=
          v.perm.injective (by simp [hpeq])
        rw [hsymm]; exact Nat.le_of_lt_succ hqr
      · intro hle
        refine ⟨(v.perm.symm ⟨c, hck⟩).val, Nat.lt_succ_of_le hle, ?_⟩
        have hqn : (v.perm.symm ⟨c, hck⟩).val < n :=
          lt_of_lt_of_le (v.perm.symm ⟨c, hck⟩).isLt v.hm
        rw [getD_psOfPerm]
        simp only [hqn, (v.perm.symm ⟨c, hck⟩).isLt, ↓reduceDIte, Fin.eta,
          Equiv.apply_symm_apply]
    by_cases hle : (v.perm.symm ⟨c, hck⟩).val ≤ r.val
    · have hany : ((List.range (r.val + 1)).any fun q =>
          decide ((psOfPerm n v.perm).getD q 0 = c)) = true := hany_iff.2 hle
      simp only [hany, ↓reduceIte, hle, getD_sgsOfSgn, hc, hck, ↓reduceDIte]
    · have hany : ((List.range (r.val + 1)).any fun q =>
          decide ((psOfPerm n v.perm).getD q 0 = c)) = false := by
        cases h : ((List.range (r.val + 1)).any fun q =>
          decide ((psOfPerm n v.perm).getD q 0 = c))
        · rfl
        · exact absurd (hany_iff.1 h) hle
      simp only [hany, Bool.false_eq_true, ↓reduceIte, hle]
  · simp [hck]

private def vertexLam (inst : OctahedralTuckerInstance) (k : ℕ)
    (x : Fin k → Option Bool) : ℤ :=
  inst.label (embedVec (inst.dim + 2) k x)

private def vertexFlagLam (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (r : Fin (v.m + 1)) : ℤ :=
  vertexLam inst (v.m + 1) (flagVec v.perm v.sgn r)

private lemma vertexFlagLam_ne_zero (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (r : Fin (v.m + 1)) :
    vertexFlagLam inst v r ≠ 0 :=
  inst.label_ne_zero _

private lemma flagMags_getD (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (r : ℕ) :
    (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn)).getD r 0 =
      if hr : r < v.m + 1 then (vertexFlagLam inst v ⟨r, hr⟩).natAbs else 0 := by
  by_cases hr : r < v.m + 1
  · simp only [flagMags, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hr, Option.map_some, Option.getD_some, hr, ↓reduceDIte]
    rw [flagVecBits_eq_encodeSignVec v ⟨r, hr⟩]
    simp only [vertexFlagLam, vertexLam, OctahedralTuckerInstance.label]
    split_ifs <;> simp
  · have hlen : (flagMags inst (inst.dim + 2) (v.m + 1)
        (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)).length ≤ r := by
      simp [flagMags]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    simp only [hr, ↓reduceDIte]

private lemma flagLabSigns_getD (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (r : ℕ) :
    (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn)).getD r false =
      if hr : r < v.m + 1 then decide (0 < vertexFlagLam inst v ⟨r, hr⟩) else false := by
  by_cases hr : r < v.m + 1
  · simp only [flagLabSigns, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hr, Option.map_some, Option.getD_some, hr, ↓reduceDIte]
    rw [flagVecBits_eq_encodeSignVec v ⟨r, hr⟩]
    have hm := labelMagUnary_pos inst (encodeSignVec (inst.dim + 2)
      (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn ⟨r, hr⟩)))
    simp only [vertexFlagLam, vertexLam, OctahedralTuckerInstance.label]
    by_cases hls : labelSignBits inst (encodeSignVec (inst.dim + 2)
        (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn ⟨r, hr⟩))) = true <;>
      simp [hls, hm]
  · have hlen : (flagLabSigns inst (inst.dim + 2) (v.m + 1)
        (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)).length ≤ r := by
      simp [flagLabSigns]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    simp only [hr, ↓reduceDIte]

private lemma list_filter_range_length_eq_finset_card {n : ℕ} (p : ℕ → Bool)
    (q : Fin n → Prop) [DecidablePred q] (hpq : ∀ i : Fin n, p i.val = true ↔ q i) :
    ((List.range n).filter p).length = (Finset.univ.filter q).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  refine Finset.card_bij
    (fun j hj => ⟨j, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact hj.1⟩)
    (fun j hj => by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hpq ⟨j, hj.1⟩).1 hj.2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i hi => ⟨i.val, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, i.isLt, true_and]
      exact (hpq i).2 (Finset.mem_filter.1 hi).2, rfl⟩)

private lemma altSkipRank_eq_card_succAbove (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (skip : Fin (v.m + 1)) (q : Fin v.m) :
    altSkipRank (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        skip.val (skip.succAbove q).val =
      (Finset.univ.filter fun q' : Fin v.m =>
        (vertexFlagLam inst v (skip.succAbove q')).natAbs <
          (vertexFlagLam inst v (skip.succAbove q)).natAbs).card := by
  rw [altSkipRank, list_filter_range_length_eq_finset_card (q := fun j : Fin (v.m + 1) =>
      j ≠ skip ∧ (vertexFlagLam inst v j).natAbs <
        (vertexFlagLam inst v (skip.succAbove q)).natAbs)]
  · refine (Finset.card_bij (fun q' _ => skip.succAbove q') ?_ ?_ ?_).symm
    · intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      exact ⟨Fin.succAbove_ne skip q', hq'⟩
    · intro _ _ _ _ h
      exact Fin.succAbove_right_injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hj.1
      exact ⟨q', Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
  · intro j
    simp only [Bool.and_eq_true, decide_eq_true_eq, flagMags_getD, j.isLt,
      (skip.succAbove q).isLt, ↓reduceDIte, Fin.eta, Fin.ne_iff_vne]

private lemma altSkipRank_eq_card_full (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (i : Fin (v.m + 1)) :
    altSkipRank (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (v.m + 1) i.val =
      (Finset.univ.filter fun j : Fin (v.m + 1) =>
        (vertexFlagLam inst v j).natAbs < (vertexFlagLam inst v i).natAbs).card := by
  rw [altSkipRank]
  refine list_filter_range_length_eq_finset_card _ _ fun j => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, flagMags_getD, j.isLt, i.isLt,
    ↓reduceDIte, Fin.eta]
  exact and_iff_right (Nat.ne_of_lt j.isLt)

private lemma isAltSkipping_iff_succAbove (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (skip : Fin (v.m + 1)) :
    isAltSkipping true (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        skip.val = true ↔
      IsAltSeq true (vertexFlagLam inst v ∘ skip.succAbove) := by
  let mags := flagMags inst (inst.dim + 2) (v.m + 1)
    (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)
  let lsgs := flagLabSigns inst (inst.dim + 2) (v.m + 1)
    (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)
  have hzero : ∀ q : Fin v.m, vertexFlagLam inst v (skip.succAbove q) ≠ 0 :=
    fun _ => vertexFlagLam_ne_zero inst v _
  change _ ↔ IsAltSeq true fun q => vertexFlagLam inst v (skip.succAbove q)
  rw [isAltSeq_iff_rank true hzero]
  change isAltSkipping true (v.m + 1) mags lsgs skip.val = true ↔ _
  simp only [isAltSkipping, List.all_eq_true, List.mem_range]
  constructor
  · intro hall
    refine ⟨fun q₁ q₂ hne heq => ?_, fun q => ?_⟩
    · have h1 := hall (skip.succAbove q₁).val (skip.succAbove q₁).isLt
      have hne_s : ((skip.succAbove q₁).val == skip.val) = false :=
        beq_false_of_ne (Fin.val_ne_of_ne (Fin.succAbove_ne skip q₁))
      simp only [hne_s, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
      have h2 := List.all_eq_true.1 h1.1.2 (skip.succAbove q₂).val
        (List.mem_range.2 (skip.succAbove q₂).isLt)
      have hne_s2 : ((skip.succAbove q₂).val == skip.val ||
          (skip.succAbove q₂).val == (skip.succAbove q₁).val) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨Fin.val_ne_of_ne (Fin.succAbove_ne skip q₂),
          fun h => hne (Fin.succAbove_right_injective (Fin.ext h.symm))⟩
      simp only [hne_s2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
      rw [flagMags_getD, flagMags_getD] at h2
      simp only [(skip.succAbove q₁).isLt, (skip.succAbove q₂).isLt, ↓reduceDIte] at h2
      exact h2 heq
    · have h1 := hall (skip.succAbove q).val (skip.succAbove q).isLt
      have hne_s : ((skip.succAbove q).val == skip.val) = false :=
        beq_false_of_ne (Fin.val_ne_of_ne (Fin.succAbove_ne skip q))
      simp only [hne_s, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
      have hrank := h1.2
      rw [flagLabSigns_getD, altSkipRank_eq_card_succAbove] at hrank
      simpa only [(skip.succAbove q).isLt, ↓reduceDIte] using hrank
  · rintro ⟨hinj, hrank⟩ i hi
    split_ifs with hiskip
    · rfl
    · have hne : (⟨i, hi⟩ : Fin (v.m + 1)) ≠ skip := fun h => by
        rw [Fin.ext_iff] at h
        exact hiskip (beq_iff_eq.2 h)
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
      have hpos : 0 < mags.getD i 0 := by
        rw [flagMags_getD]
        simp only [hi, ↓reduceDIte]
        exact Int.natAbs_pos.2 (vertexFlagLam_ne_zero _ _ _)
      have hdistinct : ∀ j < v.m + 1,
          (if j == skip.val || j == i then true else decide (mags.getD i 0 ≠ mags.getD j 0)) =
            true := by
        intro j hj
        split_ifs with hji
        · rfl
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hji
          obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq
            (show (⟨j, hj⟩ : Fin (v.m + 1)) ≠ skip from fun h => hji.1 (congrArg Fin.val h))
          have hqq : q ≠ q' := fun h => hji.2 (by
            have h1 := congrArg Fin.val hq
            have h2 := congrArg Fin.val hq'
            rw [h] at h1
            exact h2.symm.trans h1)
          simp only [decide_eq_true_eq, mags, flagMags_getD, hi, hj, ↓reduceDIte]
          have := hinj q q' hqq
          rwa [hq, hq'] at this
      have hsgn_eq : lsgs.getD i false = altSign true (altSkipRank (v.m + 1) mags skip.val i) := by
        rw [flagLabSigns_getD, show i = (skip.succAbove q).val from (congrArg Fin.val hq).symm,
          altSkipRank_eq_card_succAbove]
        simp only [(skip.succAbove q).isLt, ↓reduceDIte, Fin.eta]
        exact hrank q
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨decide_eq_true hpos,
        List.all_eq_true.2 fun j hj => hdistinct j (List.mem_range.1 hj)⟩,
        beq_iff_eq.2 hsgn_eq⟩

private lemma isAltSkipping_iff_full (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (startPos : Bool) :
    isAltSkipping startPos (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (v.m + 1) = true ↔
      IsAltSeq startPos (vertexFlagLam inst v) := by
  let mags := flagMags inst (inst.dim + 2) (v.m + 1)
    (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)
  let lsgs := flagLabSigns inst (inst.dim + 2) (v.m + 1)
    (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)
  rw [isAltSeq_iff_rank startPos (vertexFlagLam_ne_zero inst v)]
  change isAltSkipping startPos (v.m + 1) mags lsgs (v.m + 1) = true ↔ _
  simp only [isAltSkipping, List.all_eq_true, List.mem_range]
  constructor
  · intro hall
    refine ⟨fun i j hij heq => ?_, fun i => ?_⟩
    · have h1 := hall i.val i.isLt
      have hne_s : (i.val == v.m + 1) = false := beq_false_of_ne (by omega)
      simp only [hne_s, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
      have h2 := List.all_eq_true.1 h1.1.2 j.val (List.mem_range.2 j.isLt)
      have hne_s2 : (j.val == v.m + 1 || j.val == i.val) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by omega, fun h => hij (Fin.ext h.symm)⟩
      simp only [hne_s2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
      rw [flagMags_getD, flagMags_getD] at h2
      simp only [i.isLt, j.isLt, ↓reduceDIte] at h2
      exact h2 heq
    · have h1 := hall i.val i.isLt
      have hne_s : (i.val == v.m + 1) = false := beq_false_of_ne (by omega)
      simp only [hne_s, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
      have hrank := h1.2
      rw [flagLabSigns_getD, altSkipRank_eq_card_full] at hrank
      simpa only [i.isLt, ↓reduceDIte] using hrank
  · rintro ⟨hinj, hrank⟩ i hi
    have hne_s : (i == v.m + 1) = false := beq_false_of_ne (by omega)
    simp only [hne_s, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    refine ⟨⟨?_, List.all_eq_true.2 fun j hj => ?_⟩, ?_⟩
    · simp only [decide_eq_true_eq, mags, flagMags_getD, hi, ↓reduceDIte]
      exact Int.natAbs_pos.2 (vertexFlagLam_ne_zero _ _ _)
    · rw [List.mem_range] at hj
      split_ifs with hji
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hji
        simp only [decide_eq_true_eq, mags, flagMags_getD, hi, hj, ↓reduceDIte]
        exact hinj ⟨i, hi⟩ ⟨j, hj⟩ fun h => hji.2 (congrArg Fin.val h).symm
    · simp only [beq_iff_eq, lsgs, flagLabSigns_getD, hi, ↓reduceDIte]
      have hrank_i := hrank ⟨i, hi⟩
      rw [← altSkipRank_eq_card_full inst v ⟨i, hi⟩] at hrank_i
      exact hrank_i

/-! ### Involution, degree `≤ 2`, parity, and `Leaf`/`PPA`/`TFNP` reduction -/

private def swapVertex {n : ℕ} (v : TuckerVertex n) {r : ℕ} (hr : r < v.m) : TuckerVertex n where
  m := v.m
  hm := v.hm
  perm := v.perm * Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩
  sgn := v.sgn
  hsgn := v.hsgn

private def flipVertex {n : ℕ} (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) : TuckerVertex n where
  m := v.m
  hm := v.hm
  perm := v.perm
  sgn := Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m))))
  hsgn := by rw [Function.update_of_ne hne.symm]; exact v.hsgn

private noncomputable def downVertex {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) : TuckerVertex n where
  m := v.m - 1
  hm := by have := v.hm; omega
  perm := Equiv.ofBijective
    (fun j : Fin (v.m - 1 + 1) => ⟨(v.perm ⟨j.val, by omega⟩).val, by
      have hjne : (⟨j.val, by omega⟩ : Fin (v.m + 1)) ≠ Fin.last v.m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hpne : v.perm ⟨j.val, by omega⟩ ≠ Fin.last v.m := fun h =>
        hjne (v.perm.injective (h.trans hlast.symm))
      have := (v.perm ⟨j.val, by omega⟩).isLt
      have : (v.perm ⟨j.val, by omega⟩).val ≠ v.m := fun h => hpne (Fin.ext h)
      omega⟩)
    (Finite.injective_iff_bijective.mp fun j₁ j₂ heq => by
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have hp : v.perm ⟨j₁.val, by omega⟩ = v.perm ⟨j₂.val, by omega⟩ := Fin.ext hval
      have hval' : (⟨j₁.val, by omega⟩ : Fin (v.m + 1)).val =
          (⟨j₂.val, by omega⟩ : Fin (v.m + 1)).val := congrArg Fin.val (v.perm.injective hp)
      exact Fin.ext hval')
  sgn := fun j =>
    if v.sgn ⟨v.m - 1, by omega⟩ then v.sgn ⟨j.val, by omega⟩ else !(v.sgn ⟨j.val, by omega⟩)
  hsgn := by
    have hlast_eq : (Fin.last (v.m - 1) : Fin (v.m - 1 + 1)).val = v.m - 1 := rfl
    simp only [hlast_eq]
    cases v.sgn ⟨v.m - 1, by omega⟩ <;> simp

private noncomputable def upVertex {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n)
    (posAlt : Bool) : TuckerVertex n where
  m := v.m + 1
  hm := by omega
  perm := Equiv.ofBijective
    (fun j : Fin (v.m + 2) =>
      if h : j.val < v.m + 1 then ⟨(v.perm ⟨j.val, h⟩).val, by omega⟩ else Fin.last (v.m + 1))
    (Finite.injective_iff_bijective.mp fun j₁ j₂ heq => by
      by_cases h1 : j₁.val < v.m + 1 <;> by_cases h2 : j₂.val < v.m + 1
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have hval' : (⟨j₁.val, h1⟩ : Fin (v.m + 1)).val =
            (⟨j₂.val, h2⟩ : Fin (v.m + 1)).val := congrArg Fin.val (v.perm.injective (Fin.ext hval))
        exact Fin.ext hval'
      · simp only [h1, h2, ↓reduceDIte] at heq
        have := (v.perm ⟨j₁.val, h1⟩).isLt
        have hval := congrArg Fin.val heq
        simp only [Fin.val_last] at hval
        omega
      · simp only [h1, h2, ↓reduceDIte] at heq
        have := (v.perm ⟨j₂.val, h2⟩).isLt
        have hval := congrArg Fin.val heq
        simp only [Fin.val_last] at hval
        omega
      · exact Fin.ext (by omega))
  sgn := fun j =>
    if h : j.val < v.m + 1 then (if posAlt then v.sgn ⟨j.val, h⟩ else !(v.sgn ⟨j.val, h⟩))
    else true
  hsgn := by simp [Fin.last]

@[simp]
private lemma swapVertex_m {n : ℕ} (v : TuckerVertex n) {r : ℕ} (hr : r < v.m) :
    (swapVertex v hr).m = v.m := rfl

private lemma swapVertex_perm_val {n : ℕ} (v : TuckerVertex n) {r : ℕ} (hr : r < v.m)
    {i : ℕ} (hi1 : i < (swapVertex v hr).m + 1) (hi2 : i < v.m + 1) :
    ((swapVertex v hr).perm ⟨i, hi1⟩).val =
      (v.perm (Equiv.swap ⟨r, by omega⟩ ⟨r + 1, by omega⟩ ⟨i, hi2⟩)).val := by
  dsimp [swapVertex]; rfl

@[simp]
private lemma flipVertex_m {n : ℕ} (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) : (flipVertex v hne).m = v.m := rfl

private lemma flipVertex_sgn_apply {n : ℕ} (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m)
    {i : ℕ} (hi1 : i < (flipVertex v hne).m + 1) (hi2 : i < v.m + 1) :
    (flipVertex v hne).sgn ⟨i, hi1⟩ =
      if (⟨i, hi2⟩ : Fin (v.m + 1)) = v.perm (Fin.last v.m) then
        !(v.sgn (v.perm (Fin.last v.m)))
      else v.sgn ⟨i, hi2⟩ := by
  change Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m))))
      ⟨i, hi2⟩ = _
  by_cases heq : (⟨i, hi2⟩ : Fin (v.m + 1)) = v.perm (Fin.last v.m)
  · simp only [heq, Function.update_self, ↓reduceIte]
  · simp only [Function.update_of_ne heq, heq, ↓reduceIte]

@[simp]
private lemma downVertex_m {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    (downVertex v hm hlast).m = v.m - 1 := rfl

private lemma downVertex_perm_val {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m)
    {i : ℕ} (hi1 : i < (downVertex v hm hlast).m + 1) (hi2 : i < v.m + 1) :
    ((downVertex v hm hlast).perm ⟨i, hi1⟩).val = (v.perm ⟨i, hi2⟩).val := by
  dsimp [downVertex]; rfl

private lemma downVertex_sgn_apply {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m)
    {i : ℕ} (hi1 : i < (downVertex v hm hlast).m + 1) (hi2 : i < v.m + 1) :
    (downVertex v hm hlast).sgn ⟨i, hi1⟩ =
      if v.sgn ⟨v.m - 1, by omega⟩ then v.sgn ⟨i, hi2⟩ else !(v.sgn ⟨i, hi2⟩) := by
  dsimp [downVertex]

@[simp]
private lemma upVertex_m {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    (upVertex v hlt posAlt).m = v.m + 1 := rfl

private lemma upVertex_perm_val {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool)
    {i : ℕ} (hi1 : i < (upVertex v hlt posAlt).m + 1) :
    ((upVertex v hlt posAlt).perm ⟨i, hi1⟩).val =
      if h : i < v.m + 1 then (v.perm ⟨i, h⟩).val else v.m + 1 := by
  change (if h : i < v.m + 1 then (⟨(v.perm ⟨i, h⟩).val, by omega⟩ : Fin (v.m + 2))
    else Fin.last (v.m + 1)).val = _
  split_ifs <;> rfl

private lemma upVertex_sgn_apply {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool)
    {i : ℕ} (hi1 : i < (upVertex v hlt posAlt).m + 1) :
    (upVertex v hlt posAlt).sgn ⟨i, hi1⟩ =
      if h : i < v.m + 1 then (if posAlt then v.sgn ⟨i, h⟩ else !(v.sgn ⟨i, h⟩)) else true := by
  dsimp [upVertex]

private lemma swapInList_psOfPerm {n : ℕ} (v : TuckerVertex n) {r : ℕ} (hr : r < v.m) :
    swapInList (psOfPerm n v.perm) r = psOfPerm n (swapVertex v hr).perm := by
  refine List.ext_getElem (by simp [swapInList, psOfPerm])
    fun i hi _ => ?_
  simp only [swapInList, List.length_map, List.length_range, length_psOfPerm] at hi
  unfold swapInList
  simp only [length_psOfPerm, List.getElem_map, List.getElem_range, getD_psOfPerm]
  simp only [psOfPerm, List.getElem_map, List.getElem_range]
  by_cases hir : i = r
  · subst hir
    have hr1_n : i + 1 < n := by have := v.hm; omega
    have hr1_m : i + 1 < v.m + 1 := by omega
    have hr_m : i < v.m + 1 := by omega
    have hr_m' : i < (swapVertex v hr).m + 1 := hr_m
    simp only [beq_self_eq_true, ↓reduceIte, hr1_n, hr1_m, hr_m', ↓reduceDIte]
    rw [swapVertex_perm_val v hr hr_m' hr_m, Equiv.swap_apply_left]
  · have hir_b : (i == r) = false := beq_false_of_ne hir
    simp only [hir_b, Bool.false_eq_true, ↓reduceIte]
    by_cases hir1 : i = r + 1
    · subst hir1
      have hr_n : r < n := by have := v.hm; omega
      have hr_m : r < v.m + 1 := by omega
      have hr1_m : r + 1 < v.m + 1 := by omega
      have hr1_m' : r + 1 < (swapVertex v hr).m + 1 := hr1_m
      simp only [beq_self_eq_true, ↓reduceIte, hr_n, hr_m, hr1_m', ↓reduceDIte]
      rw [swapVertex_perm_val v hr hr1_m' hr1_m, Equiv.swap_apply_right]
    · have hir1_b : (i == r + 1) = false := beq_false_of_ne hir1
      simp only [hir1_b, Bool.false_eq_true, ↓reduceIte, hi, ↓reduceDIte]
      by_cases him : i < v.m + 1
      · have him' : i < (swapVertex v hr).m + 1 := him
        simp only [him, him', ↓reduceDIte]
        rw [swapVertex_perm_val v hr him' him]
        have hne1 : (⟨i, him⟩ : Fin (v.m + 1)) ≠ ⟨r, by omega⟩ := fun h => hir (congrArg Fin.val h)
        have hne2 : (⟨i, him⟩ : Fin (v.m + 1)) ≠ ⟨r + 1, by omega⟩ := fun h =>
          hir1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · have hnot' : ¬ (i < (swapVertex v hr).m + 1) := him
        simp only [him, hnot', ↓reduceDIte]

private lemma flipBitAt_sgsOfSgn {n : ℕ} (v : TuckerVertex n)
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) :
    flipBitAt (sgsOfSgn n v.sgn) (min n (v.perm (Fin.last v.m)).val) =
      sgsOfSgn n (flipVertex v hne).sgn := by
  have hmin : min n (v.perm (Fin.last v.m)).val = (v.perm (Fin.last v.m)).val :=
    Nat.min_eq_right (le_trans (Nat.le_of_lt (v.perm _).isLt) v.hm)
  rw [hmin]
  refine List.ext_getElem (by simp [flipBitAt, sgsOfSgn])
    fun i hi _ => ?_
  simp only [flipBitAt, List.length_map, List.length_range, length_sgsOfSgn] at hi
  unfold flipBitAt
  simp only [length_sgsOfSgn, List.getElem_map, List.getElem_range, getD_sgsOfSgn]
  simp only [sgsOfSgn, List.getElem_map, List.getElem_range]
  by_cases hieq : i = (v.perm (Fin.last v.m)).val
  · have hpm : (v.perm (Fin.last v.m)).val < v.m + 1 := (v.perm _).isLt
    have hpn : (v.perm (Fin.last v.m)).val < n := lt_of_lt_of_le hpm v.hm
    have hbeq : (i == (v.perm (Fin.last v.m)).val) = true := beq_iff_eq.mpr hieq
    have him : i < v.m + 1 := by omega
    have him' : i < (flipVertex v hne).m + 1 := him
    simp only [hbeq, ↓reduceIte, hpn, hpm, him', ↓reduceDIte, Fin.eta]
    rw [flipVertex_sgn_apply v hne him' him]
    have hfin : (⟨i, him⟩ : Fin (v.m + 1)) = v.perm (Fin.last v.m) := Fin.ext hieq
    simp only [hfin, ↓reduceIte]
  · have hbeq : (i == (v.perm (Fin.last v.m)).val) = false := beq_false_of_ne hieq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hi, ↓reduceDIte]
    by_cases him : i < v.m + 1
    · have him' : i < (flipVertex v hne).m + 1 := him
      simp only [him, him', ↓reduceDIte]
      rw [flipVertex_sgn_apply v hne him' him]
      have hne_i : (⟨i, him⟩ : Fin (v.m + 1)) ≠ v.perm (Fin.last v.m) := fun h =>
        hieq (congrArg Fin.val h)
      simp only [hne_i, ↓reduceIte]
    · have hnot' : ¬ (i < (flipVertex v hne).m + 1) := him
      simp only [him, hnot', ↓reduceDIte]

private lemma downPermList_psOfPerm {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    downPermList n (v.m + 1) (psOfPerm n v.perm) = psOfPerm n (downVertex v hm hlast).perm := by
  refine List.ext_getElem (by simp [downPermList, psOfPerm]) fun i hi _ => ?_
  simp only [downPermList, List.length_map, List.length_range] at hi
  unfold downPermList
  simp only [List.getElem_map, List.getElem_range, Nat.add_sub_cancel, getD_psOfPerm,
    hi, ↓reduceDIte]
  simp only [psOfPerm, List.getElem_map, List.getElem_range]
  by_cases hlt : i < v.m
  · have hdm : i < (downVertex v hm hlast).m + 1 := by rw [downVertex_m]; omega
    have hvm : i < v.m + 1 := by omega
    simp only [hlt, decide_true, ↓reduceIte, hvm, hdm, ↓reduceDIte]
    exact (downVertex_perm_val v hm hlast hdm hvm).symm
  · have hnot : ¬ (i < (downVertex v hm hlast).m + 1) := by rw [downVertex_m]; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]

private lemma downSignList_sgsOfSgn {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    downSignList n (v.m + 1) (sgsOfSgn n v.sgn) = sgsOfSgn n (downVertex v hm hlast).sgn := by
  refine List.ext_getElem (by simp [downSignList, sgsOfSgn]) fun i hi _ => ?_
  simp only [downSignList, List.length_map, List.length_range] at hi
  have hvm1_n : v.m - 1 < n := by have := v.hm; omega
  have hvm1_m : v.m - 1 < v.m + 1 := by omega
  have hfl : v.m + 1 - 2 = v.m - 1 := by omega
  unfold downSignList; dsimp only
  simp only [hfl, List.getElem_map, List.getElem_range, getD_sgsOfSgn, hvm1_n, hvm1_m, hi,
    ↓reduceDIte, Nat.add_sub_cancel]
  simp only [sgsOfSgn, List.getElem_map, List.getElem_range]
  by_cases hlt : i < v.m
  · have hdm : i < (downVertex v hm hlast).m + 1 := by rw [downVertex_m]; omega
    have hvm : i < v.m + 1 := by omega
    simp only [hlt, decide_true, ↓reduceIte, hdm, hvm, ↓reduceDIte]
    rw [downVertex_sgn_apply v hm hlast hdm hvm]
    by_cases hs : v.sgn ⟨v.m - 1, hvm1_m⟩ = true
    · simp [hs]
    · have hsf : v.sgn ⟨v.m - 1, hvm1_m⟩ = false := Bool.eq_false_iff.2 hs
      simp [hsf]
  · have hnot : ¬ (i < (downVertex v hm hlast).m + 1) := by rw [downVertex_m]; omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]

private lemma upList_map_eq {α : Type} {n m m' : ℕ} (hm' : m' = m + 1) (d : α) (f : ℕ → α)
    (g : Fin (m' + 1) → α) (lastVal : α)
    (h1 : ∀ i (_ : i < m + 1) (hi' : i < m' + 1), i < n → f i = g ⟨i, hi'⟩)
    (h2 : ∀ (hi' : m + 1 < m' + 1), m + 1 < n → lastVal = g ⟨m + 1, hi'⟩) :
    (List.range n).map
        (fun i => if decide (i < m + 1) then f i else if i == m + 1 then lastVal else d) =
      (List.range n).map (fun i => if h : i < m' + 1 then g ⟨i, h⟩ else d) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rcases lt_trichotomy i (m + 1) with h | rfl | h
  · have hi' : i < m' + 1 := by omega
    simp only [h, decide_true, ↓reduceIte, hi', ↓reduceDIte, h1 i h hi' hi]
  · have hi' : m + 1 < m' + 1 := by omega
    simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      hi', ↓reduceDIte, h2 hi' hi]
  · have hnot : ¬ (i < m + 1) := by omega
    have hnot2 : ¬ (i < m' + 1) := by omega
    have hne : (i == m + 1) = false := beq_false_of_ne (by omega)
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hne, hnot2, ↓reduceDIte]

private lemma upPermList_psOfPerm {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    upPermList n (v.m + 1) (psOfPerm n v.perm) = psOfPerm n (upVertex v hlt posAlt).perm := by
  unfold upPermList psOfPerm
  exact upList_map_eq (upVertex_m v hlt posAlt) 0 _
    (fun i => ((upVertex v hlt posAlt).perm i).val) (v.m + 1)
    (fun i hik hi' hi => by
      change (psOfPerm n v.perm).getD i 0 = _
      rw [getD_psOfPerm, upVertex_perm_val v hlt posAlt hi']
      simp only [hi, hik, ↓reduceDIte])
    (fun hi' _ => by
      rw [upVertex_perm_val v hlt posAlt hi']
      simp only [lt_irrefl, ↓reduceDIte])

private lemma upSignList_sgsOfSgn {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n) (posAlt : Bool) :
    upSignList n (v.m + 1) (sgsOfSgn n v.sgn) posAlt =
      sgsOfSgn n (upVertex v hlt posAlt).sgn := by
  unfold upSignList sgsOfSgn
  exact upList_map_eq (upVertex_m v hlt posAlt) false _ (upVertex v hlt posAlt).sgn true
    (fun i hik hi' hi => by
      change (if posAlt then (sgsOfSgn n v.sgn).getD i false
        else !((sgsOfSgn n v.sgn).getD i false)) = _
      rw [getD_sgsOfSgn, upVertex_sgn_apply v hlt posAlt hi']
      simp only [hi, hik, ↓reduceDIte])
    (fun hi' _ => by
      rw [upVertex_sgn_apply v hlt posAlt hi']
      simp only [lt_irrefl, ↓reduceDIte])

private lemma swapVertex_ridge {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) {r : ℕ} (hr : r < v.m) (j : Fin v.m) :
    embedVec (inst.dim + 2) (v.m + 1)
        (flagVec (swapVertex v hr).perm (swapVertex v hr).sgn
          ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j)) =
      embedVec (inst.dim + 2) (v.m + 1)
        (flagVec v.perm v.sgn ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j)) := by
  funext c
  dsimp only [embedVec]
  split_ifs with hck
  · simp only [swapVertex, flagVec_apply]
    have hsymm : ((v.perm * Equiv.swap (⟨r, by omega⟩ : Fin (v.m + 1)) ⟨r + 1, by omega⟩).symm
        ⟨c.val, hck⟩) =
        Equiv.swap (⟨r, by omega⟩ : Fin (v.m + 1)) ⟨r + 1, by omega⟩
          (v.perm.symm ⟨c.val, hck⟩) := by
      simp [Equiv.Perm.mul_def]
    rw [hsymm]
    have hneq : (⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j ≠ ⟨r, by omega⟩ :=
      Fin.succAbove_ne _ _
    have hneq_val : ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j).val ≠ r :=
      fun h => hneq (Fin.ext h)
    set q := ((⟨r, by omega⟩ : Fin (v.m + 1)).succAbove j).val
    have hiff : (Equiv.swap (⟨r, by omega⟩ : Fin (v.m + 1)) ⟨r + 1, by omega⟩
        (v.perm.symm ⟨c.val, hck⟩)).val ≤ q ↔ (v.perm.symm ⟨c.val, hck⟩).val ≤ q := by
      by_cases h1 : v.perm.symm ⟨c.val, hck⟩ = ⟨r, by omega⟩
      · rw [h1, Equiv.swap_apply_left]; dsimp; omega
      · by_cases h2 : v.perm.symm ⟨c.val, hck⟩ = ⟨r + 1, by omega⟩
        · rw [h2, Equiv.swap_apply_right]; dsimp; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  · rfl

private lemma flipVertex_ridge {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) (j : Fin v.m) :
    embedVec (inst.dim + 2) (v.m + 1)
        (flagVec (flipVertex v hne).perm (flipVertex v hne).sgn
          ((Fin.last v.m).succAbove j)) =
      embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn ((Fin.last v.m).succAbove j)) := by
  funext c
  dsimp only [embedVec]
  split_ifs with hck
  · simp only [flipVertex, flagVec_apply]
    rw [Fin.succAbove_last]
    split_ifs with hi
    · congr 1
      have hne_c : (⟨c.val, hck⟩ : Fin (v.m + 1)) ≠ v.perm (Fin.last v.m) := fun heq => by
        rw [heq, Equiv.symm_apply_apply] at hi
        have := j.isLt
        simp only [Fin.last, Fin.val_castSucc] at hi
        omega
      exact Function.update_of_ne hne_c _ _
    · rfl
  · rfl

private lemma upVertex_perm_last {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n)
    (posAlt : Bool) :
    (upVertex v hlt posAlt).perm (Fin.last (v.m + 1)) = Fin.last (v.m + 1) := by
  apply Fin.ext
  have hu : (Fin.last (v.m + 1)).val < (upVertex v hlt posAlt).m + 1 := by rw [upVertex_m]; omega
  have hval := upVertex_perm_val v hlt posAlt hu
  have hnot : ¬ ((Fin.last (v.m + 1)).val < v.m + 1) := Nat.lt_irrefl _
  simp only [hnot, ↓reduceDIte] at hval
  exact hval

private lemma downVertex_perm_symm_val {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) {c : ℕ} (hc : c < v.m)
    (hc_d : c < (downVertex v hm hlast).m + 1) (hc_v : c < v.m + 1) :
    ((downVertex v hm hlast).perm.symm ⟨c, hc_d⟩).val = (v.perm.symm ⟨c, hc_v⟩).val := by
  have hne_l : v.perm.symm ⟨c, hc_v⟩ ≠ Fin.last v.m := fun h => by
    have := congrArg (fun x => (v.perm x).val) h
    rw [Equiv.apply_symm_apply, hlast] at this
    simp only [Fin.val_last] at this
    omega
  let u : Fin ((downVertex v hm hlast).m + 1) := ⟨(v.perm.symm ⟨c, hc_v⟩).val, by
    rw [downVertex_m]
    have := (v.perm.symm ⟨c, hc_v⟩).isLt
    have : (v.perm.symm ⟨c, hc_v⟩).val ≠ v.m := fun h => hne_l (Fin.ext h)
    omega⟩
  have happly : (downVertex v hm hlast).perm u = ⟨c, hc_d⟩ := by
    apply Fin.ext
    rw [downVertex_perm_val v hm hlast u.isLt (v.perm.symm ⟨c, hc_v⟩).isLt]
    exact congrArg Fin.val (v.perm.apply_symm_apply ⟨c, hc_v⟩)
  rw [(downVertex v hm hlast).perm.injective ((Equiv.apply_symm_apply _ _).trans happly.symm)]

private lemma downVertex_flagVec {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) (j : Fin (v.m - 1 + 1)) :
    embedVec (inst.dim + 2) (v.m - 1 + 1)
        (flagVec (downVertex v hm hlast).perm (downVertex v hm hlast).sgn j) =
      if v.sgn ⟨v.m - 1, by omega⟩ then
        embedVec (inst.dim + 2) (v.m + 1)
          (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩))
      else
        fun c => (embedVec (inst.dim + 2) (v.m + 1)
          (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩)) c).map (!·) := by
  funext c
  dsimp only [embedVec]
  by_cases hc : c.val < v.m
  · have hc_d' : c.val < v.m - 1 + 1 := by omega
    have hc_d : c.val < (downVertex v hm hlast).m + 1 := by rw [downVertex_m]; omega
    have hc_v : c.val < v.m + 1 := by omega
    have hsymm_eq := downVertex_perm_symm_val v hm hlast hc hc_d hc_v
    have hj_d : j.val < (downVertex v hm hlast).m + 1 := by rw [downVertex_m]; omega
    have hfl : flagVec (downVertex v hm hlast).perm (downVertex v hm hlast).sgn ⟨j.val, hj_d⟩
        ⟨c.val, hc_d⟩ =
        if v.sgn ⟨v.m - 1, by omega⟩ then
          flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩) ⟨c.val, hc_v⟩
        else
          (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩)
            ⟨c.val, hc_v⟩).map (!·) := by
      simp only [flagVec_apply, Fin.succAbove_last, Fin.val_castSucc, hsymm_eq]
      rw [downVertex_sgn_apply v hm hlast hc_d hc_v]
      cases v.sgn ⟨v.m - 1, by omega⟩ <;> split_ifs <;> rfl
    cases hs : v.sgn ⟨v.m - 1, by omega⟩ <;>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, embedVec, hc_d', hc_v,
        ↓reduceDIte] at hfl ⊢ <;>
      exact hfl
  · have hnot1 : ¬ (c.val < v.m - 1 + 1) := by omega
    have hnone : (if h : c.val < v.m + 1 then
        flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, by omega⟩) ⟨c.val, h⟩
      else none) = none := by
      split_ifs with hc_last
      · have hsymm : v.perm.symm ⟨c.val, hc_last⟩ = Fin.last v.m :=
          v.perm.injective (by simp [hlast, Fin.ext_iff]; omega)
        have hjnot : ¬ ((v.perm.symm ⟨c.val, hc_last⟩).val ≤ j.val) := by
          rw [hsymm]
          have := j.isLt
          simp only [Fin.last]
          omega
        simp only [flagVec_apply, Fin.succAbove_last, Fin.val_castSucc, hjnot, ↓reduceIte]
      · rfl
    cases v.sgn ⟨v.m - 1, by omega⟩ <;>
      simp only [hnot1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, embedVec,
        hnone, Option.map_none]

private lemma upVertex_perm_symm_val {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n)
    (posAlt : Bool) {c : ℕ} (hc : c < v.m + 1) (hc_u : c < (upVertex v hlt posAlt).m + 1) :
    ((upVertex v hlt posAlt).perm.symm ⟨c, hc_u⟩).val = (v.perm.symm ⟨c, hc⟩).val := by
  let u : Fin ((upVertex v hlt posAlt).m + 1) := ⟨(v.perm.symm ⟨c, hc⟩).val, by
    rw [upVertex_m]; omega⟩
  have happly : (upVertex v hlt posAlt).perm u = ⟨c, hc_u⟩ := by
    apply Fin.ext
    rw [upVertex_perm_val v hlt posAlt u.isLt]
    simp only [u, (v.perm.symm ⟨c, hc⟩).isLt, ↓reduceDIte]
    exact congrArg Fin.val (v.perm.apply_symm_apply ⟨c, hc⟩)
  rw [(upVertex v hlt posAlt).perm.injective ((Equiv.apply_symm_apply _ _).trans happly.symm)]

private lemma upVertex_ridge_last {inst : OctahedralTuckerInstance}
    (v : TuckerVertex (inst.dim + 2)) (hlt : v.m + 1 < inst.dim + 2) (posAlt : Bool)
    (j : Fin (v.m + 1)) :
    embedVec (inst.dim + 2) (v.m + 2)
        (flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn
          ((Fin.last (v.m + 1)).succAbove j)) =
      if posAlt then
        embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn j)
      else
        fun c => (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn j) c).map (!·) := by
  funext c
  dsimp only [embedVec]
  by_cases hc : c.val < v.m + 1
  · have hc2 : c.val < v.m + 2 := by omega
    have hc_u : c.val < (upVertex v hlt posAlt).m + 1 := by rw [upVertex_m]; omega
    have hsymm_eq := upVertex_perm_symm_val v hlt posAlt hc hc_u
    have hj_u : j.val < (upVertex v hlt posAlt).m + 1 := by rw [upVertex_m]; omega
    have hfl : flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn ⟨j.val, hj_u⟩
        ⟨c.val, hc_u⟩ =
        if posAlt then flagVec v.perm v.sgn j ⟨c.val, hc⟩
        else (flagVec v.perm v.sgn j ⟨c.val, hc⟩).map (!·) := by
      simp only [flagVec_apply, hsymm_eq]
      rw [upVertex_sgn_apply v hlt posAlt hc_u]
      simp only [hc, ↓reduceDIte]
      cases posAlt <;> split_ifs <;> rfl
    cases posAlt <;>
      simp only [Bool.false_eq_true, ↓reduceIte, embedVec, hc2, hc, ↓reduceDIte,
        Fin.succAbove_last] at hfl ⊢ <;>
      exact hfl
  · have hnone : (if h : c.val < v.m + 2 then
        flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn
          ((Fin.last (v.m + 1)).succAbove j) ⟨c.val, h⟩
      else none) = none := by
      split_ifs with hc2
      · have hc_u : c.val < (upVertex v hlt posAlt).m + 1 := by rw [upVertex_m]; omega
        have hj_u : j.val < (upVertex v hlt posAlt).m + 1 := by rw [upVertex_m]; omega
        have hsymm : (upVertex v hlt posAlt).perm.symm ⟨c.val, hc_u⟩ = Fin.last (v.m + 1) :=
          (upVertex v hlt posAlt).perm.injective (by
            rw [Equiv.apply_symm_apply, upVertex_perm_last]
            exact Fin.ext (by simp only [Fin.val_last]; omega))
        have hjnot : ¬ (((upVertex v hlt posAlt).perm.symm ⟨c.val, hc_u⟩).val ≤ j.val) := by
          rw [hsymm]
          have := j.isLt
          simp only [Fin.last]
          omega
        rw [Fin.succAbove_last]
        change flagVec (upVertex v hlt posAlt).perm (upVertex v hlt posAlt).sgn
          ⟨j.val, hj_u⟩ ⟨c.val, hc_u⟩ = none
        simp only [flagVec_apply, hjnot, ↓reduceIte]
      · rfl
    cases posAlt <;>
      simp only [Bool.false_eq_true, ↓reduceIte, embedVec, hc, ↓reduceDIte, Option.map_none] <;>
      exact hnone

private lemma upVertex_downVertex {n : ℕ} (v : TuckerVertex n) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m) :
    upVertex (downVertex v hm hlast) (by rw [downVertex_m]; have := v.hm; omega)
      (v.sgn ⟨v.m - 1, by omega⟩) = v := by
  refine tuckerVertex_ext (by simp; omega)
    (fun i hi1 hi2 => ?_) (fun i hi1 hi2 => ?_)
  · rw [upVertex_perm_val _ _ _ hi1]
    by_cases hil : i < (downVertex v hm hlast).m + 1
    · simp only [hil, ↓reduceDIte]
      exact downVertex_perm_val v hm hlast hil hi2
    · have hieq : i = v.m := by simp at hi1 hil; omega
      subst hieq
      simp only [hil, ↓reduceDIte]
      have hval : (v.perm ⟨v.m, hi2⟩).val = v.m := by
        simpa [Fin.last] using congrArg Fin.val hlast
      rw [hval, downVertex_m]; omega
  · rw [upVertex_sgn_apply _ _ _ hi1]
    by_cases hil : i < (downVertex v hm hlast).m + 1
    · simp only [hil, ↓reduceDIte]
      rw [downVertex_sgn_apply v hm hlast hil hi2]
      by_cases hs : v.sgn ⟨v.m - 1, by omega⟩ = true
      · simp only [hs, ↓reduceIte]
      · have hsf : v.sgn ⟨v.m - 1, by omega⟩ = false := Bool.eq_false_iff.2 hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, Bool.not_not]
    · have hieq : i = v.m := by simp at hi1 hil; omega
      subst hieq
      simp only [hil, ↓reduceDIte]
      simpa [Fin.last] using v.hsgn.symm

private lemma downVertex_upVertex {n : ℕ} (v : TuckerVertex n) (hlt : v.m + 1 < n)
    (posAlt : Bool) :
    downVertex (upVertex v hlt posAlt) (by rw [upVertex_m]; omega)
      (upVertex_perm_last v hlt posAlt) = v := by
  refine tuckerVertex_ext (by dsimp [downVertex, upVertex])
    (fun i hi1 hi2 => ?_) (fun i hi1 hi2 => ?_)
  · have hi_up : i < (upVertex v hlt posAlt).m + 1 := by
      dsimp [downVertex, upVertex] at hi1 ⊢; omega
    change ((upVertex v hlt posAlt).perm ⟨i, hi_up⟩).val = (v.perm ⟨i, hi2⟩).val
    rw [upVertex_perm_val v hlt posAlt hi_up]
    have him : i < v.m + 1 := hi2
    simp only [him, ↓reduceDIte]
  · have hi_up : i < (upVertex v hlt posAlt).m + 1 := by
      dsimp [downVertex, upVertex] at hi1 ⊢; omega
    have h_m_up : (upVertex v hlt posAlt).m - 1 < (upVertex v hlt posAlt).m + 1 := by
      dsimp [upVertex]; omega
    change (if (upVertex v hlt posAlt).sgn ⟨(upVertex v hlt posAlt).m - 1, h_m_up⟩ then
        (upVertex v hlt posAlt).sgn ⟨i, hi_up⟩
      else !((upVertex v hlt posAlt).sgn ⟨i, hi_up⟩)) = v.sgn ⟨i, hi2⟩
    rw [upVertex_sgn_apply v hlt posAlt hi_up, upVertex_sgn_apply v hlt posAlt h_m_up]
    have him : i < v.m + 1 := hi2
    have h_m_eq : (upVertex v hlt posAlt).m - 1 = v.m := by dsimp [upVertex]
    have hv_lt : (upVertex v hlt posAlt).m - 1 < v.m + 1 := by rw [h_m_eq]; omega
    simp only [hv_lt, him, ↓reduceDIte]
    have hlast_s : v.sgn ⟨(upVertex v hlt posAlt).m - 1, hv_lt⟩ = true := by
      simpa [Fin.last, h_m_eq] using v.hsgn
    rw [hlast_s]
    by_cases hpa : posAlt = true
    · simp only [hpa, ↓reduceIte]
    · have hpaf : posAlt = false := Bool.eq_false_iff.2 hpa
      simp only [hpaf, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_not]

private lemma tuckerRidgePort_eq_encode {n : ℕ} (v : TuckerVertex n) (r : Fin (v.m + 1)) :
    tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) r.val =
      if hr : r.val < v.m then
        [encodeTuckerVertex (swapVertex v hr)]
      else if hlast : v.perm (Fin.last v.m) = Fin.last v.m then
        if hm : 1 ≤ v.m then [encodeTuckerVertex (downVertex v hm hlast)] else []
      else
        [encodeTuckerVertex (flipVertex v hlast)] := by
  simp only [tuckerRidgePort]
  by_cases hr : r.val < v.m
  · have hlt : r.val + 1 < v.m + 1 := by omega
    simp only [hlt, decide_true, ↓reduceIte, hr, ↓reduceDIte, swapInList_psOfPerm v hr]
    rfl
  · have hnot : ¬ (r.val + 1 < v.m + 1) := by omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hr, ↓reduceDIte]
    have hpn : v.m + 1 - 1 < n := by have := v.hm; omega
    have hpm : v.m + 1 - 1 < v.m + 1 := by omega
    have heq_m : v.m + 1 - 1 = v.m := rfl
    rw [getD_psOfPerm]
    simp only [hpn, hpm, ↓reduceDIte]
    by_cases hlast : v.perm (Fin.last v.m) = Fin.last v.m
    · have heq : ((v.perm ⟨v.m + 1 - 1, hpm⟩).val = v.m + 1 - 1) := by
        simpa [Fin.last, heq_m] using congrArg Fin.val hlast
      simp only [heq, decide_true, ↓reduceIte, hlast, ↓reduceDIte]
      by_cases hm : 1 ≤ v.m
      · have h2 : 2 ≤ v.m + 1 := by omega
        simp only [h2, decide_true, ↓reduceIte, hm, ↓reduceDIte,
          downPermList_psOfPerm v hm hlast, downSignList_sgsOfSgn v hm hlast]
        rw [show v.m + 1 - 1 = (downVertex v hm hlast).m + 1 by simp; omega]
        rfl
      · have h2 : ¬ (2 ≤ v.m + 1) := by omega
        simp [h2, hm]
    · have hneq : (v.perm ⟨v.m + 1 - 1, hpm⟩).val ≠ v.m + 1 - 1 := fun h =>
        hlast (Fin.ext (by simpa [Fin.last, heq_m] using h))
      simp only [hneq, decide_false, Bool.false_eq_true, ↓reduceIte, hlast, ↓reduceDIte]
      have hfl_eq : (⟨v.m + 1 - 1, hpm⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext rfl
      rw [hfl_eq, flipBitAt_sgsOfSgn v hlast]
      rfl

open Classical in
private lemma upPortList_eq_encode (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) :
    upPortList inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn) =
      if hlt : v.m + 1 < inst.dim + 2 then
        if IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v) then
          [encodeTuckerVertex (upVertex v hlt
            (decide (IsAltSeq true (vertexFlagLam inst v))))]
        else []
      else [] := by
  simp only [upPortList]
  have hup_eq (b : Bool) :
      isAltSkipping b (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn)) (v.m + 1) =
        decide (IsAltSeq b (vertexFlagLam inst v)) :=
    Bool.eq_iff_iff.2 (by simpa only [decide_eq_true_eq] using isAltSkipping_iff_full inst v b)
  rw [hup_eq true, hup_eq false]
  by_cases hlt : v.m + 1 < inst.dim + 2
  · by_cases hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)
    · have hcond : (decide (v.m + 1 < inst.dim + 2) &&
          (decide (IsAltSeq true (vertexFlagLam inst v)) ||
            decide (IsAltSeq false (vertexFlagLam inst v)))) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨hlt, hor⟩
      simp only [hcond, ↓reduceIte]
      simp only [hlt, hor, ↓reduceDIte, ↓reduceIte]
      rw [upPermList_psOfPerm, upSignList_sgsOfSgn]
      rfl
    · have hcond : (decide (v.m + 1 < inst.dim + 2) &&
          (decide (IsAltSeq true (vertexFlagLam inst v)) ||
            decide (IsAltSeq false (vertexFlagLam inst v)))) = false := by
        simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr ⟨fun h => hor (Or.inl h), fun h => hor (Or.inr h)⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      simp only [hlt, ↓reduceDIte]
      have hor_f :
          ¬ (IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)) := hor
      simp only [hor_f, ↓reduceIte]
  · have hnot : ¬ (v.m + 1 < inst.dim + 2) := hlt
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

private lemma tuckerFlagPortsBits_eq_app (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) :
    tuckerFlagPortsBits inst (encodeTuckerVertex v) =
      ((List.range (v.m + 1)).flatMap fun r =>
        if _ : r < v.m + 1 then
          if isAltSkipping true (v.m + 1)
              (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                (sgsOfSgn (inst.dim + 2) v.sgn))
              (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                (sgsOfSgn (inst.dim + 2) v.sgn)) r then
            tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn) r
          else []
        else []) ++
        upPortList inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn) := by
  simp only [tuckerFlagPortsBits, isValidFlagBits_encodeTuckerVertex, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, flagDim_encodeTuckerVertex, flagPerm_encodeTuckerVertex,
    flagSigns_encodeTuckerVertex]
  congr 1
  refine List.flatMap_congr fun r hr => ?_
  rw [List.mem_range] at hr
  simp [hr]

private lemma not_isAltSeq_both {m : ℕ} {g : Fin (m + 1) → ℤ}
    (hp : IsAltSeq true g) (hn : IsAltSeq false g) : False := by
  rw [isAltSeq_iff] at hp hn
  obtain ⟨_, e₁, he₁, hs₁⟩ := hp
  obtain ⟨_, e₂, he₂, hs₂⟩ := hn
  have hlt {p q : Equiv.Perm (Fin (m + 1))} (hp' : StrictMono fun i => (g (p i)).natAbs)
      (hne : p 0 ≠ q 0) : (g (p 0)).natAbs < (g (q 0)).natAbs := by
    have hpos : (0 : Fin (m + 1)) < p.symm (q 0) :=
      Fin.pos_of_ne_zero fun h => hne (by
        have he := congrArg p h
        rw [p.apply_symm_apply] at he
        exact he.symm)
    simpa using hp' hpos
  have he0 : e₁ 0 = e₂ 0 := by
    by_contra hne
    have h12 := hlt he₁ hne
    have h21 := hlt he₂ (Ne.symm hne)
    omega
  have h1 := hs₁ 0
  have h2 := hs₂ 0
  rw [← he0] at h2
  simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte] at h1 h2
  cases h1.symm.trans h2

open Classical in
private lemma isAltSkipping_succAbove_eq_decide (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) {r : ℕ} (hr : r < v.m + 1) :
    isAltSkipping true (v.m + 1)
        (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn))
        (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn)) r =
      decide (IsAltSeq true (vertexFlagLam inst v ∘ (⟨r, hr⟩ : Fin (v.m + 1)).succAbove)) :=
  Bool.eq_iff_iff.2
    (by simpa only [decide_eq_true_eq] using isAltSkipping_iff_succAbove inst v ⟨r, hr⟩)

private lemma flatMap_length_eq_filter_length {α : Type} {β : Type} (l : List α)
    (f : α → List β) (p : α → Bool)
    (h : ∀ a ∈ l, (f a).length = if p a then 1 else 0) :
    (l.flatMap f).length = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.filter_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    cases hp : p a <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ha ⊢ <;>
      omega

open Classical in
private lemma tuckerRidgePorts_length_eq_card_of_pos (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (hm_pos : 1 ≤ v.m) :
    ((List.range (v.m + 1)).flatMap fun r =>
      if _ : r < v.m + 1 then
        if isAltSkipping true (v.m + 1)
            (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn))
            (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn)) r then
          tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
            (sgsOfSgn (inst.dim + 2) v.sgn) r
        else []
      else []).length =
    (Finset.univ.filter fun r : Fin (v.m + 1) =>
      IsAltSeq true (vertexFlagLam inst v ∘ r.succAbove)).card := by
  let p : ℕ → Bool := fun r =>
    if hr : r < v.m + 1 then
      decide (IsAltSeq true (vertexFlagLam inst v ∘ (⟨r, hr⟩ : Fin (v.m + 1)).succAbove))
    else false
  refine (flatMap_length_eq_filter_length (List.range (v.m + 1)) _ p fun r hr => ?_).trans
    (list_filter_range_length_eq_finset_card p _ fun r => ?_)
  · rw [List.mem_range] at hr
    simp only [p, hr, ↓reduceDIte, isAltSkipping_succAbove_eq_decide inst v hr]
    split_ifs
    · rw [show tuckerRidgePort _ _ _ _ r = tuckerRidgePort _ _ _ _ (⟨r, hr⟩ : Fin (v.m + 1)).val
          from rfl, tuckerRidgePort_eq_encode]
      split_ifs
      · exact List.length_singleton
      · exact List.length_singleton
      · exact List.length_singleton
    · rfl
  · simp only [p, r.isLt, ↓reduceDIte, decide_eq_true_eq, Fin.eta]

open Classical in
private lemma tuckerRidgePorts_length_le_card (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) :
    ((List.range (v.m + 1)).flatMap fun r =>
      if _ : r < v.m + 1 then
        if isAltSkipping true (v.m + 1)
            (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn))
            (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn)) r then
          tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
            (sgsOfSgn (inst.dim + 2) v.sgn) r
        else []
      else []).length ≤
    (Finset.univ.filter fun r : Fin (v.m + 1) =>
      IsAltSeq true (vertexFlagLam inst v ∘ r.succAbove)).card := by
  by_cases hm : 1 ≤ v.m
  · exact (tuckerRidgePorts_length_eq_card_of_pos inst v hm).le
  · have hm0 : v.m = 0 := by omega
    have hport0 : tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
        (sgsOfSgn (inst.dim + 2) v.sgn) (⟨0, by omega⟩ : Fin (v.m + 1)).val = [] := by
      rw [tuckerRidgePort_eq_encode]
      have hlast : v.perm (Fin.last v.m) = Fin.last v.m := Fin.ext (by
        have := (v.perm (Fin.last v.m)).isLt
        simp only [Fin.val_last]
        omega)
      simp only [show ¬ ((⟨0, by omega⟩ : Fin (v.m + 1)).val < v.m) by simp [hm0],
        ↓reduceDIte, hlast, hm]
    have hnil : ((List.range (v.m + 1)).flatMap fun r =>
        if _ : r < v.m + 1 then
          if isAltSkipping true (v.m + 1)
              (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                (sgsOfSgn (inst.dim + 2) v.sgn))
              (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                (sgsOfSgn (inst.dim + 2) v.sgn)) r then
            tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn) r
          else []
        else []) = [] := by
      have hr1 : List.range (v.m + 1) = [0] := by rw [hm0]; rfl
      rw [hr1, List.flatMap_singleton]
      simp only [show 0 < v.m + 1 by omega, ↓reduceDIte]
      change (if _ then tuckerRidgePort (inst.dim + 2) (v.m + 1) _ _
          (⟨0, by omega⟩ : Fin (v.m + 1)).val else []) = []
      rw [hport0]
      split_ifs <;> rfl
    rw [hnil]
    exact Nat.zero_le _

open Classical in
private lemma tuckerFlagPortsBits_length_le_two (inst : OctahedralTuckerInstance) (w : List Bool) :
    (tuckerFlagPortsBits inst w).length ≤ 2 := by
  by_cases hw : isValidFlagBits (inst.dim + 2) w = true
  · obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
    rw [tuckerFlagPortsBits_eq_app, List.length_append, upPortList_eq_encode]
    let g := vertexFlagLam inst v
    let S := Finset.univ.filter fun r : Fin (v.m + 1) => IsAltSeq true (g ∘ r.succAbove)
    have hridge_len : _ ≤ S.card := tuckerRidgePorts_length_le_card inst v
    have hS_le : S.card ≤ 2 := card_succAbove_IsAltSeq_le_two g
    split_ifs with hlt hor
    · have hnocomp : ∀ r₁ r₂ : Fin (v.m + 1), g r₁ + g r₂ ≠ 0 := by
        intro r₁ r₂ hsum
        have hinj : ∀ i j : Fin (v.m + 1), i ≠ j → (g i).natAbs ≠ (g j).natAbs := by
          rcases hor with hp | hn
          · exact ((isAltSeq_iff_rank true (vertexFlagLam_ne_zero inst v)).1 hp).1
          · exact ((isAltSeq_iff_rank false (vertexFlagLam_ne_zero inst v)).1 hn).1
        by_cases heq : r₁ = r₂
        · subst heq
          exact vertexFlagLam_ne_zero inst v r₁ (by dsimp only [g] at hsum; omega)
        · exact hinj r₁ r₂ heq (by rw [show g r₁ = -g r₂ by omega, Int.natAbs_neg])
      have hmod := card_succAbove_IsAltSeq_mod_two g hnocomp
      have hex : (if IsAltSeq true g then 1 else 0) + (if IsAltSeq false g then 1 else 0) = 1 := by
        dsimp only [g]
        rcases hor with hp | hn
        · have hnf : ¬ IsAltSeq false g := fun h => not_isAltSeq_both hp h
          dsimp only [g] at hnf
          split_ifs
          rfl
        · have hnp : ¬ IsAltSeq true g := fun h => not_isAltSeq_both h hn
          dsimp only [g] at hnp
          split_ifs
          rfl
      change _ + ([encodeTuckerVertex _]).length ≤ 2
      rw [hex, show (1 : ℕ) % 2 = 1 from rfl] at hmod
      change S.card % 2 = 1 at hmod
      simp only [List.length_singleton]
      omega
    · simp only [List.length_nil, Nat.add_zero]
      omega
    · simp only [List.length_nil, Nat.add_zero]
      omega
  · simp [tuckerFlagPortsBits, hw]

open Classical in
private lemma mem_tuckerFlagPortsBits_iff (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (u : List Bool) :
    u ∈ tuckerFlagPortsBits inst (encodeTuckerVertex v) ↔
      (∃ r : Fin v.m,
        IsAltSeq true (vertexFlagLam inst v ∘ r.castSucc.succAbove) ∧
        u = encodeTuckerVertex (swapVertex v r.isLt)) ∨
      (∃ hne : v.perm (Fin.last v.m) ≠ Fin.last v.m,
        IsAltSeq true (vertexFlagLam inst v ∘ (Fin.last v.m).succAbove) ∧
        u = encodeTuckerVertex (flipVertex v hne)) ∨
      (∃ (hm : 1 ≤ v.m) (hlast : v.perm (Fin.last v.m) = Fin.last v.m),
        IsAltSeq true (vertexFlagLam inst v ∘ (Fin.last v.m).succAbove) ∧
        u = encodeTuckerVertex (downVertex v hm hlast)) ∨
      (∃ (hlt : v.m + 1 < inst.dim + 2),
        (IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)) ∧
        u = encodeTuckerVertex (upVertex v hlt
          (decide (IsAltSeq true (vertexFlagLam inst v))))) := by
  rw [tuckerFlagPortsBits_eq_app, List.mem_append, upPortList_eq_encode]
  constructor
  · rintro (hu | hu)
    · simp only [List.mem_flatMap, List.mem_range] at hu
      obtain ⟨r, hr, hru⟩ := hu
      simp only [hr, ↓reduceDIte] at hru
      split_ifs at hru with halt
      · rw [isAltSkipping_iff_succAbove inst v ⟨r, hr⟩] at halt
        rw [show tuckerRidgePort (inst.dim + 2) (v.m + 1) _ _ r =
            tuckerRidgePort (inst.dim + 2) (v.m + 1) _ _ (⟨r, hr⟩ : Fin (v.m + 1)).val from rfl,
          tuckerRidgePort_eq_encode] at hru
        split_ifs at hru with hrm hlast hm
        · exact Or.inl ⟨⟨r, hrm⟩, halt, (List.mem_singleton.1 hru)⟩
        · have hr_last : (⟨r, hr⟩ : Fin (v.m + 1)) = Fin.last v.m :=
            Fin.ext (by simp only [Fin.val_last]; dsimp only at *; omega)
          rw [hr_last] at halt
          exact Or.inr (Or.inr (Or.inl ⟨hm, hlast, halt, (List.mem_singleton.1 hru)⟩))
        · simp at hru
        · have hr_last : (⟨r, hr⟩ : Fin (v.m + 1)) = Fin.last v.m :=
            Fin.ext (by simp only [Fin.val_last]; dsimp only at *; omega)
          rw [hr_last] at halt
          exact Or.inr (Or.inl ⟨hlast, halt, (List.mem_singleton.1 hru)⟩)
      · simp at hru
    · split_ifs at hu with hlt hor
      · exact Or.inr (Or.inr (Or.inr ⟨hlt, hor, List.mem_singleton.1 hu⟩))
      · simp at hu
      · simp at hu
  · have hmem_ridge (r : Fin (v.m + 1)) (halt : IsAltSeq true (vertexFlagLam inst v ∘ r.succAbove))
        (hu : u ∈ tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
          (sgsOfSgn (inst.dim + 2) v.sgn) r.val) :
        u ∈ (List.range (v.m + 1)).flatMap (fun r =>
          if _ : r < v.m + 1 then
            if isAltSkipping true (v.m + 1)
                (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                  (sgsOfSgn (inst.dim + 2) v.sgn))
                (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                  (sgsOfSgn (inst.dim + 2) v.sgn)) r then
              tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                (sgsOfSgn (inst.dim + 2) v.sgn) r
            else []
          else []) := by
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨r.val, r.isLt, ?_⟩
      have hs : isAltSkipping true (v.m + 1) _ _ r.val = true :=
        (isAltSkipping_iff_succAbove inst v r).2 halt
      simp only [r.isLt, ↓reduceDIte, hs, ↓reduceIte]
      exact hu
    rintro (⟨r, halt, rfl⟩ | ⟨hne, halt, rfl⟩ | ⟨hm, hlast, halt, rfl⟩ | ⟨hlt, hor, rfl⟩)
    · refine Or.inl (hmem_ridge r.castSucc halt ?_)
      rw [tuckerRidgePort_eq_encode]
      simp [r.isLt]
    · refine Or.inl (hmem_ridge (Fin.last v.m) halt ?_)
      rw [tuckerRidgePort_eq_encode]
      simp [hne]
    · refine Or.inl (hmem_ridge (Fin.last v.m) halt ?_)
      rw [tuckerRidgePort_eq_encode]
      simp [hlast, hm]
    · refine Or.inr ?_
      simp [hlt, hor]

private lemma encodeTuckerVertex_ne_flipVertex_of_sgn_eq {n : ℕ} {v u : TuckerVertex n}
    (hne : v.perm (Fin.last v.m) ≠ Fin.last v.m) (hm : u.m = v.m)
    (hsgn : ∀ i (hi1 : i < u.m + 1) (hi2 : i < v.m + 1), u.sgn ⟨i, hi1⟩ = v.sgn ⟨i, hi2⟩) :
    encodeTuckerVertex u ≠ encodeTuckerVertex (flipVertex v hne) := by
  intro heq
  have hsgs := congrArg (flagSigns n) heq
  rw [flagSigns_encodeTuckerVertex, flagSigns_encodeTuckerVertex] at hsgs
  have hpn : (v.perm (Fin.last v.m)).val < n := lt_of_lt_of_le (v.perm _).isLt v.hm
  have hpm : (v.perm (Fin.last v.m)).val < v.m + 1 := (v.perm _).isLt
  have hpu : (v.perm (Fin.last v.m)).val < u.m + 1 := by omega
  have h0 := congrArg (fun l => l.getD (v.perm (Fin.last v.m)).val false) hsgs
  rw [getD_sgsOfSgn, getD_sgsOfSgn] at h0
  simp only [flipVertex_m, hpn, hpm, hpu, ↓reduceDIte] at h0
  rw [hsgn _ hpu hpm] at h0
  dsimp [flipVertex] at h0
  simp only [Function.update_self] at h0
  cases hs : v.sgn (v.perm (Fin.last v.m)) <;> simp [hs] at h0

private lemma encodeTuckerVertex_swap_ne_swap {n : ℕ} (v : TuckerVertex n)
    {a b : ℕ} (ha : a < v.m) (hb : b < v.m) (hne : a ≠ b) :
    encodeTuckerVertex (swapVertex v ha) ≠ encodeTuckerVertex (swapVertex v hb) := by
  intro heq
  have hperm := congrArg (flagPerm n) heq
  rw [flagPerm_encodeTuckerVertex, flagPerm_encodeTuckerVertex] at hperm
  have hget : ∀ c (hc : c < v.m + 1),
      (Equiv.swap (⟨a, by omega⟩ : Fin (v.m + 1)) ⟨a + 1, by omega⟩ ⟨c, hc⟩).val =
        (Equiv.swap (⟨b, by omega⟩ : Fin (v.m + 1)) ⟨b + 1, by omega⟩ ⟨c, hc⟩).val := by
    intro c hc
    have h0 := congrArg (fun l => l.getD c 0) hperm
    rw [getD_psOfPerm, getD_psOfPerm] at h0
    simp only [swapVertex_m, lt_of_lt_of_le hc v.hm, hc, ↓reduceDIte] at h0
    dsimp [swapVertex] at h0
    exact congrArg Fin.val (v.perm.injective (Fin.ext h0))
  have ha_lt : a < v.m + 1 := by omega
  have hb_lt : b < v.m + 1 := by omega
  have hfa := hget a ha_lt
  rw [Equiv.swap_apply_left] at hfa
  by_cases h1 : a + 1 = b
  · have hfb := hget b hb_lt
    have hba : (⟨b, hb_lt⟩ : Fin (v.m + 1)) = ⟨a + 1, by omega⟩ := Fin.ext h1.symm
    rw [hba, Equiv.swap_apply_right, ← hba, Equiv.swap_apply_left] at hfb
    dsimp only at hfb
    omega
  · by_cases h3 : a = b + 1
    · have hab : (⟨a, ha_lt⟩ : Fin (v.m + 1)) = ⟨b + 1, by omega⟩ := Fin.ext h3
      rw [hab, Equiv.swap_apply_right] at hfa
      dsimp only at hfa
      omega
    · have hne1 : (⟨a, ha_lt⟩ : Fin (v.m + 1)) ≠ ⟨b, by omega⟩ := fun h => hne (congrArg Fin.val h)
      have hne2 : (⟨a, ha_lt⟩ : Fin (v.m + 1)) ≠ ⟨b + 1, by omega⟩ := fun h =>
        h3 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hfa
      dsimp only at hfa
      omega

private lemma not_mem_tuckerFlagPortsBits (inst : OctahedralTuckerInstance) (w : List Bool) :
    w ∉ tuckerFlagPortsBits inst w := by
  by_cases hw : isValidFlagBits (inst.dim + 2) w = true
  · obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
    rw [mem_tuckerFlagPortsBits_iff]
    rintro (⟨r, _, heq⟩ | ⟨hne, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩)
    · have hperm := congrArg (flagPerm (inst.dim + 2)) heq
      rw [flagPerm_encodeTuckerVertex, flagPerm_encodeTuckerVertex] at hperm
      have h0 := congrArg (fun l => l.getD r.val 0) hperm
      have hr0_n : r.val < inst.dim + 2 := lt_of_lt_of_le (by omega) v.hm
      have hr_lt : r.val < v.m + 1 := r.castSucc.isLt
      rw [getD_psOfPerm, getD_psOfPerm] at h0
      simp only [swapVertex_m, hr0_n, hr_lt, ↓reduceDIte] at h0
      dsimp [swapVertex] at h0
      change (v.perm ⟨r.val, hr_lt⟩).val =
        (v.perm (Equiv.swap ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ ⟨r.val, hr_lt⟩)).val at h0
      rw [Equiv.swap_apply_left] at h0
      have hfin := v.perm.injective (Fin.ext h0)
      have := congrArg Fin.val hfin
      simp at this
    · exact encodeTuckerVertex_ne_flipVertex_of_sgn_eq hne rfl (fun _ _ _ => rfl) heq
    · have hm := congrArg (flagDim (inst.dim + 2)) heq
      simp only [flagDim_encodeTuckerVertex, downVertex] at hm
      omega
    · have hm := congrArg (flagDim (inst.dim + 2)) heq
      simp only [flagDim_encodeTuckerVertex, upVertex] at hm
      omega
  · simp [tuckerFlagPortsBits, hw]

private lemma tuckerRidgePort_disj {n : ℕ} (v : TuckerVertex n) {a b : ℕ}
    (ha : a < v.m + 1) (hb : b < v.m + 1) (hne : a ≠ b) (x : List Bool)
    (hxa : x ∈ tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) a)
    (hxb : x ∈ tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) b) : False := by
  have hcases : ∀ r (hr : r < v.m + 1) y,
      y ∈ tuckerRidgePort n (v.m + 1) (psOfPerm n v.perm) (sgsOfSgn n v.sgn) r →
      (∃ hr' : r < v.m, y = encodeTuckerVertex (swapVertex v hr')) ∨
      (r = v.m ∧
        ((∃ hne', y = encodeTuckerVertex (flipVertex v hne')) ∨
         (∃ hm hlast, y = encodeTuckerVertex (downVertex v hm hlast)))) := by
    intro r hr y hy
    rw [show tuckerRidgePort _ _ _ _ r =
        tuckerRidgePort _ _ _ _ (⟨r, hr⟩ : Fin (v.m + 1)).val from rfl,
      tuckerRidgePort_eq_encode] at hy
    split_ifs at hy with h1 h2 h3
    · exact Or.inl ⟨h1, List.mem_singleton.1 hy⟩
    · exact Or.inr ⟨by dsimp only at h1; omega, Or.inr ⟨h3, h2, List.mem_singleton.1 hy⟩⟩
    · exact absurd hy List.not_mem_nil
    · exact Or.inr ⟨by dsimp only at h1; omega, Or.inl ⟨h2, List.mem_singleton.1 hy⟩⟩
  rcases hcases a ha x hxa with ⟨ha', rfl⟩ | ⟨rfl, ⟨hne', rfl⟩ | ⟨hm, hlast, rfl⟩⟩ <;>
    rcases hcases b hb _ hxb with ⟨hb', hEq⟩ | ⟨hbm, ⟨hne'', hEq⟩ | ⟨hm', hlast', hEq⟩⟩
  · exact encodeTuckerVertex_swap_ne_swap v ha' hb' hne hEq
  · exact encodeTuckerVertex_ne_flipVertex_of_sgn_eq (u := swapVertex v ha') hne''
      (swapVertex_m v ha') (fun _ _ _ => rfl) hEq
  · have hm := congrArg (flagDim n) hEq
    simp only [flagDim_encodeTuckerVertex, swapVertex_m, downVertex_m] at hm
    omega
  · exact encodeTuckerVertex_ne_flipVertex_of_sgn_eq (u := swapVertex v hb') hne'
      (swapVertex_m v hb') (fun _ _ _ => rfl) hEq.symm
  · exact hne hbm.symm
  · exact hne hbm.symm
  · have hm := congrArg (flagDim n) hEq
    simp only [flagDim_encodeTuckerVertex, swapVertex_m, downVertex_m] at hm
    omega
  · exact hne hbm.symm
  · exact hne hbm.symm

open Classical in
private lemma tuckerRidgePorts_nodup (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) :
    ((List.range (v.m + 1)).flatMap fun r =>
      if _ : r < v.m + 1 then
        if isAltSkipping true (v.m + 1)
            (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn))
            (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn)) r then
          tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
            (sgsOfSgn (inst.dim + 2) v.sgn) r
        else []
      else []).Nodup := by
  have hgen : ∀ l : List ℕ, l.Nodup → (∀ r ∈ l, r < v.m + 1) →
      (l.flatMap fun r =>
        if _ : r < v.m + 1 then
          if isAltSkipping true (v.m + 1)
              (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                (sgsOfSgn (inst.dim + 2) v.sgn))
              (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
                (sgsOfSgn (inst.dim + 2) v.sgn)) r then
            tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn) r
          else []
        else []).Nodup := by
    intro l hnod hlt
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnod
      simp only [List.flatMap_cons, List.nodup_append]
      have ha_lt := hlt a (by simp)
      refine ⟨?_, ih hnod.2 fun b hb => hlt b (by simp [hb]), ?_⟩
      · split_ifs
        · rw [show tuckerRidgePort _ _ _ _ a =
              tuckerRidgePort _ _ _ _ (⟨a, ha_lt⟩ : Fin (v.m + 1)).val from rfl,
            tuckerRidgePort_eq_encode]
          split_ifs <;> simp
        · simp
      · intro x hx1 y hx2 hxy
        subst hxy
        simp only [ha_lt, ↓reduceDIte] at hx1
        split_ifs at hx1
        · simp only [List.mem_flatMap] at hx2
          obtain ⟨b, hb, hbx⟩ := hx2
          have hb_lt := hlt b (by simp [hb])
          simp only [hb_lt, ↓reduceDIte] at hbx
          split_ifs at hbx
          · exact tuckerRidgePort_disj v ha_lt hb_lt (fun h => hnod.1 (h ▸ hb)) x hx1 hbx
          · exact absurd hbx List.not_mem_nil
        · exact absurd hx1 List.not_mem_nil
  exact hgen _ List.nodup_range fun _ h => List.mem_range.1 h

open Classical in
private lemma tuckerFlagPortsBits_nodup (inst : OctahedralTuckerInstance) (w : List Bool) :
    (tuckerFlagPortsBits inst w).Nodup := by
  by_cases hw : isValidFlagBits (inst.dim + 2) w = true
  · obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
    rw [tuckerFlagPortsBits_eq_app, List.nodup_append]
    refine ⟨tuckerRidgePorts_nodup inst v, ?_, fun x hx1 y hx2 hxy => ?_⟩
    · rw [upPortList_eq_encode]
      split_ifs <;> simp
    · subst hxy
      rw [upPortList_eq_encode] at hx2
      split_ifs at hx2 with hlt hor
      · simp only [List.mem_singleton] at hx2
        subst hx2
        simp only [List.mem_flatMap, List.mem_range] at hx1
        obtain ⟨r, hr, hrx⟩ := hx1
        simp only [hr, ↓reduceDIte] at hrx
        split_ifs at hrx
        · rw [show tuckerRidgePort _ _ _ _ r =
              tuckerRidgePort _ _ _ _ (⟨r, hr⟩ : Fin (v.m + 1)).val from rfl,
            tuckerRidgePort_eq_encode] at hrx
          split_ifs at hrx <;> simp only [List.mem_singleton, List.not_mem_nil] at hrx
          · have hm := congrArg (flagDim (inst.dim + 2)) hrx
            simp only [flagDim_encodeTuckerVertex, swapVertex, upVertex] at hm
            omega
          · have hm := congrArg (flagDim (inst.dim + 2)) hrx
            simp only [flagDim_encodeTuckerVertex, downVertex, upVertex] at hm
            omega
          · have hm := congrArg (flagDim (inst.dim + 2)) hrx
            simp only [flagDim_encodeTuckerVertex, flipVertex, upVertex] at hm
            omega
        · simp at hrx
      · simp at hx2
      · simp at hx2
  · simp [tuckerFlagPortsBits, hw]

open Classical in
private lemma mem_tuckerFlagPortsBits_comm_down (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (hm : 1 ≤ v.m)
    (hlast : v.perm (Fin.last v.m) = Fin.last v.m)
    (halt : IsAltSeq true (vertexFlagLam inst v ∘ (Fin.last v.m).succAbove)) :
    encodeTuckerVertex v ∈
      tuckerFlagPortsBits inst (encodeTuckerVertex (downVertex v hm hlast)) := by
  rw [mem_tuckerFlagPortsBits_iff]
  have hvm : (downVertex v hm hlast).m + 1 = v.m := by dsimp [downVertex]; omega
  have hfn : vertexFlagLam inst (downVertex v hm hlast) = fun j =>
      if v.sgn ⟨v.m - 1, by omega⟩ then
        vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j))
      else
        -(vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j))) := by
    funext j
    change inst.label (embedVec (inst.dim + 2) (v.m - 1 + 1)
        (flagVec (downVertex v hm hlast).perm (downVertex v hm hlast).sgn
          ⟨j.val, by dsimp [downVertex] at *; exact j.isLt⟩)) = _
    rw [downVertex_flagVec v hm hlast ⟨j.val, by dsimp [downVertex] at *; exact j.isLt⟩]
    by_cases hs : v.sgn ⟨v.m - 1, by omega⟩ = true
    · simp only [hs, ↓reduceIte]
      rfl
    · have hsf : v.sgn ⟨v.m - 1, by omega⟩ = false := Bool.eq_false_iff.2 hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hne0 : flagVec v.perm v.sgn ((Fin.last v.m).succAbove (Fin.cast hvm j)) ≠
          fun _ => none := by
        intro h
        have h0 := congrFun h (v.perm ((Fin.last v.m).succAbove (Fin.cast hvm j)))
        rw [flagVec_apply, Equiv.symm_apply_apply] at h0
        simp at h0
      exact inst.label_antipodal (embedVec_ne_zero v.hm hne0)
  have hcast_alt : IsAltSeq true fun j : Fin ((downVertex v hm hlast).m + 1) =>
      vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j)) := by
    rw [isAltSeq_iff] at halt ⊢
    obtain ⟨hg, e, he, hsg⟩ := halt
    let e' : Fin ((downVertex v hm hlast).m + 1) ≃ Fin ((downVertex v hm hlast).m + 1) :=
      (finCongr hvm).trans (e.trans (finCongr hvm.symm))
    have hfx (x : Fin ((downVertex v hm hlast).m + 1)) :
        Fin.cast hvm (e' x) = e (Fin.cast hvm x) := by
      apply Fin.ext
      simp only [e', Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    refine ⟨fun _ => hg _, e', fun x y hxy => ?_, fun x => ?_⟩
    · rw [hfx x, hfx y]
      exact he _ _ hxy
    · change decide (0 < vertexFlagLam inst v
          ((Fin.last v.m).succAbove (Fin.cast hvm (e' x)))) = altSign true x.val
      rw [hfx x]
      exact hsg (Fin.cast hvm x)
  have hneg_alt : IsAltSeq false fun j : Fin ((downVertex v hm hlast).m + 1) =>
      -(vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j))) := by
    change IsAltSeq (!true) fun j =>
      -(vertexFlagLam inst v ((Fin.last v.m).succAbove (Fin.cast hvm j)))
    rw [IsAltSeq_neg true]
    exact hcast_alt
  refine Or.inr (Or.inr (Or.inr ⟨by dsimp [downVertex]; have := v.hm; omega, ?_, ?_⟩))
  · rw [hfn]
    cases hs : v.sgn ⟨v.m - 1, by omega⟩
    · exact Or.inr (by simpa [hs] using hneg_alt)
    · exact Or.inl (by simpa [hs] using hcast_alt)
  · have hpos_eq : decide (IsAltSeq true (vertexFlagLam inst (downVertex v hm hlast))) =
        v.sgn ⟨v.m - 1, by omega⟩ := by
      rw [hfn]
      cases hs : v.sgn ⟨v.m - 1, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        exact fun hpos_d => not_isAltSeq_both hpos_d hneg_alt
      · simp only [↓reduceIte, decide_eq_true_eq]
        exact hcast_alt
    rw [hpos_eq, upVertex_downVertex v hm hlast]

open Classical in
private lemma mem_tuckerFlagPortsBits_comm_up (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (hlt : v.m + 1 < inst.dim + 2)
    (hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)) :
    encodeTuckerVertex v ∈ tuckerFlagPortsBits inst
      (encodeTuckerVertex (upVertex v hlt (decide (IsAltSeq true (vertexFlagLam inst v))))) := by
  rw [mem_tuckerFlagPortsBits_iff]
  refine Or.inr (Or.inr (Or.inl ⟨by dsimp [upVertex]; omega,
    upVertex_perm_last v hlt _, ?_, ?_⟩))
  · have hfn :
        (vertexFlagLam inst (upVertex v hlt (decide (IsAltSeq true (vertexFlagLam inst v)))) ∘
          (Fin.last (upVertex v hlt
            (decide (IsAltSeq true (vertexFlagLam inst v)))).m).succAbove) =
        fun j =>
          if IsAltSeq true (vertexFlagLam inst v) then vertexFlagLam inst v j
          else -(vertexFlagLam inst v j) := by
      funext j
      change inst.label (embedVec (inst.dim + 2) (v.m + 2)
          (flagVec (upVertex v hlt _).perm (upVertex v hlt _).sgn
            ((Fin.last (v.m + 1)).succAbove j))) = _
      rw [upVertex_ridge_last v hlt _ j]
      by_cases hp : IsAltSeq true (vertexFlagLam inst v)
      · simp only [hp, decide_true, ↓reduceIte]
        rfl
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
        let j' : Fin (v.m + 1) := ⟨j.val, j.isLt⟩
        have hne0 : flagVec v.perm v.sgn j' ≠ fun _ => none := by
          intro h
          have h0 := congrFun h (v.perm j')
          rw [flagVec_apply, Equiv.symm_apply_apply] at h0
          simp at h0
        exact inst.label_antipodal (embedVec_ne_zero v.hm hne0)
    rw [hfn]
    rcases hor with hp | hn
    · simp [hp]
    · have hnp : ¬ IsAltSeq true (vertexFlagLam inst v) := fun hp => not_isAltSeq_both hp hn
      simp only [hnp, ↓reduceIte]
      exact (IsAltSeq_neg false (vertexFlagLam inst v)).2 hn
  · rw [downVertex_upVertex v hlt]

open Classical in
private lemma mem_tuckerFlagPortsBits_comm (inst : OctahedralTuckerInstance)
    {w u : List Bool} (hu : u ∈ tuckerFlagPortsBits inst w) :
    w ∈ tuckerFlagPortsBits inst u := by
  have hw : isValidFlagBits (inst.dim + 2) w = true := by
    by_contra h
    simp [tuckerFlagPortsBits, h] at hu
  obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hw
  rw [mem_tuckerFlagPortsBits_iff] at hu
  rcases hu with ⟨r, halt, rfl⟩ | ⟨hne, halt, rfl⟩ | ⟨hm, hlast, halt, rfl⟩ | ⟨hlt, hor, rfl⟩
  · rw [mem_tuckerFlagPortsBits_iff]
    refine Or.inl ⟨r, ?_, ?_⟩
    · have hfn : vertexFlagLam inst (swapVertex v r.isLt) ∘
            ((⟨r.val, by dsimp [swapVertex]; exact r.isLt⟩ :
              Fin (swapVertex v r.isLt).m).castSucc.succAbove) =
          vertexFlagLam inst v ∘ r.castSucc.succAbove := by
        funext j
        change inst.label (embedVec (inst.dim + 2) (v.m + 1)
            (flagVec (swapVertex v r.isLt).perm (swapVertex v r.isLt).sgn
              ((⟨r.val, by omega⟩ : Fin (v.m + 1)).succAbove ⟨j.val, j.isLt⟩))) =
          inst.label (embedVec (inst.dim + 2) (v.m + 1)
            (flagVec v.perm v.sgn ((⟨r.val, by omega⟩ : Fin (v.m + 1)).succAbove ⟨j.val, j.isLt⟩)))
        rw [swapVertex_ridge v r.isLt ⟨j.val, j.isLt⟩]
      exact hfn.symm ▸ halt
    · congr 1
      refine tuckerVertex_ext rfl (fun i hi1 _ => ?_) (fun _ _ _ => rfl)
      have hi_v : i < v.m + 1 := hi1
      change (v.perm ⟨i, hi_v⟩).val =
        (v.perm (Equiv.swap ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩
          (Equiv.swap ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ ⟨i, hi_v⟩))).val
      refine congrArg Fin.val (congrArg v.perm ?_)
      by_cases h1 : (⟨i, hi_v⟩ : Fin (v.m + 1)) = ⟨r.val, by omega⟩
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · by_cases h2 : (⟨i, hi_v⟩ : Fin (v.m + 1)) = ⟨r.val + 1, by omega⟩
        · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_left]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [mem_tuckerFlagPortsBits_iff]
    refine Or.inr (Or.inl ⟨hne, ?_, ?_⟩)
    · have hfn : vertexFlagLam inst (flipVertex v hne) ∘ (Fin.last (flipVertex v hne).m).succAbove =
          vertexFlagLam inst v ∘ (Fin.last v.m).succAbove := by
        funext j
        change inst.label (embedVec (inst.dim + 2) (v.m + 1)
            (flagVec (flipVertex v hne).perm (flipVertex v hne).sgn
              ((Fin.last v.m).succAbove ⟨j.val, j.isLt⟩))) =
          inst.label (embedVec (inst.dim + 2) (v.m + 1)
            (flagVec v.perm v.sgn ((Fin.last v.m).succAbove ⟨j.val, j.isLt⟩)))
        rw [flipVertex_ridge v hne ⟨j.val, j.isLt⟩]
      rwa [hfn]
    · congr 1
      refine tuckerVertex_ext rfl (fun _ _ _ => rfl) (fun i hi1 _ => ?_)
      have hi_v : i < v.m + 1 := hi1
      change v.sgn ⟨i, hi_v⟩ =
        Function.update
          (Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m)))))
          (v.perm (Fin.last v.m))
          (!(Function.update v.sgn (v.perm (Fin.last v.m)) (!(v.sgn (v.perm (Fin.last v.m))))
            (v.perm (Fin.last v.m))))
          ⟨i, hi_v⟩
      by_cases hic : (⟨i, hi_v⟩ : Fin (v.m + 1)) = v.perm (Fin.last v.m)
      · rw [hic, Function.update_self, Function.update_self, Bool.not_not]
      · rw [Function.update_of_ne hic, Function.update_of_ne hic]
  · exact mem_tuckerFlagPortsBits_comm_down inst v hm hlast halt
  · exact mem_tuckerFlagPortsBits_comm_up inst v hlt hor

private lemma undirectedEdge_iff_mem (inst : OctahedralTuckerInstance) (w u : List Bool) :
    undirectedEdge tuckerN₁ tuckerN₂ inst w u = true ↔ u ∈ tuckerFlagPortsBits inst w := by
  simp only [undirectedEdge, decide_eq_true_eq]
  have hmem_of_N {a b : List Bool} (hne : a ≠ b)
      (hor : tuckerN₁ (inst, a) = b ∨ tuckerN₂ (inst, a) = b) :
      b ∈ tuckerFlagPortsBits inst a := by
    rcases hor with h1 | h2
    · simp only [tuckerN₁] at h1
      split_ifs at h1 with hz
      · exact absurd h1 hne
      · have hpos : 0 < (tuckerFlagPortsBits inst a).length :=
          Nat.pos_of_ne_zero fun h => by simp [h] at hz
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some] at h1
        rw [← h1]; exact List.getElem_mem hpos
    · simp only [tuckerN₂] at h2
      split_ifs at h2 with hle
      · exact absurd h2 hne
      · have hlt : 1 < (tuckerFlagPortsBits inst a).length := by
          simp only [decide_eq_true_eq] at hle; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h2
        rw [← h2]; exact List.getElem_mem hlt
  constructor
  · rintro ⟨hne, hwu, _⟩
    exact hmem_of_N hne hwu
  · intro hu
    have hne : w ≠ u := fun h => not_mem_tuckerFlagPortsBits inst w (h ▸ hu)
    have hlen_w := tuckerFlagPortsBits_length_le_two inst w
    have hlen_u := tuckerFlagPortsBits_length_le_two inst u
    have hN_of_mem : ∀ {a b : List Bool}, b ∈ tuckerFlagPortsBits inst a →
        (tuckerFlagPortsBits inst a).length ≤ 2 →
        tuckerN₁ (inst, a) = b ∨ tuckerN₂ (inst, a) = b := by
      intro a b hb hlen
      rw [List.mem_iff_getElem] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · left
        simp only [tuckerN₁]
        have hz : ((tuckerFlagPortsBits inst a).length == 0) = false :=
          beq_false_of_ne (by omega)
        simp only [hz, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some]
      · right
        simp only [tuckerN₂]
        have hle : decide ((tuckerFlagPortsBits inst a).length ≤ 1) = false := by
          simp only [decide_eq_false_iff_not]; omega
        simp only [hle, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨hne, hN_of_mem hu hlen_w, hN_of_mem (mem_tuckerFlagPortsBits_comm inst hu) hlen_u⟩

private lemma hasOddDegree_iff_odd_length (inst : OctahedralTuckerInstance) (w : List Bool) :
    hasOddDegree tuckerN₁ tuckerN₂ inst w = true ↔ (tuckerFlagPortsBits inst w).length = 1 := by
  have hle := tuckerFlagPortsBits_length_le_two inst w
  have hnod := tuckerFlagPortsBits_nodup inst w
  simp only [hasOddDegree, bne_iff_ne]
  cases hports : tuckerFlagPortsBits inst w with
  | nil =>
    have hn1 : tuckerN₁ (inst, w) = w := by simp [tuckerN₁, hports]
    have hn2 : tuckerN₂ (inst, w) = w := by simp [tuckerN₂, hports]
    simp [hn1, hn2]
  | cons a rest =>
    cases rest with
    | nil =>
      have hn1 : tuckerN₁ (inst, w) = a := by simp [tuckerN₁, hports]
      have hn2 : tuckerN₂ (inst, w) = w := by simp [tuckerN₂, hports]
      have ha : a ∈ tuckerFlagPortsBits inst w := by simp [hports]
      have hw1 : undirectedEdge tuckerN₁ tuckerN₂ inst w a = true :=
        (undirectedEdge_iff_mem inst w a).2 ha
      simp [hn1, hn2, hw1]
    | cons b tail =>
      have hnil : tail = [] := by
        rw [hports] at hle; simp at hle; omega
      subst hnil
      have hne_ab : b ≠ a := by
        rw [hports, List.nodup_cons, List.nodup_cons] at hnod
        exact fun h => hnod.1 (by simp [h])
      have hn1 : tuckerN₁ (inst, w) = a := by simp [tuckerN₁, hports]
      have hn2 : tuckerN₂ (inst, w) = b := by simp [tuckerN₂, hports]
      have ha : undirectedEdge tuckerN₁ tuckerN₂ inst w a = true :=
        (undirectedEdge_iff_mem inst w a).2 (by simp [hports])
      have hb : undirectedEdge tuckerN₁ tuckerN₂ inst w b = true :=
        (undirectedEdge_iff_mem inst w b).2 (by simp [hports])
      simp [hn1, hn2, ha, hb, hne_ab]

open Classical in
/-- The zero vertex (dimension-`0` canonical flag) always has odd degree in `G_Tucker`. -/
private theorem root_hasOddDegree (inst : OctahedralTuckerInstance) :
    hasOddDegree tuckerN₁ tuckerN₂ inst (zeroVertex (tuckerVertexWidth inst)) = true := by
  rw [hasOddDegree_iff_odd_length, zeroVertex_eq_encodeTuckerVertex, tuckerFlagPortsBits_eq_app]
  let v := rootTuckerVertex (inst.dim + 2) (by omega)
  have hridge : ((List.range (v.m + 1)).flatMap fun r =>
      if _ : r < v.m + 1 then
        if isAltSkipping true (v.m + 1)
            (flagMags inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn))
            (flagLabSigns inst (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
              (sgsOfSgn (inst.dim + 2) v.sgn)) r then
          tuckerRidgePort (inst.dim + 2) (v.m + 1) (psOfPerm (inst.dim + 2) v.perm)
            (sgsOfSgn (inst.dim + 2) v.sgn) r
        else []
      else []) = [] := by
    have hport : tuckerRidgePort (inst.dim + 2) (v.m + 1)
        (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn)
        (0 : Fin (v.m + 1)).val = [] := by
      rw [tuckerRidgePort_eq_encode]
      have h0_lt : ¬ ((0 : Fin (v.m + 1)).val < v.m) := by simp [v, rootTuckerVertex]
      have hlast : v.perm (Fin.last v.m) = Fin.last v.m := rfl
      have hm0 : ¬ (1 ≤ v.m) := by simp [v, rootTuckerVertex]
      simp only [h0_lt, ↓reduceDIte, hlast, hm0]
    change tuckerRidgePort (inst.dim + 2) 1
      (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn) 0 = [] at hport
    rw [show v.m + 1 = 1 from rfl, List.range_one, List.flatMap_singleton]
    have h01 : (0 : ℕ) < 1 := Nat.zero_lt_one
    simp only [h01, ↓reduceDIte, hport]
    split_ifs <;> rfl
  rw [hridge, List.nil_append, upPortList_eq_encode]
  have hlt : v.m + 1 < inst.dim + 2 := by simp [v, rootTuckerVertex]
  have hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v) := by
    have h0 := vertexFlagLam_ne_zero inst v 0
    have hfin_eq : ∀ a b : Fin (v.m + 1), a = b := fun a b => Fin.ext (by
      have := a.isLt
      have := b.isLt
      dsimp [v, rootTuckerVertex] at *
      omega)
    have halt (b : Bool) (hb : decide (0 < vertexFlagLam inst v 0) = b) :
        IsAltSeq b (vertexFlagLam inst v) := by
      rw [isAltSeq_iff]
      exact ⟨fun r => by rw [hfin_eq r 0]; exact h0, Equiv.refl _,
        fun a b h => absurd (hfin_eq a b) (ne_of_lt h),
        fun a => by
          rw [hfin_eq a 0]
          simp only [Equiv.refl_apply, Fin.val_zero, Nat.zero_mod, ↓reduceIte]
          rw [← hb]
          congr 1⟩
    cases hb : decide (0 < vertexFlagLam inst v 0)
    · exact Or.inr (halt false hb)
    · exact Or.inl (halt true hb)
  have hlt' : (rootTuckerVertex (inst.dim + 2) (by omega)).m + 1 < inst.dim + 2 := hlt
  have hor' : IsAltSeq true (vertexFlagLam inst (rootTuckerVertex (inst.dim + 2) (by omega))) ∨
      IsAltSeq false (vertexFlagLam inst (rootTuckerVertex (inst.dim + 2) (by omega))) := hor
  simp only [hlt', ↓reduceDIte, hor', ↓reduceIte, List.length_singleton]

private lemma isAltSeq_length_le_bound (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (sPos : Bool) (h : IsAltSeq sPos (vertexFlagLam inst v)) :
    v.m + 1 ≤ inst.dim + 1 := by
  rw [isAltSeq_iff] at h
  obtain ⟨hg, e, he, _⟩ := h
  have hbound : ∀ i : Fin (v.m + 1), i.val + 1 ≤ (vertexFlagLam inst v (e i)).natAbs := by
    intro i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      rcases k with _ | k'
      · exact Nat.succ_le_of_lt (Int.natAbs_pos.2 (hg (e i)))
      · have hk'_lt : k' < v.m + 1 := by omega
        have hprev := ih k' (by omega) ⟨k', hk'_lt⟩ rfl
        have hlt_i : (⟨k', hk'_lt⟩ : Fin (v.m + 1)) < i := by simp [Fin.lt_def, hi]
        have hinc := he ⟨k', hk'_lt⟩ i hlt_i
        omega
  have hlast := hbound (Fin.last v.m)
  have hle := inst.label_natAbs_le
    (embedVec (inst.dim + 2) (v.m + 1) (flagVec v.perm v.sgn (e (Fin.last v.m))))
  change (vertexFlagLam inst v (e (Fin.last v.m))).natAbs ≤ inst.dim + 1 at hle
  change v.m + 1 ≤ (vertexFlagLam inst v (e (Fin.last v.m))).natAbs at hlast
  omega

open Classical in
private lemma tuckerCompPairs_ne_nil_of_odd_ports (inst : OctahedralTuckerInstance)
    (v : TuckerVertex (inst.dim + 2)) (hm_pos : 1 ≤ v.m)
    (hlen1 : (tuckerFlagPortsBits inst (encodeTuckerVertex v)).length = 1) :
    tuckerCompPairs inst (inst.dim + 2) (v.m + 1)
      (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn) ≠ [] := by
  intro hemp
  have hnocomp : ∀ r₁ r₂ : Fin (v.m + 1),
      vertexFlagLam inst v r₁ + vertexFlagLam inst v r₂ ≠ 0 := by
    intro r₁ r₂ hsum
    have hne_r : r₁ ≠ r₂ := by
      rintro rfl
      exact vertexFlagLam_ne_zero inst v r₁ (by omega)
    have hp_mem : ∀ a b : Fin (v.m + 1), a.val < b.val →
        vertexFlagLam inst v a + vertexFlagLam inst v b = 0 →
        (a.val, b.val) ∈ tuckerCompPairs inst (inst.dim + 2) (v.m + 1)
          (psOfPerm (inst.dim + 2) v.perm) (sgsOfSgn (inst.dim + 2) v.sgn) := by
      intro a b hab hsum_ab
      simp only [tuckerCompPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨a.val, a.isLt, b.val, ⟨b.isLt, ⟨⟨hab, ?_⟩, ?_⟩⟩, rfl⟩
      · rw [flagMags_getD, flagMags_getD]
        simp only [a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
        omega
      · rw [flagLabSigns_getD, flagLabSigns_getD]
        simp only [a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
        have ha0 := vertexFlagLam_ne_zero inst v a
        cases ha_pos : decide (0 < vertexFlagLam inst v a) <;>
          cases hb_pos : decide (0 < vertexFlagLam inst v b) <;>
          simp_all <;> omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_r) with hlt | hlt
    · exact List.ne_nil_of_mem (hp_mem r₁ r₂ hlt hsum) hemp
    · exact List.ne_nil_of_mem (hp_mem r₂ r₁ hlt (by omega)) hemp
  rw [tuckerFlagPortsBits_eq_app, List.length_append, upPortList_eq_encode,
    tuckerRidgePorts_length_eq_card_of_pos inst v hm_pos] at hlen1
  have hmod := card_succAbove_IsAltSeq_mod_two (vertexFlagLam inst v) hnocomp
  by_cases hlt : v.m + 1 < inst.dim + 2
  · by_cases hor : IsAltSeq true (vertexFlagLam inst v) ∨ IsAltSeq false (vertexFlagLam inst v)
    · have h1 : (if IsAltSeq true (vertexFlagLam inst v) then 1 else 0) +
          (if IsAltSeq false (vertexFlagLam inst v) then 1 else 0) = 1 := by
        rcases hor with hp | hn
        · have hnf : ¬ IsAltSeq false (vertexFlagLam inst v) := fun hn => not_isAltSeq_both hp hn
          simp only [hp, hnf, ↓reduceIte]
        · have hnp : ¬ IsAltSeq true (vertexFlagLam inst v) := fun hp => not_isAltSeq_both hp hn
          simp only [hnp, hn, ↓reduceIte]
      simp only [hlt, ↓reduceDIte, hor, ↓reduceIte, List.length_singleton] at hlen1
      rw [h1] at hmod
      omega
    · simp only [hlt, ↓reduceDIte, hor, ↓reduceIte, List.length_nil, Nat.add_zero] at hlen1
      have hnp : ¬ IsAltSeq true (vertexFlagLam inst v) := fun hp => hor (Or.inl hp)
      have hnf : ¬ IsAltSeq false (vertexFlagLam inst v) := fun hn => hor (Or.inr hn)
      simp only [hnp, hnf, ↓reduceIte] at hmod
      omega
  · have heq_n : v.m + 1 = inst.dim + 2 := by have := v.hm; omega
    have hnp : ¬ IsAltSeq true (vertexFlagLam inst v) := fun hp => by
      have := isAltSeq_length_le_bound inst v true hp
      omega
    have hnf : ¬ IsAltSeq false (vertexFlagLam inst v) := fun hn => by
      have := isAltSeq_length_le_bound inst v false hn
      omega
    simp only [hlt, ↓reduceDIte, List.length_nil, Nat.add_zero] at hlen1
    simp only [hnp, hnf, ↓reduceIte] at hmod
    omega

open Classical in
/-- Every solution of the degree-`≤ 2` parity graph `leafRel` lifts via
`tuckerExtractSolution` to a complementary pair solving `OctahedralTucker`. -/
private theorem OctahedralTucker_of_leafRel {inst : OctahedralTuckerInstance} {w : List Bool}
    (hw : leafRel tuckerVertexWidth tuckerN₁ tuckerN₂ inst w) :
    OctahedralTucker inst (tuckerExtractSolution (inst, w)) := by
  obtain ⟨_, hleaf⟩ := hw
  have hne_root : w ≠ zeroVertex (tuckerVertexWidth inst) := by
    rintro rfl
    have hr := root_hasOddDegree inst
    simp [hr] at hleaf
  have hodd : hasOddDegree tuckerN₁ tuckerN₂ inst w = true := by
    simpa [hne_root] using hleaf
  have hlen1 : (tuckerFlagPortsBits inst w).length = 1 :=
    (hasOddDegree_iff_odd_length inst w).1 hodd
  have hvalid : isValidFlagBits (inst.dim + 2) w = true := by
    by_contra h
    have hf : isValidFlagBits (inst.dim + 2) w = false := Bool.eq_false_iff.2 h
    simp [tuckerFlagPortsBits, hf] at hlen1
  obtain ⟨v, rfl⟩ := exists_tuckerVertex_of_isValidFlagBits hvalid
  have hm_pos : 1 ≤ v.m := by
    by_contra hm0
    have hmz : v.m = 0 := by omega
    have hv_eq : encodeTuckerVertex v = zeroVertex (tuckerVertexWidth inst) := by
      rw [zeroVertex_eq_encodeTuckerVertex]
      congr 1
      exact tuckerVertex_ext (by dsimp [rootTuckerVertex]; exact hmz)
        (fun i hi1 hi2 => by
          have : (v.perm ⟨i, hi1⟩).val < v.m + 1 := (v.perm _).isLt
          have h0 : (v.perm ⟨i, hi1⟩).val = 0 := by omega
          have h1 : ((rootTuckerVertex (inst.dim + 2) (by omega)).perm ⟨i, hi2⟩).val = 0 := by
            have := ((rootTuckerVertex (inst.dim + 2) (by omega)).perm ⟨i, hi2⟩).isLt
            dsimp [rootTuckerVertex] at *
            omega
          exact h0.trans h1.symm)
        (fun i hi1 _ => by
          have hs := v.hsgn
          have hlast_eq : (⟨i, hi1⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext (by omega)
          rw [hlast_eq, hs]
          rfl)
    exact hne_root hv_eq
  set ps := psOfPerm (inst.dim + 2) v.perm
  set sgs := sgsOfSgn (inst.dim + 2) v.sgn
  have hne_pairs := tuckerCompPairs_ne_nil_of_odd_ports inst v hm_pos hlen1
  have hmem0 : (tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs).getD 0 (0, 0) ∈
      tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs := by
    have hpos : 0 < (tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs).length :=
      List.length_pos_of_ne_nil hne_pairs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  set ab := (tuckerCompPairs inst (inst.dim + 2) (v.m + 1) ps sgs).getD 0 (0, 0)
  simp only [tuckerCompPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem0
  obtain ⟨a, ha, b, ⟨hb, ⟨⟨hab, hmag⟩, hsgn⟩⟩, hab_eq⟩ := hmem0
  have ha_eq : ab.1 = a := by rw [← hab_eq]
  have hb_eq : ab.2 = b := by rw [← hab_eq]
  simp only [tuckerExtractSolution, flagDim_encodeTuckerVertex, flagPerm_encodeTuckerVertex,
    flagSigns_encodeTuckerVertex]
  change (flagVecBits (inst.dim + 2) (v.m + 1) ab.1 ps sgs ++
      flagVecBits (inst.dim + 2) (v.m + 1) ab.2 ps sgs) |> OctahedralTucker inst
  rw [ha_eq, hb_eq, show a = (⟨a, ha⟩ : Fin (v.m + 1)).val from rfl,
    show b = (⟨b, hb⟩ : Fin (v.m + 1)).val from rfl,
    flagVecBits_eq_encodeSignVec v ⟨a, ha⟩, flagVecBits_eq_encodeSignVec v ⟨b, hb⟩]
  refine OctahedralTucker_encodeSignVec_append
    (embedVec_ne_zero v.hm fun h => by
      have h0 := congrFun h (v.perm ⟨0, by omega⟩)
      simp only [flagVec_apply, Equiv.symm_apply_apply, Nat.zero_le, ↓reduceIte] at h0
      cases h0)
    (embedVec_ne_zero v.hm fun h => by
      have h0 := congrFun h (v.perm ⟨0, by omega⟩)
      simp only [flagVec_apply, Equiv.symm_apply_apply, Nat.zero_le, ↓reduceIte] at h0
      cases h0)
    (embedVec_mono fun i hi => by
      simp only [flagVec_apply] at hi ⊢
      by_cases h1 : (v.perm.symm i).val ≤ a
      · have h2 : (v.perm.symm i).val ≤ b := le_trans h1 (Nat.le_of_lt hab)
        simp only [h1, h2, ↓reduceIte]
      · simp only [h1, ↓reduceIte, ne_eq, not_true_eq_false] at hi) ?_
  rw [flagMags_getD, flagMags_getD] at hmag
  simp only [ha, hb, ↓reduceDIte] at hmag
  rw [bne_iff_ne, flagLabSigns_getD, flagLabSigns_getD] at hsgn
  simp only [ha, hb, ↓reduceDIte] at hsgn
  have ha0 := vertexFlagLam_ne_zero inst v ⟨a, ha⟩
  have hb0 := vertexFlagLam_ne_zero inst v ⟨b, hb⟩
  change vertexFlagLam inst v ⟨a, ha⟩ + vertexFlagLam inst v ⟨b, hb⟩ = 0
  by_cases hpa : 0 < vertexFlagLam inst v ⟨a, ha⟩ <;>
    by_cases hpb : 0 < vertexFlagLam inst v ⟨b, hb⟩ <;>
    simp [hpa, hpb] at hsgn <;> omega

private def verifyTucker (p : OctahedralTuckerInstance × List Bool) : Bool :=
  let inst := p.1
  let w := p.2
  let n := inst.dim + 2
  let xb := w.take (2 * n)
  let yb := w.drop (2 * n)
  decide (w.length = 4 * n) &&
  decide ((nonzeroIndices n xb).length ≠ 0) &&
  decide ((nonzeroIndices n yb).length ≠ 0) &&
  ((List.range n).all fun i =>
    if xb.getD (2 * i) false then
      yb.getD (2 * i) false && (xb.getD (2 * i + 1) false == yb.getD (2 * i + 1) false)
    else true) &&
  (labelMagUnary inst xb == labelMagUnary inst yb) &&
  (labelSignBits inst xb != labelSignBits inst yb)

private theorem verifyTucker_polyTime :
    ComputableInPolyTime verifyTucker (encProd encOctahedralTucker encBits) encBool := by
  unfold verifyTucker
  have hsub : ComputableInPolyTime
      (fun p : OctahedralTuckerInstance × List Bool =>
        (List.range (p.1.dim + 2)).all fun i =>
          if (p.2.take (2 * (p.1.dim + 2))).getD (2 * i) false then
            (p.2.drop (2 * (p.1.dim + 2))).getD (2 * i) false &&
              ((p.2.take (2 * (p.1.dim + 2))).getD (2 * i + 1) false ==
                (p.2.drop (2 * (p.1.dim + 2))).getD (2 * i + 1) false)
          else true)
      (encProd encOctahedralTucker encBits) encBool := by
    apply ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' (by fun_prop))
    exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (ComputableInPolyTime.const true)
  fun_prop

private lemma decodeSignVec_ne_none_iff (n : ℕ) (u : List Bool) :
    decodeSignVec n u ≠ (fun _ => none) ↔ (nonzeroIndices n u).length ≠ 0 := by
  constructor
  · intro h he
    apply h
    funext i
    have hemp : nonzeroIndices n u = [] := List.length_eq_zero_iff.1 he
    have hnot : i.val ∉ nonzeroIndices n u := by rw [hemp]; simp
    simp only [nonzeroIndices, List.mem_filter, List.mem_range, i.isLt, true_and,
      Bool.not_eq_true] at hnot
    simp only [decodeSignVec, hnot, Bool.false_eq_true, ↓reduceIte]
  · intro h he
    apply h
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro i hi
    simp only [nonzeroIndices, List.mem_filter, List.mem_range] at hi
    have hnone := congrFun he ⟨i, hi.1⟩
    simp only [decodeSignVec, hi.2, ↓reduceIte] at hnone
    cases hnone

private lemma OctahedralTucker_label_decodeSignVec (inst : OctahedralTuckerInstance)
    (u : List Bool) :
    inst.label (decodeSignVec (inst.dim + 2) u) =
      if labelSignBits inst u then (labelMagUnary inst u : ℤ)
      else -(labelMagUnary inst u : ℤ) := by
  have hpos : posRepBits (inst.dim + 2)
      (encodeSignVec (inst.dim + 2) (decodeSignVec (inst.dim + 2) u)) =
      posRepBits (inst.dim + 2) u := by
    rw [← normSignBits_eq_encode, posRepBits_normSignBits]
  have hsgn : labelSignBits inst (encodeSignVec (inst.dim + 2) (decodeSignVec (inst.dim + 2) u)) =
      labelSignBits inst u := by
    rw [← normSignBits_eq_encode, labelSignBits_normSignBits]
  have hmag : labelMagUnary inst (encodeSignVec (inst.dim + 2) (decodeSignVec (inst.dim + 2) u)) =
      labelMagUnary inst u := by
    dsimp only [labelMagUnary, labelMagRaw]
    rw [hpos]
  dsimp only [OctahedralTuckerInstance.label]
  rw [hmag, hsgn]

private lemma signSub_iff_all_bits (n : ℕ) (xb yb : List Bool) :
    (∀ i : Fin n, decodeSignVec n xb i ≠ none → decodeSignVec n xb i = decodeSignVec n yb i) ↔
      ((List.range n).all fun i =>
        if xb.getD (2 * i) false then
          yb.getD (2 * i) false && (xb.getD (2 * i + 1) false == yb.getD (2 * i + 1) false)
        else true) = true := by
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have h1 := h ⟨i, hi⟩
    simp only [decodeSignVec] at h1
    by_cases hxb : xb.getD (2 * i) false = true
    · simp only [hxb, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
        forall_true_left] at h1
      by_cases hyb : yb.getD (2 * i) false = true
      · simp only [hyb, ↓reduceIte, Option.some.injEq] at h1
        simp only [hxb, hyb, h1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · have hybf : yb.getD (2 * i) false = false := Bool.eq_false_iff.2 hyb
        simp only [hybf, Bool.false_eq_true, ↓reduceIte] at h1
        cases h1
    · have hxbf : xb.getD (2 * i) false = false := Bool.eq_false_iff.2 hxb
      simp only [hxbf, Bool.false_eq_true, ↓reduceIte]
  · intro h i hi
    have h1 := h i.val i.isLt
    simp only [decodeSignVec] at hi ⊢
    by_cases hxb : xb.getD (2 * i.val) false = true
    · simp only [hxb, ↓reduceIte] at h1 ⊢
      by_cases hyb : yb.getD (2 * i.val) false = true
      · simp only [hyb, Bool.true_and, beq_iff_eq] at h1
        simp only [hyb, h1, ↓reduceIte]
      · have hybf : yb.getD (2 * i.val) false = false := Bool.eq_false_iff.2 hyb
        simp only [hybf, Bool.false_and, Bool.false_eq_true] at h1
    · have hxbf : xb.getD (2 * i.val) false = false := Bool.eq_false_iff.2 hxb
      simp only [hxbf, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false] at hi

private lemma OctahedralTucker_iff_verifyTucker (inst : OctahedralTuckerInstance)
    (w : List Bool) :
    OctahedralTucker inst w ↔ verifyTucker (inst, w) = true := by
  let n := inst.dim + 2
  let xb := w.take (2 * n)
  let yb := w.drop (2 * n)
  simp only [OctahedralTucker, verifyTucker, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq, ne_eq]
  constructor
  · rintro ⟨hlen, hx, hy, hsub, hsum⟩
    have hx_pos := labelMagUnary_pos inst xb
    have hy_pos := labelMagUnary_pos inst yb
    rw [OctahedralTucker_label_decodeSignVec inst xb,
      OctahedralTucker_label_decodeSignVec inst yb] at hsum
    have hmag : labelMagUnary inst xb = labelMagUnary inst yb := by
      cases hx_l : labelSignBits inst xb <;> cases hy_l : labelSignBits inst yb <;>
        simp only [hx_l, hy_l, Bool.false_eq_true, ↓reduceIte] at hsum <;> omega
    have hlead : labelSignBits inst xb ≠ labelSignBits inst yb := by
      intro heq
      rw [heq] at hsum
      cases hy_l : labelSignBits inst yb <;>
        simp only [hy_l, Bool.false_eq_true, ↓reduceIte] at hsum <;> omega
    exact ⟨⟨⟨⟨⟨hlen, (decodeSignVec_ne_none_iff n xb).1 hx⟩,
      (decodeSignVec_ne_none_iff n yb).1 hy⟩, (signSub_iff_all_bits n xb yb).1 hsub⟩, hmag⟩, hlead⟩
  · rintro ⟨⟨⟨⟨⟨hlen, hx⟩, hy⟩, hsub⟩, hmag⟩, hlead⟩
    refine ⟨hlen, (decodeSignVec_ne_none_iff n xb).2 hx, (decodeSignVec_ne_none_iff n yb).2 hy,
      (signSub_iff_all_bits n xb yb).2 hsub, ?_⟩
    rw [OctahedralTucker_label_decodeSignVec inst xb,
      OctahedralTucker_label_decodeSignVec inst yb, hmag]
    dsimp only [xb, yb, n]
    cases hx_b : labelSignBits inst (w.take (2 * (inst.dim + 2))) <;>
      cases hy_b : labelSignBits inst (w.drop (2 * (inst.dim + 2)))
    · exfalso
      apply hlead
      rw [hx_b, hy_b]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · exfalso
      apply hlead
      rw [hx_b, hy_b]

/-- `OctahedralTucker` is an `FNP` search problem. -/
theorem OctahedralTucker_mem_FNP : OctahedralTucker ∈ FNP encOctahedralTucker := by
  have hn : ComputableInPolyTime (fun inst : OctahedralTuckerInstance => 4 * (inst.dim + 2))
      encOctahedralTucker encUnary := by fun_prop
  obtain ⟨p, hp⟩ := (ComputableInPolyTime.polyBounded hn).exists_polynomial
  refine mem_FNP.mpr ⟨⟨p, fun a w h => by
      have hlen := h.1
      rw [hlen]
      exact hp a⟩,
    verifyTucker, verifyTucker_polyTime, OctahedralTucker_iff_verifyTucker⟩

/-- Polynomial-time search reduction from `OctahedralTucker` to the degree-`≤ 2` parity graph
`leafRel tuckerVertexWidth tuckerN₁ tuckerN₂`. -/
private theorem OctahedralTucker_searchReducible_leafRel :
    SearchReducible encOctahedralTucker encOctahedralTucker OctahedralTucker
      (leafRel tuckerVertexWidth tuckerN₁ tuckerN₂) :=
  SearchReducible.of_isTotalSearch (isTotalSearch_leafRel length_tuckerN₁ length_tuckerN₂)
    ComputableInPolyTime.id' computableInPolyTime_tuckerExtractSolution
    fun _ _ hw => OctahedralTucker_of_leafRel hw

/-- **`OctahedralTucker` belongs to `PPA`** ([Papadimitriou1994PPAD]; [AisenbergBonetBuss2020]). -/
theorem OctahedralTucker_mem_PPA : OctahedralTucker ∈ PPA encOctahedralTucker :=
  OctahedralTucker_searchReducible_leafRel.mem_PPA OctahedralTucker_mem_FNP
    (leafRel_mem_PPA computableInPolyTime_tuckerVertexWidth computableInPolyTime_tuckerN₁
      computableInPolyTime_tuckerN₂ length_tuckerN₁ length_tuckerN₂)

/-- Polynomial-time search reduction from `OctahedralTucker` to the canonical `PPA`-complete
circuit problem `Leaf` (composing the explicit `leafRel` reduction with
`leafRel_searchReducible_Leaf`, whose instance map uses `exists_endomorphismCodes`). -/
theorem OctahedralTucker_searchReducible_Leaf :
    SearchReducible encOctahedralTucker encLeaf OctahedralTucker Leaf :=
  OctahedralTucker_searchReducible_leafRel.trans
    (leafRel_searchReducible_Leaf computableInPolyTime_tuckerVertexWidth
      computableInPolyTime_tuckerN₁ computableInPolyTime_tuckerN₂ length_tuckerN₁ length_tuckerN₂)

/-- `OctahedralTucker` belongs to `TFNP`. -/
theorem OctahedralTucker_mem_TFNP : OctahedralTucker ∈ TFNP encOctahedralTucker :=
  PPA_subset_TFNP OctahedralTucker_mem_PPA

end Cslib.Complexity
