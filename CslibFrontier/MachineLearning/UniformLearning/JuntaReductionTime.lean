/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.XORSAT.DenseSolve
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.MachineLearning.UniformLearning.JuntaReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListHead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native multi-tape Turing machine complexity of the Lemma 6.37 junta reduction

Provides `ComputableInOWithOutput` bounds for the building blocks and full breadth-first
decision-tree learner of `CslibFrontier.MachineLearning.UniformLearning.JuntaReduction`:

* `computableInO_constTest`: single-pass constant-function testing (Exercise 6.31(a)).
* `computableInO_filterRestriction`: single-pass subcube restriction filtering (Exercise 6.31(b)).
* `computableInO_sliceRows`: single-pass sample-block slicing.
* `computableInO_juntaNodeAction`: per-node decision-tree step invoking the relevant-coordinate
  finder `find`.
* `computableInO_juntaTreeNodes`: full breadth-first decision-tree construction across `2^{k+1}-1`
  disjoint sample blocks (Lemma 6.37 and Exercise 6.31(c)).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, §6.6, Lemma 6.37 and Exercise 6.31,
  pp. 156, 167–168][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Turing.MultiTapeTM Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

/-! ### Structure encodings and input records -/

/-- Binary encoding of a path-constraint entry `(coord, val)`. -/
enc_structure encPathEntry : PathEntry where
  coord : encNat,
  val : encBool

/-- Binary encoding of a path constraint as a list of `PathEntry`s. -/
abbrev encPath : PathConstraint ↪ List Bool :=
  encList encPathEntry

/-- Binary encoding of an active heap decision-tree node. -/
enc_structure encTreeNode : TreeNode where
  leafVal : encBool,
  branchCoord : (encOption encNat)

/-- Binary encoding of a heap decision-tree entry (`Option TreeNode`). -/
abbrev encTreeEntry : TreeEntry ↪ List Bool :=
  encOption encTreeNode

/-- Encoding of `JuntaConfig π` with unary `dim`, `juntaSize` and binary sample budgets. -/
enc_structure encJuntaConfig (π : Type) (encP : π ↪ List Bool) : JuntaConfig π where
  param : encP,
  dim : encUnary,
  juntaSize : encUnary,
  constSamples : encNat,
  findSamples : encNat

/-- Encoding of `FindInput π` with unary `dim`, `juntaSize` and dense system `rows`. -/
enc_structure encFindInput (π : Type) (encP : π ↪ List Bool) : FindInput π where
  param : encP,
  dim : encUnary,
  juntaSize : encUnary,
  rows : Dense.encSystem

/-- Encoding of `NodeActionResult`. -/
enc_structure encNodeActionResult : NodeActionResult where
  entry : encTreeEntry,
  branchCoord : (encOption encNat)

/-- Filter specification `(dim, path)` passed to `filterRestriction`. -/
structure FilterSpec where
  /-- Ambient dimension `n`. -/
  dim : ℕ
  /-- Subcube path constraint `ρ`. -/
  path : PathConstraint

/-- Encoding of `FilterSpec` with unary dimension and binary path constraint. -/
enc_structure encFilterSpec : FilterSpec where
  dim : encUnary,
  path : encPath

/-- Input to `sliceRows`: skip `skip` rows and take `count` rows from `rows`. -/
structure SliceInput where
  /-- Number of leading rows to drop. -/
  skip : ℕ
  /-- Maximum number of rows to retain. -/
  count : ℕ
  /-- Dense row system to slice. -/
  rows : Dense.System

/-- Encoding of `SliceInput` with binary indices. -/
enc_structure encSliceInput : SliceInput where
  skip : encNat,
  count : encNat,
  rows : Dense.encSystem

/-- Input to a single node-processing step `juntaNodeAction`. -/
structure NodeActionInput (π : Type) where
  /-- Reduction configuration. -/
  cfg : JuntaConfig π
  /-- Current subcube path constraint. -/
  path : PathConstraint
  /-- Sample block for the current heap node. -/
  block : Dense.System

/-- Encoding of `NodeActionInput π`. -/
enc_structure encNodeActionInput (π : Type) (encP : π ↪ List Bool) : NodeActionInput π where
  cfg : (encJuntaConfig π encP),
  path : encPath,
  block : Dense.encSystem

/-- Input to `juntaTreeNodes`: reduction configuration and list of heap sample blocks. -/
structure TreeNodesInput (π : Type) where
  /-- Reduction configuration. -/
  cfg : JuntaConfig π
  /-- Sample blocks indexed by heap node. -/
  blocks : List Dense.System

/-- Encoding of `TreeNodesInput π`. -/
enc_structure encTreeNodesInput (π : Type) (encP : π ↪ List Bool) : TreeNodesInput π where
  cfg : (encJuntaConfig π encP),
  blocks : (encList Dense.encSystem)

/-- Dropping a prefix of a list cannot increase its `encList`-encoded bit length. -/
theorem length_encList_drop_le {α : Type} (enc : α ↪ List Bool) (k : ℕ) (l : List α) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      exact (ih k).trans (Nat.le_add_left _ _)

/-! ### Constant test, restriction filter, and row slicing -/

private def constTestNext (p : (Bool × Bool) × Dense.Row) : Bool × Bool :=
  (p.1.1 || !p.2.rhs, p.1.2 || p.2.rhs)

private def constTestFinish (s : Bool × Bool) : Option Bool :=
  if s.1 && !s.2 then some false else if !s.1 && s.2 then some true else none

private theorem constTest_foldl_eq (rows : Dense.System) :
    constTestFinish (rows.foldl (fun s r => constTestNext (s, r)) (false, false)) =
      constTest rows := by
  have haux : ∀ (G : Dense.System) (s : Bool × Bool),
      G.foldl (fun acc r => constTestNext (acc, r)) s =
        (s.1 || G.any (fun r => !r.rhs), s.2 || G.any (fun r => r.rhs)) := by
    intro G
    induction G with
    | nil =>
      intro s
      simp
    | cons r G ih =>
      intro s
      rw [List.foldl_cons, ih]
      simp [constTestNext, Bool.or_assoc]
  rw [haux]
  cases rows with
  | nil => simp [constTestFinish, constTest]
  | cons r rest =>
    simp only [Bool.false_or, List.any_cons, constTest, constTestFinish]
    cases hr : r.rhs
    · by_cases hall : ∀ e ∈ rest, e.rhs = false
      · have hany : rest.any (fun e => e.rhs) = false := by
          rw [List.any_eq_false]
          intro e he
          simp [hall e he]
        simpa [hany] using hall
      · have hany : rest.any (fun e => e.rhs) = true := by
          rw [List.any_eq_true]
          push Not at hall
          obtain ⟨e, he, hne⟩ := hall
          exact ⟨e, he, by cases hre : e.rhs <;> simp_all⟩
        simp [hall, hany]
    · by_cases hall : ∀ e ∈ rest, e.rhs = true
      · have hany : rest.any (fun e => !e.rhs) = false := by
          rw [List.any_eq_false]
          intro e he
          simp [hall e he]
        simpa [hany] using hall
      · have hany : rest.any (fun e => !e.rhs) = true := by
          rw [List.any_eq_true]
          push Not at hall
          obtain ⟨e, he, hne⟩ := hall
          exact ⟨e, he, by cases hre : e.rhs <;> simp_all⟩
        simp [hall, hany]

/-- Native multi-tape Turing machine complexity of `constTest`: runs in a single streaming pass
over `rows`, taking time and space `O((rows.length + 1) * (maxRowWidth rows + 1) ^ D)`. -/
theorem computableInO_constTest :
    ∃ D : ℕ, ComputableInOWithOutput constTest Dense.encSystem (encOption encBool)
      (fun rows => (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ D)
      (fun rows => (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ D) := by
  have hnext : ComputableInPolyTime constTestNext (encProd (encProd encBool encBool) Dense.encRow)
      (encProd encBool encBool) := by
    unfold constTestNext
    polytime
  have hfinish : ComputableInPolyTime constTestFinish
      (encProd encBool encBool) (encOption encBool) := by
    unfold constTestFinish
    polytime
  let lMax : (Bool × Bool) × Dense.System → ℕ := fun p => 2 * Dense.maxRowWidth p.2 + 5
  obtain ⟨D, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := Dense.encRow) (encS := encProd encBool encBool) (encOut := encOption encBool)
    hnext hfinish (lMax := lMax)
    (fun p j _ => by
      dsimp only [lMax]
      enc_len)
    (fun p j hj => by
      have := Dense.length_encRow_le_of_mem (List.getElem_mem hj)
      dsimp only [lMax]
      omega)
  have hpair : ComputableInOWithOutput (fun rows : Dense.System => ((false, false), rows))
      Dense.encSystem (encProd (encProd encBool encBool) Dense.encSystem)
      (fun rows => (Dense.encSystem rows).length) (fun rows => (Dense.encSystem rows).length) := by
    have h0 := (ComputableInOWithOutput.constZero (encIn := Dense.encSystem)
      (encMid := encProd encBool encBool) (false, false)).prod ComputableInOWithOutput.id'
    exact h0.mono 2 (fun _ => by omega) (fun _ => by omega)
  have hcomp := (hsf.comp hpair).of_enc_eq fun rows =>
    congrArg (encOption encBool) (constTest_foldl_eq rows).symm
  have hbound (rows : Dense.System) :
      (Dense.encSystem rows).length + (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        (7 ^ max D 1 + 6) * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1 + 1) := by
    have hsys := Dense.length_encSystem_le rows
    have hD1 : Dense.maxRowWidth rows + 1 ≤ (Dense.maxRowWidth rows + 1) ^ max D 1 :=
      Nat.le_self_pow (by omega) _
    have hpow : (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1 :=
      (Nat.pow_le_pow_left (by omega : 2 * Dense.maxRowWidth rows + 5 + 1 ≤
          7 * (Dense.maxRowWidth rows + 1)) D).trans
        ((Nat.pow_le_pow_right (by omega) (le_max_left D 1)).trans_eq (Nat.mul_pow _ _ _))
    have h5 : (Dense.encSystem rows).length ≤
        5 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by
      calc (Dense.encSystem rows).length
          ≤ rows.length * (4 * Dense.maxRowWidth rows + 5) := hsys
        _ ≤ rows.length * (5 * (Dense.maxRowWidth rows + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 5 * (rows.length * (Dense.maxRowWidth rows + 1)) := by ring
        _ ≤ 5 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.le_succ _) hD1)
    have h6 : (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
        7 ^ max D 1 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by
      calc _ ≤ (rows.length + 1) * (7 ^ max D 1 * (Dense.maxRowWidth rows + 1) ^ max D 1) :=
            Nat.mul_le_mul_left _ hpow
        _ = 7 ^ max D 1 * ((rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1) := by ring
    set X := (rows.length + 1) * (Dense.maxRowWidth rows + 1) ^ max D 1
    set C := 7 ^ max D 1
    calc (Dense.encSystem rows).length +
            (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D
        ≤ 5 * X + C * X := Nat.add_le_add h5 h6
      _ = (C + 5) * X := by ring
      _ ≤ (C + 6) * (X + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ X)
  refine ⟨max D 1, hcomp.mono (7 ^ max D 1 + 6) (fun rows => hbound rows) (fun rows => ?_)⟩
  have h1 : (2 * Dense.maxRowWidth rows + 5 + 1) ^ D ≤
      (rows.length + 1) * (2 * Dense.maxRowWidth rows + 5 + 1) ^ D :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.add_le_add_left h1 _).trans (hbound rows)

/-- Native multi-tape Turing machine complexity of `filterRestriction`: linear in `rows.length`
times a polynomial in `dim`, `path`, and maximum row width. -/
theorem computableInO_filterRestriction :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : FilterSpec × Dense.System => filterRestriction q.1.dim q.1.path q.2)
      (encProd encFilterSpec Dense.encSystem) Dense.encSystem
      (fun q => (encProd encFilterSpec Dense.encSystem q).length +
        (q.2.length + 1) *
          ((encFilterSpec q.1).length +
            listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ d)
      (fun q => (encProd encFilterSpec Dense.encSystem q).length +
        (q.2.length + 1) *
          ((encFilterSpec q.1).length +
            listMax (fun r => (Dense.encRow r).length) q.2 + 1) ^ d) := by
  let perRow : FilterSpec × Dense.Row → Dense.System :=
    fun p => if matchesPath p.1.path p.2.coeffs then
      [⟨dropByPath p.1.dim p.1.path p.2.coeffs, p.2.rhs⟩] else []
  have hper : ComputableInPolyTime perRow
      (encProd encFilterSpec Dense.encRow) Dense.encSystem := by
    unfold perRow matchesPath dropByPath freeIndices
    polytime
  exact computableInO_streamFlatMapWith perRow hper

private structure SliceState where
  skip : ℕ
  count : ℕ
  idx : ℕ

private enc_structure encSliceState : SliceState where
  skip : encNat,
  count : encNat,
  idx : encNat

private def sliceNext (p : SliceState × Dense.Row) : SliceState :=
  ⟨p.1.skip, p.1.count, p.1.idx + 1⟩

private def sliceEmit (p : SliceState × Dense.Row) : Dense.System :=
  if decide (p.1.skip ≤ p.1.idx) then
    if decide (p.1.idx < p.1.skip + p.1.count) then [p.2] else []
  else []

private theorem sliceState_streamState (lo len idx : ℕ) (L : Dense.System) (j : ℕ) :
    streamState (SliceState.mk lo len idx) sliceNext L j =
      ⟨lo, len, idx + (L.take j).length⟩ := by
  have hfold : ∀ (M : Dense.System) (c : ℕ),
      M.foldl (fun acc r => sliceNext (acc, r)) ⟨lo, len, c⟩ = ⟨lo, len, c + M.length⟩ := by
    intro M
    induction M with
    | nil =>
      intro c
      simp
    | cons r M ih =>
      intro c
      rw [List.foldl_cons]
      exact (ih (c + 1)).trans (by
        simp only [List.length_cons, SliceState.mk.injEq, true_and]
        omega)
  exact hfold (L.take j) idx

private theorem sliceEmit_streamEmit_eq (lo len idx : ℕ) (L : Dense.System) :
    Dense.encSystem ((L.drop (lo - idx)).take (lo + len - max lo idx)) =
      streamEmit sliceNext (fun p => Dense.encSystem (sliceEmit p)) ⟨lo, len, idx⟩ L := by
  induction L generalizing idx with
  | nil => simp [streamEmit]
  | cons r L ih =>
    simp only [streamEmit, sliceNext, ← ih]
    by_cases h1 : lo ≤ idx
    · have hs0 : lo - idx = 0 := by omega
      have hs1 : lo - (idx + 1) = 0 := by omega
      have hm0 : max lo idx = idx := max_eq_right h1
      have hm1 : max lo (idx + 1) = idx + 1 := max_eq_right (by omega)
      rw [hs0, hs1, hm0, hm1, List.drop_zero, List.drop_zero]
      by_cases h2 : idx < lo + len
      · have he : sliceEmit (⟨lo, len, idx⟩, r) = [r] := by simp [sliceEmit, h1, h2]
        have hsucc : lo + len - idx = (lo + len - (idx + 1)) + 1 := by omega
        rw [he, hsucc, List.take_succ_cons, encList_cons, encList_cons, encList_nil,
          List.append_nil]
      · have he : sliceEmit (⟨lo, len, idx⟩, r) = [] := by simp [sliceEmit, h1, h2]
        have hz0 : lo + len - idx = 0 := by omega
        have hz1 : lo + len - (idx + 1) = 0 := by omega
        rw [he, hz0, hz1, List.take_zero, List.take_zero, encList_nil, List.nil_append]
    · have he : sliceEmit (⟨lo, len, idx⟩, r) = [] := by simp [sliceEmit, h1]
      have hs : lo - idx = (lo - (idx + 1)) + 1 := by omega
      have hm0 : max lo idx = lo := max_eq_left (by omega)
      have hm1 : max lo (idx + 1) = lo := max_eq_left (by omega)
      rw [he, hs, hm0, hm1, List.drop_succ_cons, encList_nil, List.nil_append]

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  by_cases h0 : a + b = 0
  · simp [h0]
  · have hsum : (a + b).size ≤ max a.size b.size + 1 := by
      apply Nat.size_le.mpr
      have h1 : a < 2 ^ max a.size b.size :=
        (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have h2 : b < 2 ^ max a.size b.size :=
        (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      rw [pow_succ]
      omega
    omega

private theorem computableInO_sliceRows_core :
    ∃ ds : ℕ, ComputableInOWithOutput
      (fun p : SliceState × Dense.System =>
        (p.2.drop (p.1.skip - p.1.idx)).take (p.1.skip + p.1.count - max p.1.skip p.1.idx))
      (encProd encSliceState Dense.encSystem) Dense.encSystem
      (fun p => (encProd encSliceState Dense.encSystem p).length +
        (p.2.length + 1) *
          (p.1.skip.size + p.1.count.size + p.1.idx.size +
            p.2.length.size + Dense.maxRowWidth p.2 + 1 + 1) ^ ds)
      (fun p =>
        (p.1.skip.size + p.1.count.size + p.1.idx.size +
          p.2.length.size + Dense.maxRowWidth p.2 + 1 + 1) ^ ds +
        (p.2.length + 1) * (Dense.maxRowWidth p.2 + 1)) := by
  have hnext : ComputableInPolyTime sliceNext
      (encProd encSliceState Dense.encRow) encSliceState := by
    unfold sliceNext
    have hskip : ComputableInPolyTime (fun p : SliceState × Dense.Row => p.1.skip)
        (encProd encSliceState Dense.encRow) encNat :=
      encSliceState_skip_polyTime (ComputableInPolyTime.fst _ _)
    have hcnt : ComputableInPolyTime (fun p : SliceState × Dense.Row => p.1.count)
        (encProd encSliceState Dense.encRow) encNat :=
      encSliceState_count_polyTime (ComputableInPolyTime.fst _ _)
    have hidx : ComputableInPolyTime (fun p : SliceState × Dense.Row => p.1.idx + 1)
        (encProd encSliceState Dense.encRow) encNat :=
      ComputableInPolyTime.binary_add'
        (encSliceState_idx_polyTime (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.const 1)
    exact encSliceState_mk_polyTime hskip hcnt hidx
  have hemit : ComputableInPolyTime sliceEmit
      (encProd encSliceState Dense.encRow) Dense.encSystem := by
    unfold sliceEmit
    have hskip := encSliceState_skip_polyTime
      (ComputableInPolyTime.fst encSliceState Dense.encRow)
    have hcnt := encSliceState_count_polyTime
      (ComputableInPolyTime.fst encSliceState Dense.encRow)
    have hidx := encSliceState_idx_polyTime
      (ComputableInPolyTime.fst encSliceState Dense.encRow)
    have hcond1 := ComputableInPolyTime.binary_le' hskip hidx
    have hcond2 := ComputableInPolyTime.binary_lt' hidx
      (ComputableInPolyTime.binary_add' hskip hcnt)
    have hsnd : ComputableInPolyTime (fun p : SliceState × Dense.Row => ([p.2] : Dense.System))
        (encProd encSliceState Dense.encRow) Dense.encSystem :=
      (ComputableInPolyTime.cons' ComputableInPolyTime.id' (ComputableInPolyTime.const [])).comp
        (ComputableInPolyTime.snd encSliceState Dense.encRow)
    exact ComputableInPolyTime.ite' hcond1
      (ComputableInPolyTime.ite' hcond2 hsnd (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  let lMax : SliceState × Dense.System → ℕ :=
    fun p => p.1.skip.size + p.1.count.size + p.1.idx.size +
      p.2.length.size + Dense.maxRowWidth p.2 + 1
  exact ComputableInOWithOutput.streamFold (encA := Dense.encRow) (encS := encSliceState)
    (encB := Dense.encRow) (encIn := encProd encSliceState Dense.encSystem)
    Prod.fst Prod.snd (fun _ => rfl) hnext hemit
    (g := fun p : SliceState × Dense.System =>
      (p.2.drop (p.1.skip - p.1.idx)).take (p.1.skip + p.1.count - max p.1.skip p.1.idx))
    (fun p => sliceEmit_streamEmit_eq p.1.skip p.1.count p.1.idx p.2) (lMax := lMax)
    (B := fun p => (p.2.length + 1) * (Dense.maxRowWidth p.2 + 1)) 8
    (fun p j hj => by
      rcases p with ⟨⟨lo, len, idx⟩, L⟩
      rw [sliceState_streamState]
      have hadd : (idx + (L.take j).length).size ≤ idx.size + L.length.size + 1 :=
        (Nat.size_le_size (Nat.add_le_add_left ((List.length_take_le j L).trans hj) idx)).trans
          (size_add_le idx L.length)
      have hnatLen (m : ℕ) : (encNat m).length = m.size := by
        rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : (encSliceState ⟨lo, len, idx + (L.take j).length⟩).length ≤
          2 * (encNat lo).length + 2 * (encNat len).length +
            (encNat (idx + (L.take j).length)).length + 3 := by
        enc_len [encSliceState_apply]
      rw [hnatLen, hnatLen, hnatLen] at h1
      dsimp only [lMax]
      omega)
    (fun p j hj => by
      have := Dense.length_encRow_le_of_mem (List.getElem_mem hj)
      dsimp only [lMax]
      omega)
    ⟨5, fun p => by
      dsimp only [Dense.encSystem]
      set sub := (p.2.drop (p.1.skip - p.1.idx)).take (p.1.skip + p.1.count - max p.1.skip p.1.idx)
      have hsub : sub.Sublist p.2 := (List.take_sublist _ _).trans (List.drop_sublist _ _)
      have hmax : ∀ r ∈ sub, (Dense.encRow r).length ≤ 2 * Dense.maxRowWidth p.2 + 2 :=
        fun r hr => Dense.length_encRow_le_of_mem (hsub.subset hr)
      have hl := length_encList_le Dense.encRow _ hmax
      have : sub.length * (2 * (2 * Dense.maxRowWidth p.2 + 2) + 1) ≤
          p.2.length * (5 * (Dense.maxRowWidth p.2 + 1)) :=
        Nat.mul_le_mul hsub.length_le (by omega)
      have hstep : p.2.length * (5 * (Dense.maxRowWidth p.2 + 1)) ≤
          5 * ((p.2.length + 1) * (Dense.maxRowWidth p.2 + 1)) := by
        have := Nat.mul_le_mul_right (Dense.maxRowWidth p.2 + 1) (Nat.le_succ p.2.length)
        linarith
      omega⟩

/-- Native multi-tape Turing machine complexity of slicing `rows.drop skip |>.take count`:
linear in `rows.length` times a polynomial in `log(rows.length)`, `log(skip)`, `log(count)`,
and maximum row width. -/
theorem computableInO_sliceRows :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : SliceInput => (q.rows.drop q.skip).take q.count)
      encSliceInput Dense.encSystem
      (fun q => (encSliceInput q).length +
        (q.rows.length + 1) *
          (q.skip.size + q.count.size + q.rows.length.size + Dense.maxRowWidth q.rows + 1) ^ d)
      (fun q => (encSliceInput q).length +
        (q.rows.length + 1) *
          (q.skip.size + q.count.size + q.rows.length.size +
            Dense.maxRowWidth q.rows + 1) ^ d) := by
  obtain ⟨ds, hsf⟩ := computableInO_sliceRows_core
  let prep : SliceInput → SliceState × Dense.System := fun q => (⟨q.skip, q.count, 0⟩, q.rows)
  have hprep : ComputableInOWithOutput prep encSliceInput (encProd encSliceState Dense.encSystem)
      (fun q => (encSliceInput q).length) (fun q => (encSliceInput q).length) := by
    have hst := encSliceState_mk_inO encSliceInput_skip_inO encSliceInput_count_inO
      (ComputableInOWithOutput.constZero (encIn := encSliceInput) (encMid := encNat) 0)
    exact (hst.prod encSliceInput_rows_inO).mono 8 (fun q => by omega) (fun q => by omega)
  have hcomp := ComputableInOWithOutput.of_enc_eq
    (g := fun q : SliceInput => (q.rows.drop q.skip).take q.count)
    (hsf.comp hprep) fun q => by
      apply congrArg Dense.encSystem
      dsimp only [prep, Function.comp_apply]
      rw [Nat.sub_zero, max_eq_left (Nat.zero_le q.skip), Nat.add_sub_cancel_left]
  let D := max ds 1 + 1
  refine ⟨D, hcomp.mono (2 ^ D + 20) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    set E := (encSliceInput q).length
    set W := q.skip.size + q.count.size + q.rows.length.size + Dense.maxRowWidth q.rows + 1
    set X := (q.rows.length + 1) * W ^ D
    have hpow : (q.skip.size + q.count.size + Nat.size 0 + q.rows.length.size +
        Dense.maxRowWidth q.rows + 1 + 1) ^ ds ≤ 2 ^ D * W ^ D := by
      have hl : q.skip.size + q.count.size + Nat.size 0 + q.rows.length.size +
          Dense.maxRowWidth q.rows + 1 + 1 ≤ 2 * W := by
        simp only [Nat.size_zero]
        dsimp only [W]
        omega
      exact (Nat.pow_le_pow_left hl ds).trans
        ((Nat.pow_le_pow_right (by omega) (by omega : ds ≤ D)).trans_eq (Nat.mul_pow _ _ _))
    have hmul1 : (q.rows.length + 1) * (q.skip.size + q.count.size + Nat.size 0 +
        q.rows.length.size + Dense.maxRowWidth q.rows + 1 + 1) ^ ds ≤ 2 ^ D * X := by
      calc _ ≤ (q.rows.length + 1) * (2 ^ D * W ^ D) := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ D * X := by
            dsimp only [X]
            ring
    have hmul1' : (q.skip.size + q.count.size + Nat.size 0 + q.rows.length.size +
        Dense.maxRowWidth q.rows + 1 + 1) ^ ds ≤ 2 ^ D * X :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos q.rows.length)).trans hmul1
    have hmul2 : (q.rows.length + 1) * (Dense.maxRowWidth q.rows + 1) ≤ X :=
      Nat.mul_le_mul_left _
        ((show Dense.maxRowWidth q.rows + 1 ≤ W by dsimp only [W]; omega).trans
          (Nat.le_self_pow (by omega) _))
    have hprepLen : (encProd encSliceState Dense.encSystem (prep q)).length ≤ 9 * E + 8 := by
      have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
      have h1 : (encProd encSliceState Dense.encSystem (prep q)).length ≤
          4 * (encNat q.skip).length + 4 * (encNat q.count).length +
            2 * (encNat 0).length + (Dense.encSystem q.rows).length + 7 := by
        dsimp only [prep]
        enc_len [encSliceState_apply]
      have hs := encSliceInput_skip_length_le q
      have hc := encSliceInput_count_length_le q
      have hr := encSliceInput_rows_length_le q
      dsimp only [E]
      omega
    have hfin (A B C : ℕ) (hA : A ≤ 10 * E + 10) (hB : B ≤ C * X + X) :
        A + B ≤ (C + 20) * (E + X + 1) := by
      have : (C + 20) * (E + X + 1) = C * E + C * X + C + 20 * E + 20 * X + 20 := by ring
      omega
    dsimp only [prep, Function.comp_apply] at hprepLen ⊢
    change _ ≤ (2 ^ D + 20) * (E + X + 1)
    first
    | (rw [← Nat.add_assoc]; exact hfin _ _ (2 ^ D) (by omega) (by omega))
    | exact hfin _ _ (2 ^ D) (by omega) (by omega)

/-! ### Full Lemma 6.37 decision-tree reduction TM complexity -/

private abbrev encQueue : List (Option PathConstraint) ↪ List Bool :=
  encList (encSilentOption encPath)

private theorem length_filterRestriction_le (n : ℕ) (ρ : PathConstraint) (rows : Dense.System) :
    (filterRestriction n ρ rows).length ≤ rows.length := by
  unfold filterRestriction
  induction rows with
  | nil => simp
  | cons r rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem maxRowWidth_filterRestriction_le (n : ℕ) (ρ : PathConstraint)
    (rows : Dense.System) :
    Dense.maxRowWidth (filterRestriction n ρ rows) ≤ n := by
  refine listMax_le fun r hr => ?_
  unfold filterRestriction at hr
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hr
  split_ifs at he with hm
  · simp only [List.mem_singleton] at he
    subst he
    simp only [dropByPath, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · simp at he

private theorem length_encSystem_filterRestriction_le (n : ℕ) (ρ : PathConstraint)
    (rows : Dense.System) :
    (Dense.encSystem (filterRestriction n ρ rows)).length ≤
      5 * ((rows.length + 1) * (n + 1)) := by
  have hsys := Dense.length_encSystem_le (filterRestriction n ρ rows)
  have hlen := length_filterRestriction_le n ρ rows
  have hW := maxRowWidth_filterRestriction_le n ρ rows
  have h1 : (filterRestriction n ρ rows).length * (4 * Dense.maxRowWidth
      (filterRestriction n ρ rows) + 5) ≤ rows.length * (5 * (n + 1)) :=
    Nat.mul_le_mul hlen (by omega)
  have h2 : rows.length * (5 * (n + 1)) ≤ 5 * ((rows.length + 1) * (n + 1)) := by
    have := Nat.mul_le_mul_right (n + 1) (Nat.le_succ rows.length)
    linarith
  exact hsys.trans (h1.trans h2)

/-- Argument passed to `find` inside `juntaNodeAction`. -/
@[expose] def juntaFindArg {π : Type} (cfg : JuntaConfig π) (ρ : PathConstraint)
    (B : Dense.System) : FindInput π :=
  ⟨cfg.param, (freeIndices cfg.dim ρ).length, cfg.juntaSize - ρ.length,
    ((filterRestriction cfg.dim ρ B).drop cfg.constSamples).take cfg.findSamples⟩

private theorem computableInPolyTime_freeIndices :
    ComputableInPolyTime (fun p : FilterSpec => freeIndices p.dim p.path)
      encFilterSpec (encList encNat) := by
  have hrange : ComputableInPolyTime (fun p : FilterSpec => List.range p.dim)
      encFilterSpec (encList encNat) :=
    ComputableInPolyTime.range_binary' (encFilterSpec_dim_polyTime ComputableInPolyTime.id')
  have hfilt : ComputableInPolyTime
      (fun q : FilterSpec × ℕ => !q.1.path.any fun pb => pb.coord == q.2)
      (encProd encFilterSpec encNat) encBool := by
    polytime
  exact (ComputableInPolyTime.filterWith (encIn := encFilterSpec)
    (encA := encNat) (encP := encFilterSpec)
    hfilt (ComputableInPolyTime.id' (encIn := encFilterSpec)) hrange).of_enc_eq
    fun p => congrArg (encList encNat) (by unfold freeIndices; rfl)

private structure NodePackInput where
  constRes : Option Bool
  atDepthCap : Bool
  free : List ℕ
  found : Option ℕ

private enc_structure encNodePackInput : NodePackInput where
  constRes : (encOption encBool),
  atDepthCap : encBool,
  free : (encList encNat),
  found : (encSilentOption encNat)

private def juntaNodePack (p : NodePackInput) : NodeActionResult :=
  match p.constRes with
  | some b => ⟨some ⟨b, none⟩, none⟩
  | none =>
    if p.atDepthCap then ⟨some ⟨false, none⟩, none⟩
    else
      match p.found with
      | none => ⟨some ⟨false, none⟩, none⟩
      | some j =>
        match p.free[j]? with
        | none => ⟨some ⟨false, none⟩, none⟩
        | some i => ⟨some ⟨false, some i⟩, some i⟩

private theorem computableInPolyTime_juntaNodePack :
    ComputableInPolyTime juntaNodePack encNodePackInput encNodeActionResult := by
  have hct_some : ComputableInPolyTime (fun p : NodePackInput => p.constRes.isSome)
      encNodePackInput encBool := by
    polytime
  have hct_val : ComputableInPolyTime
      (fun p : NodePackInput => NodeActionResult.mk (some ⟨p.constRes.getD false, none⟩) none)
      encNodePackInput encNodeActionResult := by
    polytime
  have hopt_some : ComputableInPolyTime (fun p : NodePackInput => p.found.isSome)
      encNodePackInput encBool :=
    ((ComputableInDegree.isSome (enc := encNat)).inO_one.computableInPolyTime
      .self .self).comp (encNodePackInput_found_polyTime ComputableInPolyTime.id')
  have hopt_val : ComputableInPolyTime (fun p : NodePackInput => p.found.getD 0)
      encNodePackInput encNat :=
    ((ComputableInDegree.getD (enc₁ := encNat) 0).inO_one.computableInPolyTime
      .self .self).comp (encNodePackInput_found_polyTime ComputableInPolyTime.id')
  have hget : ComputableInPolyTime (fun p : NodePackInput => p.free[p.found.getD 0]?)
      encNodePackInput (encOption encNat) := by
    have hfree_p := encNodePackInput_free_polyTime ComputableInPolyTime.id'
    have hlen : ComputableInPolyTime (fun p : NodePackInput => p.free.length)
        encNodePackInput encUnary :=
      ((ComputableInOWithOutput.listLengthUnary encNat).computableInPolyTime
        .self .self).comp hfree_p
    have hlt : ComputableInPolyTime
        (fun p : NodePackInput => decide (p.found.getD 0 < p.free.length))
        encNodePackInput encBool :=
      (ComputableInPolyTime.binary_lt' hopt_val
        (ComputableInPolyTime.unary_to_binary.comp hlen)).of_enc_eq fun _ => rfl
    have hclamped : ComputableInPolyTime
        (fun p : NodePackInput => if p.found.getD 0 < p.free.length then p.found.getD 0 else 0)
        encNodePackInput encNat :=
      (ComputableInPolyTime.ite' hlt hopt_val (ComputableInPolyTime.const 0)).of_enc_eq
        fun p => by by_cases h : p.found.getD 0 < p.free.length <;> simp [h]
    have hidxU : ComputableInPolyTime
        (fun p : NodePackInput => if p.found.getD 0 < p.free.length then p.found.getD 0 else 0)
        encNodePackInput encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hclamped (bound := fun p => p.free.length)
        hlen fun p => by split_ifs <;> omega
    exact (ComputableInPolyTime.ite' hlt
      (ComputableInPolyTime.getElem? (encA := encNat) hfree_p hidxU)
      (ComputableInPolyTime.const none)).of_enc_eq fun p => congrArg (encOption encNat) (by
        by_cases h : p.found.getD 0 < p.free.length <;> simp [h])
  have hfinish : ComputableInPolyTime
      (fun o : Option ℕ =>
        if o.isSome then NodeActionResult.mk (some ⟨false, some (o.getD 0)⟩) (some (o.getD 0))
        else ⟨some ⟨false, none⟩, none⟩)
      (encOption encNat) encNodeActionResult := by
    polytime
  have hbranch := ComputableInPolyTime.ite' hct_some hct_val
    (ComputableInPolyTime.ite' (encNodePackInput_atDepthCap_polyTime ComputableInPolyTime.id')
      (ComputableInPolyTime.const (NodeActionResult.mk (some ⟨false, none⟩) none))
      (ComputableInPolyTime.ite' hopt_some (hfinish.comp hget)
        (ComputableInPolyTime.const (NodeActionResult.mk (some ⟨false, none⟩) none))))
  exact hbranch.of_enc_eq fun p => congrArg encNodeActionResult (by
    rcases p with ⟨ct, b, fr, oj⟩
    cases ct with
    | some v => rfl
    | none =>
      cases b with
      | true => rfl
      | false =>
        cases oj with
        | none => rfl
        | some j =>
          simp only [juntaNodePack, Function.comp_apply, Option.isSome_none, Option.isSome_some,
            Option.getD_some, Bool.false_eq_true, ↓reduceIte]
          cases fr[j]? <;> rfl)

/-- Combined polynomial width parameter for a single `juntaNodeAction` call. -/
@[expose] def nodeActionWidth {π : Type} (q : NodeActionInput π) : ℕ :=
  q.cfg.dim + q.cfg.juntaSize + q.cfg.constSamples.size + q.cfg.findSamples.size +
    q.block.length.size + Dense.maxRowWidth q.block + (encPath q.path).length + 1

private theorem nat_mono_step (E Xq a b C k : ℕ) (h1 : a ≤ k * E + k * Xq) (h2 : b ≤ C * Xq) :
    a + b ≤ (C + k) * (E + Xq + 1) := by
  have : (C + k) * (E + Xq + 1) = C * E + C * Xq + C + k * E + k * Xq + k := by ring
  omega

private theorem nodeAction_filter_and_slices {π : Type} (encP : π ↪ List Bool) :
    ∃ D : ℕ,
      let encQ := encNodeActionInput π encP
      let Bnd (q : NodeActionInput π) :=
        (encQ q).length + (q.block.length + 1) * nodeActionWidth q ^ D
      ComputableInOWithOutput
        (fun q : NodeActionInput π =>
          constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples))
        encQ (encOption encBool) Bnd Bnd ∧
      ComputableInOWithOutput
        (fun q : NodeActionInput π =>
          ((filterRestriction q.cfg.dim q.path q.block).drop q.cfg.constSamples).take
            q.cfg.findSamples)
        encQ Dense.encSystem Bnd Bnd := by
  let encQ := encNodeActionInput π encP
  have hcfg := encNodeActionInput_cfg_inO π encP
  have hρ := encNodeActionInput_path_inO π encP
  have hB := encNodeActionInput_block_inO π encP
  have hn := (encJuntaConfig_dim_inO π encP).comp_linear hcfg
  have hm₀ := (encJuntaConfig_constSamples_inO π encP).comp_linear hcfg
  have hM := (encJuntaConfig_findSamples_inO π encP).comp_linear hcfg
  obtain ⟨dF, hF⟩ := computableInO_filterRestriction
  obtain ⟨dS, hS⟩ := computableInO_sliceRows
  obtain ⟨dC, hC⟩ := computableInO_constTest
  let D := max (max dF dS) dC + 2
  let X (q : NodeActionInput π) := (q.block.length + 1) * nodeActionWidth q ^ D
  let Bnd (q : NodeActionInput π) := (encQ q).length + X q
  have hnat (m : ℕ) : (encNat m).length = m.size := by rw [encNat_apply, Nat.size_eq_bits_len]
  have hW_X (q : NodeActionInput π) : nodeActionWidth q ≤ X q :=
    (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hmulX (q : NodeActionInput π) {m a d : ℕ} (hm : m ≤ q.block.length)
      (ha : a ≤ 10 * nodeActionWidth q) (hd : d ≤ D) :
      (m + 1) * a ^ d ≤ 10 ^ D * X q := by
    have h1 : a ^ d ≤ 10 ^ D * nodeActionWidth q ^ D :=
      (Nat.pow_le_pow_left ha d).trans
        ((Nat.pow_le_pow_right (by dsimp only [nodeActionWidth]; omega) hd).trans_eq
          (Nat.mul_pow _ _ _))
    calc (m + 1) * a ^ d
        ≤ (q.block.length + 1) * (10 ^ D * nodeActionWidth q ^ D) :=
          Nat.mul_le_mul (Nat.add_le_add_right hm 1) h1
      _ = 10 ^ D * X q := by
          dsimp only [X]
          ring
  have hR : ComputableInOWithOutput
      (fun q : NodeActionInput π => filterRestriction q.cfg.dim q.path q.block)
      encQ Dense.encSystem Bnd Bnd := by
    have hspec := encFilterSpec_mk_inO hn hρ
    refine ((hF.comp (hspec.prod hB)).of_enc_eq fun _ => rfl).mono (10 ^ D + 12)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE1 : (encFilterSpec ⟨q.cfg.dim, q.path⟩).length ≤
          2 * q.cfg.dim + (encPath q.path).length + 1 := by
        enc_len [encFilterSpec_apply]
      have hlistM : listMax (fun r => (Dense.encRow r).length) q.block ≤
          2 * Dense.maxRowWidth q.block + 2 :=
        listMax_le fun r hr => Dense.length_encRow_le_of_mem hr
      have hEsys : (Dense.encSystem q.block).length ≤ (encQ q).length :=
        encNodeActionInput_block_length_le π encP q
      have hEss : (encProd encFilterSpec Dense.encSystem
          (⟨q.cfg.dim, q.path⟩, q.block)).length ≤ 4 * nodeActionWidth q + (encQ q).length := by
        have h1 : (encProd encFilterSpec Dense.encSystem
            (⟨q.cfg.dim, q.path⟩, q.block)).length ≤
            2 * (encFilterSpec ⟨q.cfg.dim, q.path⟩).length + 1 +
              (Dense.encSystem q.block).length := by
          enc_len
        dsimp only [nodeActionWidth] at *
        omega
      have hp := hmulX q le_rfl
        (a := (encFilterSpec ⟨q.cfg.dim, q.path⟩).length +
          listMax (fun r => (Dense.encRow r).length) q.block + 1) (d := dF)
        (by dsimp only [nodeActionWidth]; omega) (by omega)
      have := hW_X q
      dsimp only [encQ, Bnd, Function.comp_apply] at hEss ⊢
      rw [← Nat.add_assoc]
      exact nat_mono_step _ _ _ _ (10 ^ D) 12 (by omega) hp
  have hsliceAux (skipFn countFn : NodeActionInput π → ℕ)
      (hskip : ComputableInOWithOutput skipFn encQ encNat
        (fun q => (encQ q).length) (fun q => (encQ q).length))
      (hcnt : ComputableInOWithOutput countFn encQ encNat
        (fun q => (encQ q).length) (fun q => (encQ q).length))
      (hsz : ∀ q, (skipFn q).size + (countFn q).size ≤
        q.cfg.constSamples.size + q.cfg.findSamples.size) :
      ComputableInOWithOutput
        (fun q : NodeActionInput π =>
          ((filterRestriction q.cfg.dim q.path q.block).drop (skipFn q)).take (countFn q))
        encQ Dense.encSystem Bnd Bnd := by
    have hin := encSliceInput_mk_inO hskip hcnt hR
    refine ((hS.comp hin).of_enc_eq fun _ => rfl).mono (10 ^ D + 24)
      (fun q => ?_) (fun q => ?_)
    all_goals
      set R := filterRestriction q.cfg.dim q.path q.block
      have hRlen : R.length ≤ q.block.length := length_filterRestriction_le _ _ _
      have hRW : Dense.maxRowWidth R ≤ q.cfg.dim := maxRowWidth_filterRestriction_le _ _ _
      have hRsz : R.length.size ≤ q.block.length.size := Nat.size_le_size hRlen
      have hRenc : (Dense.encSystem R).length ≤ 5 * X q :=
        (length_encSystem_filterRestriction_le _ _ _).trans
          (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _
            ((show q.cfg.dim + 1 ≤ nodeActionWidth q by dsimp only [nodeActionWidth]; omega).trans
              (Nat.le_self_pow (by omega) _))))
      have h0L : (encSliceInput ⟨skipFn q, countFn q, R⟩).length ≤
          6 * nodeActionWidth q + (Dense.encSystem R).length := by
        have h1 : (encSliceInput ⟨skipFn q, countFn q, R⟩).length ≤
            2 * (encNat (skipFn q)).length + 2 * (encNat (countFn q)).length +
              (Dense.encSystem R).length + 3 := by
          enc_len [encSliceInput_apply]
        rw [hnat, hnat] at h1
        have := hsz q
        dsimp only [nodeActionWidth]
        omega
      have hp := hmulX q hRlen
        (a := (skipFn q).size + (countFn q).size + R.length.size + Dense.maxRowWidth R + 1)
        (d := dS) (by have := hsz q; dsimp only [nodeActionWidth]; omega) (by omega)
      have := hW_X q
      dsimp only [Bnd, Function.comp_apply] at *
      rw [← Nat.add_assoc]
      exact nat_mono_step _ _ _ _ (10 ^ D) 24 (by omega) hp
  have hR0 : ComputableInOWithOutput
      (fun q : NodeActionInput π =>
        (filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples)
      encQ Dense.encSystem Bnd Bnd :=
    (hsliceAux (fun _ => 0) (fun q => q.cfg.constSamples)
      ((ComputableInOWithOutput.constZero (encIn := encQ) (encMid := encNat) 0).mono 1
        (fun _ => by omega) (fun _ => Nat.zero_le _)) hm₀
      (fun q => by simp)).of_enc_eq fun q => congrArg Dense.encSystem (by simp)
  have hct : ComputableInOWithOutput
      (fun q : NodeActionInput π =>
        constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples))
      encQ (encOption encBool) Bnd Bnd := by
    refine (hC.comp hR0).mono (10 ^ D + 10) (fun q => ?_) (fun q => ?_)
    all_goals
      set R := filterRestriction q.cfg.dim q.path q.block
      have htl : (R.take q.cfg.constSamples).length ≤ q.block.length :=
        (List.length_take_le' q.cfg.constSamples R).trans (length_filterRestriction_le _ _ _)
      have htw : Dense.maxRowWidth (R.take q.cfg.constSamples) ≤ q.cfg.dim :=
        listMax_le fun r hr =>
          (Dense.length_coeffs_le_maxRowWidth (List.mem_of_mem_take hr)).trans
            (maxRowWidth_filterRestriction_le _ _ _)
      have hp := hmulX q htl (a := Dense.maxRowWidth (R.take q.cfg.constSamples) + 1) (d := dC)
        (by dsimp only [nodeActionWidth]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact nat_mono_step _ _ _ _ (10 ^ D) 10 (by omega) hp
  exact ⟨D, hct, hsliceAux (fun q => q.cfg.constSamples) (fun q => q.cfg.findSamples) hm₀ hM
    (fun _ => le_rfl)⟩

private theorem nodeAction_meta_ops {π : Type} (encP : π ↪ List Bool) :
    ∃ D : ℕ,
      let encQ := encNodeActionInput π encP
      let Bnd (q : NodeActionInput π) :=
        (encQ q).length + (q.block.length + 1) * nodeActionWidth q ^ D
      ComputableInOWithOutput (fun q : NodeActionInput π => freeIndices q.cfg.dim q.path)
        encQ (encList encNat) Bnd Bnd ∧
      ComputableInOWithOutput
        (fun q : NodeActionInput π => q.cfg.juntaSize - q.path.length)
        encQ encUnary Bnd Bnd ∧
      ComputableInOWithOutput
        (fun q : NodeActionInput π => decide (q.cfg.juntaSize ≤ q.path.length))
        encQ encBool Bnd Bnd := by
  let encQ := encNodeActionInput π encP
  have hcfg := encNodeActionInput_cfg_inO π encP
  have hρ := encNodeActionInput_path_inO π encP
  have hn := (encJuntaConfig_dim_inO π encP).comp_linear hcfg
  have hk := (encJuntaConfig_juntaSize_inO π encP).comp_linear hcfg
  obtain ⟨dFree, hfree_o⟩ := computableInPolyTime_freeIndices.exists_computableInO_pow
  have hsub_poly : ComputableInPolyTime (fun p : FilterSpec => p.dim - p.path.length)
      encFilterSpec encUnary := by
    polytime
  obtain ⟨dSub, hsub_o⟩ := hsub_poly.exists_computableInO_pow
  have hle_poly : ComputableInPolyTime (fun p : FilterSpec => decide (p.dim ≤ p.path.length))
      encFilterSpec encBool := by
    polytime
  obtain ⟨dLe, hle_o⟩ := hle_poly.exists_computableInO_pow
  let D := max (max dFree dSub) dLe + 1
  let X (q : NodeActionInput π) := (q.block.length + 1) * nodeActionWidth q ^ D
  let Bnd (q : NodeActionInput π) := (encQ q).length + X q
  have hpowX (q : NodeActionInput π) {a d : ℕ} (ha : a ≤ 10 * nodeActionWidth q) (hd : d ≤ D) :
      a ^ d ≤ 10 ^ D * X q :=
    ((Nat.pow_le_pow_left ha d).trans
      ((Nat.pow_le_pow_right (by dsimp only [nodeActionWidth]; omega) hd).trans_eq
        (Nat.mul_pow _ _ _))).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hfree : ComputableInOWithOutput (fun q : NodeActionInput π => freeIndices q.cfg.dim q.path)
      encQ (encList encNat) Bnd Bnd := by
    refine ((hfree_o.comp (encFilterSpec_mk_inO hn hρ)).of_enc_eq fun _ => rfl).mono (10 ^ D + 10)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE1 : (encFilterSpec ⟨q.cfg.dim, q.path⟩).length ≤
          2 * q.cfg.dim + (encPath q.path).length + 1 := by
        enc_len [encFilterSpec_apply]
      have hp := hpowX q (a := (encFilterSpec ⟨q.cfg.dim, q.path⟩).length + 1) (d := dFree)
        (by dsimp only [nodeActionWidth]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact nat_mono_step _ _ _ _ (10 ^ D) 10 (by omega) hp
  have hk' : ComputableInOWithOutput (fun q : NodeActionInput π => q.cfg.juntaSize - q.path.length)
      encQ encUnary Bnd Bnd := by
    refine ((hsub_o.comp (encFilterSpec_mk_inO hk hρ)).of_enc_eq fun _ => rfl).mono (10 ^ D + 10)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE2 : (encFilterSpec ⟨q.cfg.juntaSize, q.path⟩).length ≤
          2 * q.cfg.juntaSize + (encPath q.path).length + 1 := by
        enc_len [encFilterSpec_apply]
      have hp := hpowX q (a := (encFilterSpec ⟨q.cfg.juntaSize, q.path⟩).length + 1) (d := dSub)
        (by dsimp only [nodeActionWidth]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact nat_mono_step _ _ _ _ (10 ^ D) 10 (by omega) hp
  have hkle : ComputableInOWithOutput
      (fun q : NodeActionInput π => decide (q.cfg.juntaSize ≤ q.path.length))
      encQ encBool Bnd Bnd := by
    refine ((hle_o.comp (encFilterSpec_mk_inO hk hρ)).of_enc_eq fun _ => rfl).mono (10 ^ D + 10)
      (fun q => ?_) (fun q => ?_)
    all_goals
      have hE2 : (encFilterSpec ⟨q.cfg.juntaSize, q.path⟩).length ≤
          2 * q.cfg.juntaSize + (encPath q.path).length + 1 := by
        enc_len [encFilterSpec_apply]
      have hp := hpowX q (a := (encFilterSpec ⟨q.cfg.juntaSize, q.path⟩).length + 1) (d := dLe)
        (by dsimp only [nodeActionWidth]; omega) (by omega)
      dsimp only [encQ, Bnd, Function.comp_apply] at *
      exact nat_mono_step _ _ _ _ (10 ^ D) 10 (by omega) hp
  exact ⟨D, hfree, hk', hkle⟩

private theorem length_encNodePackInput_le {π : Type} {find : FindInput π → Option ℕ}
    (hfind_lt : ∀ q j, find q = some j → j < q.dim) (q : NodeActionInput π) :
    (encNodePackInput
      ⟨constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples),
       decide (q.cfg.juntaSize ≤ q.path.length),
       freeIndices q.cfg.dim q.path,
       find (juntaFindArg q.cfg q.path q.block)⟩).length + 1 ≤
      100 * nodeActionWidth q ^ 2 := by
  have hctL : (encOption encBool
      (constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples))).length ≤
      4 := by
    cases constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples) with
    | none => enc_len
    | some b => cases b <;> enc_len
  have hfrL : (encList encNat (freeIndices q.cfg.dim q.path)).length ≤
      q.cfg.dim * (2 * q.cfg.dim + 1) := by
    have hlen : (freeIndices q.cfg.dim q.path).length ≤ q.cfg.dim := by
      unfold freeIndices
      exact (List.length_filter_le _ _).trans (by simp)
    have hmem : ∀ i ∈ freeIndices q.cfg.dim q.path, (encNat i).length ≤ q.cfg.dim :=
      fun i hi => by
        unfold freeIndices at hi
        exact (length_encNat_le_self i).trans (List.mem_range.mp (List.mem_filter.mp hi).1).le
    exact (length_encList_le encNat _ hmem).trans (Nat.mul_le_mul_right _ hlen)
  have hoptL : (encSilentOption encNat (find (juntaFindArg q.cfg q.path q.block))).length ≤
      q.cfg.dim + 2 := by
    cases hf : find (juntaFindArg q.cfg q.path q.block) with
    | none => enc_len
    | some j =>
      have hlt : j < (freeIndices q.cfg.dim q.path).length := hfind_lt _ j hf
      have hfl : (freeIndices q.cfg.dim q.path).length ≤ q.cfg.dim := by
        unfold freeIndices
        exact (List.length_filter_le _ _).trans (by simp)
      have hj : (encNat j).length ≤ q.cfg.dim := (length_encNat_le_self j).trans (by omega)
      have hlen_opt : (encSilentOption encNat (some j)).length ≤ (encNat j).length + 1 := by
        enc_len
      omega
  have h1 : (encNodePackInput
      ⟨constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples),
       decide (q.cfg.juntaSize ≤ q.path.length),
       freeIndices q.cfg.dim q.path,
       find (juntaFindArg q.cfg q.path q.block)⟩).length ≤
      2 * (encOption encBool
        (constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples))).length +
      2 * (encBool (decide (q.cfg.juntaSize ≤ q.path.length))).length +
      2 * (encList encNat (freeIndices q.cfg.dim q.path)).length +
      (encSilentOption encNat (find (juntaFindArg q.cfg q.path q.block))).length + 5 := by
    enc_len [encNodePackInput_apply]
  have hbL : (encBool (decide (q.cfg.juntaSize ≤ q.path.length))).length = 1 := by enc_len
  have hWpos : 1 ≤ nodeActionWidth q := by
    dsimp only [nodeActionWidth]
    omega
  have hW1 : q.cfg.dim ≤ nodeActionWidth q := by
    dsimp only [nodeActionWidth]
    omega
  have hWsq : q.cfg.dim * (2 * q.cfg.dim + 1) ≤ 3 * nodeActionWidth q ^ 2 := by nlinarith
  have hW2 : nodeActionWidth q ≤ nodeActionWidth q ^ 2 := Nat.le_self_pow (by decide) _
  have h1W : 1 ≤ nodeActionWidth q ^ 2 := Nat.one_le_pow 2 _ hWpos
  omega

/-- **Native multi-tape Turing machine complexity of `juntaNodeAction`**: linear in the block size
`block.length` times a polynomial in `nodeActionWidth q`, plus a single call to `find` on the
filtered sub-block. -/
theorem computableInO_juntaNodeAction {π : Type} {encP : π ↪ List Bool}
    {find : FindInput π → Option ℕ} {T_find S_find : FindInput π → ℕ}
    (hfind : ComputableInOWithOutput find (encFindInput π encP) (encSilentOption encNat)
      T_find S_find)
    (hfind_lt : ∀ q j, find q = some j → j < q.dim) :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun q : NodeActionInput π => juntaNodeAction find q.cfg q.path q.block)
      (encNodeActionInput π encP) encNodeActionResult
      (fun q => (encNodeActionInput π encP q).length +
        (q.block.length + 1) * nodeActionWidth q ^ d +
        T_find (juntaFindArg q.cfg q.path q.block))
      (fun q => (encNodeActionInput π encP q).length +
        (q.block.length + 1) * nodeActionWidth q ^ d +
        S_find (juntaFindArg q.cfg q.path q.block)) := by
  let encQ := encNodeActionInput π encP
  obtain ⟨d1, hct0, hRfind0⟩ := nodeAction_filter_and_slices encP
  obtain ⟨d2, hfree0, hk0, hkle0⟩ := nodeAction_meta_ops encP
  obtain ⟨dP, hpack_o⟩ := computableInPolyTime_juntaNodePack.exists_computableInO_pow
  let D := max (max d1 d2) (2 * dP + 3) + 2
  let X (q : NodeActionInput π) := (q.block.length + 1) * nodeActionWidth q ^ D
  let Bnd (q : NodeActionInput π) := (encQ q).length + X q
  have hWpos (q : NodeActionInput π) : 1 ≤ nodeActionWidth q := by
    dsimp only [nodeActionWidth]
    omega
  have liftBnd {β : Type} {encB : β ↪ List Bool} {g : NodeActionInput π → β} {d0 : ℕ} (hd : d0 ≤ D)
      (h : ComputableInOWithOutput g encQ encB
        (fun q => (encQ q).length + (q.block.length + 1) * nodeActionWidth q ^ d0)
        (fun q => (encQ q).length + (q.block.length + 1) * nodeActionWidth q ^ d0)) :
      ComputableInOWithOutput g encQ encB Bnd Bnd := by
    refine h.mono 1 (fun q => ?_) (fun q => ?_)
    all_goals
      have hp : (q.block.length + 1) * nodeActionWidth q ^ d0 ≤ X q :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hWpos q) hd)
      dsimp only [Bnd]
      omega
  have hct := liftBnd (by omega : d1 ≤ D) hct0
  have hRfind := liftBnd (by omega : d1 ≤ D) hRfind0
  have hfree := liftBnd (by omega : d2 ≤ D) hfree0
  have hk' := liftBnd (by omega : d2 ≤ D) hk0
  have hkle := liftBnd (by omega : d2 ≤ D) hkle0
  have hn' : ComputableInOWithOutput
      (fun q : NodeActionInput π => (freeIndices q.cfg.dim q.path).length)
      encQ encUnary Bnd Bnd :=
    ((ComputableInOWithOutput.listLengthUnary encNat).comp_linear hfree).of_enc_eq fun _ => rfl
  have hparam : ComputableInOWithOutput (fun q : NodeActionInput π => q.cfg.param)
      encQ encP Bnd Bnd :=
    (((encJuntaConfig_param_inO π encP).comp_linear (encNodeActionInput_cfg_inO π encP)).mono 1
      (fun q => by dsimp only [encQ, Bnd]; omega) (fun q => by dsimp only [encQ, Bnd]; omega))
  have hfind_call : ComputableInOWithOutput
      (fun q : NodeActionInput π => find (juntaFindArg q.cfg q.path q.block))
      encQ (encSilentOption encNat)
      (fun q => Bnd q + T_find (juntaFindArg q.cfg q.path q.block))
      (fun q => Bnd q + S_find (juntaFindArg q.cfg q.path q.block)) := by
    have hin : ComputableInOWithOutput
        (fun q : NodeActionInput π => juntaFindArg q.cfg q.path q.block)
        encQ (encFindInput π encP) (fun q => Bnd q) (fun q => Bnd q) :=
      ((encFindInput_mk_inO π encP hparam hn' hk' hRfind).of_enc_eq fun _ => rfl).mono 4
        (fun _ => by omega) (fun _ => by omega)
    refine (hfind.comp hin).mono 1 (fun _ => by omega) (fun _ => by omega)
  have hpackIn : ComputableInOWithOutput
      (fun q : NodeActionInput π => NodePackInput.mk
        (constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples))
        (decide (q.cfg.juntaSize ≤ q.path.length))
        (freeIndices q.cfg.dim q.path)
        (find (juntaFindArg q.cfg q.path q.block)))
      encQ encNodePackInput
      (fun q => Bnd q + T_find (juntaFindArg q.cfg q.path q.block))
      (fun q => Bnd q + S_find (juntaFindArg q.cfg q.path q.block)) :=
    (encNodePackInput_mk_inO hct hkle hfree hfind_call).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hcomp := (hpack_o.comp hpackIn).of_enc_eq
    (g := fun q : NodeActionInput π => juntaNodeAction find q.cfg q.path q.block) fun q => by
      apply congrArg encNodeActionResult
      dsimp only [juntaNodePack, juntaNodeAction, juntaFindArg, Function.comp_apply]
      cases constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples) with
      | some b => rfl
      | none =>
        by_cases h : q.cfg.juntaSize ≤ q.path.length
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          rfl
  refine ⟨D, hcomp.mono (100 ^ dP + 10) (fun q => ?_) (fun q => ?_)⟩
  all_goals
    have hprodL := length_encNodePackInput_le hfind_lt q
    have hPX : ((encNodePackInput
        ⟨constTest ((filterRestriction q.cfg.dim q.path q.block).take q.cfg.constSamples),
         decide (q.cfg.juntaSize ≤ q.path.length),
         freeIndices q.cfg.dim q.path,
         find (juntaFindArg q.cfg q.path q.block)⟩).length + 1) ^ dP ≤
        100 ^ dP * X q :=
      ((Nat.pow_le_pow_left hprodL dP).trans_eq (by rw [Nat.mul_pow, ← pow_mul])).trans
        (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right (hWpos q) (by omega : 2 * dP ≤ D)).trans
            (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
    dsimp only [encQ, Bnd, X, Function.comp_apply] at hPX ⊢
    have hstep (E Xq F P C : ℕ) (hP : P ≤ C * Xq) :
        E + Xq + F + P ≤ (C + 10) * (E + Xq + F + 1) := by
      have : (C + 10) * (E + Xq + F + 1) =
          C * E + C * Xq + C * F + C + 10 * E + 10 * Xq + 10 * F + 10 := by ring
      omega
    exact hstep _ _ _ _ _ hPX

/-! ### Breadth-first fold step and full tree construction -/

private structure BFSAcc where
  queue : List (Option PathConstraint)
  entries : List TreeEntry

private enc_structure encBFSAcc : BFSAcc where
  queue : encQueue,
  entries : (encList encTreeEntry)

private def bfsFoldStep {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (acc : BFSAcc) (B : Dense.System) : BFSAcc :=
  let res := bfsStep find cfg acc.queue B
  ⟨res.queue, res.entry :: acc.entries⟩

private def juntaChildren (p : PathConstraint × Option ℕ) : List (Option PathConstraint) :=
  if p.2.isSome then
    [some (⟨p.2.getD 0, false⟩ :: p.1), some (⟨p.2.getD 0, true⟩ :: p.1)]
  else [none, none]

private theorem computableInPolyTime_juntaChildren :
    ComputableInPolyTime juntaChildren (encProd encPath (encOption encNat)) encQueue := by
  unfold juntaChildren encQueue encPath
  polytime

private theorem juntaNodeAction_bounds {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (ρ : PathConstraint) (B : Dense.System) :
    (∀ i, (juntaNodeAction find cfg ρ B).branchCoord = some i →
      ρ.length < cfg.juntaSize ∧ i < cfg.dim) ∧
    (∀ b i, (juntaNodeAction find cfg ρ B).entry = some ⟨b, some i⟩ → i < cfg.dim) := by
  dsimp only [juntaNodeAction]
  split
  · simp
  · by_cases hk : cfg.juntaSize ≤ ρ.length
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      split
      · simp
      · rename_i j _
        split
        · simp
        · rename_i i hget
          have hi_mem : i ∈ freeIndices cfg.dim ρ := List.mem_of_getElem? hget
          have hi_lt : i < cfg.dim := List.mem_range.mp (List.mem_filter.mp hi_mem).1
          constructor
          · intro i' hi'
            simp only [Option.some.injEq] at hi'
            exact hi' ▸ ⟨by omega, hi_lt⟩
          · intro b i' hi'
            simp only [Option.some.injEq, TreeNode.mk.injEq] at hi'
            exact hi'.2 ▸ hi_lt

private theorem length_encQueue_tail_le (q : List (Option PathConstraint)) :
    (encQueue q.tail).length ≤ (encQueue q).length := by
  cases q with
  | nil => simp
  | cons a t =>
    dsimp only [encQueue, List.tail_cons]
    rw [encList_cons, List.length_append]
    omega

private theorem length_encChildren_le {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (ρ : PathConstraint) (B : Dense.System) :
    let res := juntaNodeAction find cfg ρ B
    (encOption encNat res.branchCoord).length ≤ cfg.dim + 2 ∧
    (encTreeEntry res.entry).length ≤ 2 * cfg.dim + 10 ∧
    (encQueue (juntaChildren (ρ, res.branchCoord))).length ≤
      50 * nodeActionWidth ⟨cfg, ρ, B⟩ := by
  intro res
  have hbnds := juntaNodeAction_bounds find cfg ρ B
  have hoptL : (encOption encNat res.branchCoord).length ≤ cfg.dim + 2 := by
    cases h2 : res.branchCoord with
    | none => enc_len
    | some i =>
      have hni : (encNat i).length ≤ cfg.dim := (length_encNat_le_self i).trans (hbnds.1 i h2).2.le
      have hl : (encOption encNat (some i)).length ≤ (encNat i).length + 1 := by enc_len
      omega
  have heL : (encTreeEntry res.entry).length ≤ 2 * cfg.dim + 10 := by
    cases h1 : res.entry with
    | none =>
      dsimp only [encTreeEntry]
      enc_len
    | some node =>
      rcases node with ⟨b, oi⟩
      cases oi with
      | none =>
        dsimp only [encTreeEntry]
        cases b <;> enc_len [encTreeNode_apply]
      | some i =>
        have hni : (encNat i).length ≤ cfg.dim :=
          (length_encNat_le_self i).trans (hbnds.2 b i h1).le
        have hl : (encTreeEntry (some ⟨b, some i⟩)).length ≤ (encNat i).length + 6 := by
          dsimp only [encTreeEntry]
          cases b <;> enc_len [encTreeNode_apply]
        omega
  refine ⟨hoptL, heL, ?_⟩
  dsimp only [juntaChildren]
  cases h2 : res.branchCoord with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have : (encQueue [none, none]).length ≤ 10 := by
      dsimp only [encQueue]
      enc_len
    dsimp only [nodeActionWidth]
    omega
  | some i =>
    have hni : (encNat i).length ≤ cfg.dim := (length_encNat_le_self i).trans (hbnds.1 i h2).2.le
    simp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
    have hpair (b : Bool) : (encPathEntry ⟨i, b⟩).length ≤ 2 * cfg.dim + 2 := by
      have : (encPathEntry ⟨i, b⟩).length ≤ 2 * (encNat i).length + (encBool b).length + 1 := by
        enc_len [encPathEntry_apply]
      have : (encBool b).length = 1 := by enc_len
      omega
    have hcons (b : Bool) : (encPath (⟨i, b⟩ :: ρ)).length ≤
        4 * cfg.dim + (encPath ρ).length + 5 := by
      dsimp only [encPath]
      rw [encList_cons, List.length_append, length_delimit]
      have := hpair b
      omega
    have hqlen : (encQueue [some (⟨i, false⟩ :: ρ), some (⟨i, true⟩ :: ρ)]).length ≤
        2 * ((encPath (⟨i, false⟩ :: ρ)).length + 1) + 1 +
        (2 * ((encPath (⟨i, true⟩ :: ρ)).length + 1) + 1) := by
      dsimp only [encQueue]
      rw [encList_cons, encList_cons, encList_nil, List.append_nil, List.length_append,
        length_delimit, length_delimit]
      have h1 : (encSilentOption encPath (some (⟨i, false⟩ :: ρ))).length ≤
          (encPath (⟨i, false⟩ :: ρ)).length + 1 := by enc_len
      have h2' : (encSilentOption encPath (some (⟨i, true⟩ :: ρ))).length ≤
          (encPath (⟨i, true⟩ :: ρ)).length + 1 := by enc_len
      omega
    have hcf := hcons false
    have hct' := hcons true
    dsimp only [nodeActionWidth]
    omega

private theorem computableInO_bfsSomeBranch {π : Type} {encP : π ↪ List Bool}
    {find : FindInput π → Option ℕ} {T_find S_find : FindInput π → ℕ}
    (hfind : ComputableInOWithOutput find (encFindInput π encP) (encSilentOption encNat)
      T_find S_find)
    (hfind_lt : ∀ q j, find q = some j → j < q.dim) :
    let S := (JuntaConfig π × BFSAcc) × Dense.System
    let encS : S ↪ List Bool := encProd (encProd (encJuntaConfig π encP) encBFSAcc) Dense.encSystem
    let S2 := (S × Option PathConstraint) × PathConstraint
    let encS2 : S2 ↪ List Bool := encProd (encProd encS (encSilentOption encPath)) encPath
    ∃ D : ℕ, ComputableInOWithOutput
      (fun p : S2 =>
        let res := juntaNodeAction find p.1.1.1.1 p.2 p.1.1.2
        BFSAcc.mk (p.1.1.1.2.queue.tail ++ juntaChildren (p.2, res.branchCoord))
          (res.entry :: p.1.1.1.2.entries))
      encS2 encBFSAcc
      (fun p => (encS2 p).length +
        (p.1.1.2.length + 1) * nodeActionWidth ⟨p.1.1.1.1, p.2, p.1.1.2⟩ ^ D +
        T_find (juntaFindArg p.1.1.1.1 p.2 p.1.1.2))
      (fun p => (encS2 p).length +
        (p.1.1.2.length + 1) * nodeActionWidth ⟨p.1.1.1.1, p.2, p.1.1.2⟩ ^ D +
        S_find (juntaFindArg p.1.1.1.1 p.2 p.1.1.2)) := by
  intro S encS S2 encS2
  obtain ⟨dAct, hAct⟩ := computableInO_juntaNodeAction hfind hfind_lt
  obtain ⟨dCh, hCh⟩ := computableInPolyTime_juntaChildren.exists_computableInO_pow
  let D := max dAct dCh + 2
  have hs2 := (ComputableInOWithOutput.fst encS (encSilentOption encPath)).comp_linear
    (ComputableInOWithOutput.fst (encProd encS (encSilentOption encPath)) encPath)
  have hρ2 := ComputableInOWithOutput.snd (encProd encS (encSilentOption encPath)) encPath
  have hst2 := (ComputableInOWithOutput.fst (encProd (encJuntaConfig π encP) encBFSAcc)
    Dense.encSystem).comp_linear hs2
  have hcfg2 := (ComputableInOWithOutput.fst (encJuntaConfig π encP) encBFSAcc).comp_linear hst2
  have hacc2 := (ComputableInOWithOutput.snd (encJuntaConfig π encP) encBFSAcc).comp_linear hst2
  have hB2 := (ComputableInOWithOutput.snd (encProd (encJuntaConfig π encP) encBFSAcc)
    Dense.encSystem).comp_linear hs2
  have hq2 := encBFSAcc_queue_inO.comp_linear hacc2
  have hout2 := encBFSAcc_entries_inO.comp_linear hacc2
  have hact2 := hAct.comp (encNodeActionInput_mk_inO π encP hcfg2 hρ2 hB2)
  have he2 := encNodeActionResult_entry_inO.comp_linear hact2
  have hoi2 := encNodeActionResult_branchCoord_inO.comp_linear hact2
  have hch2 := hCh.comp (hρ2.prod hoi2)
  have hqt2 := (ComputableInDegree.listTail (encSilentOption encPath)).inO_one.comp_linear hq2
  have hnewq2 := (ComputableInDegree.listAppend (encSilentOption encPath)).inO_one.comp
    (hqt2.prod hch2)
  have hnewo2 := (ComputableInDegree.cons encTreeEntry).inO_one.comp (he2.prod hout2)
  refine ⟨D, ((encBFSAcc_mk_inO hnewq2 hnewo2).of_enc_eq fun _ => rfl).mono (10 ^ D + 150)
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    rcases p with ⟨⟨⟨⟨cfg, acc⟩, B⟩, opt⟩, ρ⟩
    set E := (encS2 ((((cfg, acc), B), opt), ρ)).length
    set W := nodeActionWidth ⟨cfg, ρ, B⟩
    set X := (B.length + 1) * W ^ D
    have hWpos : 1 ≤ W := by
      dsimp only [W, nodeActionWidth]
      omega
    have hE_S : (encS ((cfg, acc), B)).length ≤ E :=
      (length_le_encProd_left encS _ (((cfg, acc), B), opt)).trans
        (length_le_encProd_left (encProd encS _) encPath ((((cfg, acc), B), opt), ρ))
    have hE_cfg : (encJuntaConfig π encP cfg).length ≤ E :=
      (length_le_encProd_left _ encBFSAcc (cfg, acc)).trans
        ((length_le_encProd_left _ Dense.encSystem ((cfg, acc), B)).trans hE_S)
    have hE_acc : (encBFSAcc acc).length ≤ E :=
      (length_le_encProd_right _ encBFSAcc (cfg, acc)).trans
        ((length_le_encProd_left _ Dense.encSystem ((cfg, acc), B)).trans hE_S)
    have hE_B : (Dense.encSystem B).length ≤ E :=
      (length_le_encProd_right _ Dense.encSystem ((cfg, acc), B)).trans hE_S
    have hE_ρ : (encPath ρ).length ≤ E :=
      length_le_encProd_right (encProd encS _) encPath ((((cfg, acc), B), opt), ρ)
    have hE_q : (encQueue acc.queue).length ≤ E := (encBFSAcc_queue_length_le acc).trans hE_acc
    have hE_out : (encList encTreeEntry acc.entries).length ≤ E :=
      (encBFSAcc_entries_length_le acc).trans hE_acc
    have hE_actIn : (encNodeActionInput π encP ⟨cfg, ρ, B⟩).length ≤ 5 * E + 3 := by
      have h1 : (encNodeActionInput π encP ⟨cfg, ρ, B⟩).length ≤
          2 * (encJuntaConfig π encP cfg).length + 2 * (encPath ρ).length +
            (Dense.encSystem B).length + 3 := by
        enc_len [encNodeActionInput_apply]
      omega
    obtain ⟨hoptL, heL, hchOut⟩ := length_encChildren_le find cfg ρ B
    have hchIn : (encProd encPath (encOption encNat)
        (ρ, (juntaNodeAction find cfg ρ B).branchCoord)).length + 1 ≤ 4 * W := by
      rw [length_encProd]
      dsimp only [W, nodeActionWidth]
      omega
    have hqt_le : (encQueue acc.queue.tail).length ≤ E :=
      (length_encQueue_tail_le acc.queue).trans hE_q
    have happIn : (encProd encQueue encQueue
        (acc.queue.tail, juntaChildren (ρ, (juntaNodeAction find cfg ρ B).branchCoord))).length ≤
        2 * E + 50 * W + 1 := by
      rw [length_encProd]
      dsimp only
      omega
    have hconsIn : (encProd encTreeEntry (encList encTreeEntry)
        ((juntaNodeAction find cfg ρ B).entry, acc.entries)).length ≤ 4 * W + E + 20 := by
      rw [length_encProd]
      dsimp only [W, nodeActionWidth] at *
      omega
    have hactPow : (B.length + 1) * W ^ dAct ≤ X :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hWpos (by omega : dAct ≤ D))
    have hchPow : ((encProd encPath (encOption encNat)
        (ρ, (juntaNodeAction find cfg ρ B).branchCoord)).length + 1) ^ dCh ≤ 10 ^ D * X :=
      ((Nat.pow_le_pow_left (by omega : _ ≤ 10 * W) dCh).trans
        ((Nat.pow_le_pow_right (by omega) (by omega : dCh ≤ D)).trans_eq
          (Nat.mul_pow _ _ _))).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have hW_X : W ≤ X :=
      (Nat.le_self_pow (by omega) W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hstep (F P1 P2 C : ℕ) (h1 : P1 ≤ 150 * E + 150 * X + 10 * F + 150) (h2 : P2 ≤ C * X) :
        P1 + P2 ≤ (C + 150) * (E + X + F + 1) := by
      have : (C + 150) * (E + X + F + 1) =
          C * E + C * X + C * F + C + 150 * E + 150 * X + 150 * F + 150 := by ring
      omega
    dsimp only [Function.comp_apply] at *
    have h1 (F : ℕ) :
        (E + (E + ((E + (E + (E + ((encNodeActionInput π encP ⟨cfg, ρ, B⟩).length +
          (B.length + 1) * W ^ dAct + F)))) +
          (encProd encQueue encQueue
            (acc.queue.tail,
              juntaChildren (ρ, (juntaNodeAction find cfg ρ B).branchCoord))).length))) +
          ((E + (E + (E + ((encNodeActionInput π encP ⟨cfg, ρ, B⟩).length +
            (B.length + 1) * W ^ dAct + F)))) + E +
            (encProd encTreeEntry (encList encTreeEntry)
              ((juntaNodeAction find cfg ρ B).entry, acc.entries)).length) ≤
        150 * E + 150 * X + 10 * F + 150 := by omega
    have hfinT := hstep (T_find (juntaFindArg cfg ρ B)) _ _ (10 ^ D) (h1 _) hchPow
    have hfinS := hstep (S_find (juntaFindArg cfg ρ B)) _ _ (10 ^ D) (h1 _) hchPow
    dsimp only [W, encS2, encQueue] at *
    omega

private theorem computableInO_bfsFoldStep {π : Type} {encP : π ↪ List Bool}
    {find : FindInput π → Option ℕ} {T_find S_find : FindInput π → ℕ}
    (hfind : ComputableInOWithOutput find (encFindInput π encP) (encSilentOption encNat)
      T_find S_find)
    (hfind_lt : ∀ q j, find q = some j → j < q.dim) :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun s : (JuntaConfig π × BFSAcc) × Dense.System => bfsFoldStep find s.1.1 s.1.2 s.2)
      (encProd (encProd (encJuntaConfig π encP) encBFSAcc) Dense.encSystem) encBFSAcc
      (fun s =>
        (encProd (encProd (encJuntaConfig π encP) encBFSAcc) Dense.encSystem s).length +
        match s.1.2.queue with
        | some ρ :: _ =>
          (s.2.length + 1) * nodeActionWidth ⟨s.1.1, ρ, s.2⟩ ^ D +
            T_find (juntaFindArg s.1.1 ρ s.2)
        | _ => 0)
      (fun s =>
        (encProd (encProd (encJuntaConfig π encP) encBFSAcc) Dense.encSystem s).length +
        match s.1.2.queue with
        | some ρ :: _ =>
          (s.2.length + 1) * nodeActionWidth ⟨s.1.1, ρ, s.2⟩ ^ D +
            S_find (juntaFindArg s.1.1 ρ s.2)
        | _ => 0) := by
  let S := (JuntaConfig π × BFSAcc) × Dense.System
  let encS : S ↪ List Bool := encProd (encProd (encJuntaConfig π encP) encBFSAcc) Dense.encSystem
  let S1 := S × Option PathConstraint
  let encS1 : S1 ↪ List Bool := encProd encS (encSilentOption encPath)
  obtain ⟨D, hsome_sub⟩ := computableInO_bfsSomeBranch hfind hfind_lt
  have hst :=
    ComputableInOWithOutput.fst (encProd (encJuntaConfig π encP) encBFSAcc) Dense.encSystem
  have hacc := (ComputableInOWithOutput.snd (encJuntaConfig π encP) encBFSAcc).comp_linear hst
  have hq := encBFSAcc_queue_inO.comp_linear hacc
  have hout := encBFSAcc_entries_inO.comp_linear hacc
  have hhead := (ComputableInOWithOutput.head? (encB := encSilentOption encPath)).comp hq
  have hnil : ComputableInOWithOutput
      (fun s : S => BFSAcc.mk [] ((none : TreeEntry) :: s.1.2.entries))
      encS encBFSAcc (fun s => (encS s).length) (fun s => (encS s).length) := by
    have hcons := (ComputableInDegree.cons encTreeEntry).inO_one.comp
      ((ComputableInOWithOutput.constZero (encIn := encS) (none : TreeEntry)).prod hout)
    refine ((encBFSAcc_mk_inO
      (ComputableInOWithOutput.constZero (encIn := encS) (encMid := encQueue) []) hcons).of_enc_eq
      fun _ => rfl).mono 8 (fun s => ?_) (fun s => ?_)
    all_goals
      have h1 : (encList encTreeEntry s.1.2.entries).length ≤ (encS s).length :=
        (encBFSAcc_entries_length_le s.1.2).trans
          ((length_le_encProd_right _ encBFSAcc s.1).trans
            (length_le_encProd_left _ Dense.encSystem s))
      have h2 : (encProd encTreeEntry (encList encTreeEntry) (none, s.1.2.entries)).length =
          2 * (encTreeEntry none).length + 1 + (encList encTreeEntry s.1.2.entries).length := by
        rw [length_encProd]
      have h3 : (encTreeEntry none).length ≤ 2 := by
        dsimp only [encTreeEntry]
        enc_len
      dsimp only [encS, Function.comp_apply] at *
      omega
  have hs1 := ComputableInOWithOutput.fst encS (encSilentOption encPath)
  have hoptρ := ComputableInOWithOutput.snd encS (encSilentOption encPath)
  have hnone_sub : ComputableInOWithOutput
      (fun p : S1 => BFSAcc.mk (p.1.1.2.queue.tail ++ [none, none])
        ((none : TreeEntry) :: p.1.1.2.entries))
      encS1 encBFSAcc (fun p => (encS1 p).length) (fun p => (encS1 p).length) := by
    have hqt := (ComputableInDegree.listTail (encSilentOption encPath)).inO_one.comp_linear
      (hq.comp_linear hs1)
    have happ := (ComputableInDegree.listAppend (encSilentOption encPath)).inO_one.comp
      (hqt.prod (ComputableInOWithOutput.constZero (encIn := encS1) (encMid := encQueue)
        [none, none]))
    have hcons := (ComputableInDegree.cons encTreeEntry).inO_one.comp
      ((ComputableInOWithOutput.constZero (encIn := encS1) (none : TreeEntry)).prod
        (hout.comp_linear hs1))
    refine ((encBFSAcc_mk_inO happ hcons).of_enc_eq fun _ => rfl).mono 20
      (fun p => ?_) (fun p => ?_)
    all_goals
      have hacc_le : (encBFSAcc p.1.1.2).length ≤ (encS1 p).length :=
        (length_le_encProd_right _ encBFSAcc p.1.1).trans
          ((length_le_encProd_left _ Dense.encSystem p.1).trans
            (length_le_encProd_left encS _ p))
      have hq_le := (encBFSAcc_queue_length_le p.1.1.2).trans hacc_le
      have ho_le := (encBFSAcc_entries_length_le p.1.1.2).trans hacc_le
      have ht_le := length_encQueue_tail_le p.1.1.2.queue
      have hnn : (encQueue ([none, none] : List (Option PathConstraint))).length ≤ 10 := by
        dsimp only [encQueue]
        enc_len
      have h1 : (encProd encQueue encQueue (p.1.1.2.queue.tail, [none, none])).length =
          2 * (encQueue p.1.1.2.queue.tail).length + 1 + (encQueue [none, none]).length := by
        rw [length_encProd]
      have h2 : (encProd encTreeEntry (encList encTreeEntry) (none, p.1.1.2.entries)).length =
          2 * (encTreeEntry none).length + 1 + (encList encTreeEntry p.1.1.2.entries).length := by
        rw [length_encProd]
      have h3 : (encTreeEntry none).length ≤ 2 := by
        dsimp only [encTreeEntry]
        enc_len
      dsimp only [encS1, encQueue, Function.comp_apply] at *
      omega
  have hinner := ComputableInOWithOutput.optionElimWithInput
    (body := fun (p1 : S1) (ρ : PathConstraint) =>
      let res := juntaNodeAction find p1.1.1.1 ρ p1.1.2
      BFSAcc.mk (p1.1.1.2.queue.tail ++ juntaChildren (ρ, res.branchCoord))
        (res.entry :: p1.1.1.2.entries))
    hoptρ hnone_sub hsome_sub
  have houter := ComputableInOWithOutput.optionElimWithInput
    (body := fun (s : S) (opt : Option PathConstraint) =>
      opt.elim (BFSAcc.mk (s.1.2.queue.tail ++ [none, none]) ((none : TreeEntry) :: s.1.2.entries))
        (fun ρ =>
          let res := juntaNodeAction find s.1.1 ρ s.2
          BFSAcc.mk (s.1.2.queue.tail ++ juntaChildren (ρ, res.branchCoord))
            (res.entry :: s.1.2.entries)))
    hhead hnil hinner
  refine ⟨D, (houter.of_enc_eq fun s => congrArg encBFSAcc ?_).mono 40 (fun s => ?_) (fun s => ?_)⟩
  · rcases s with ⟨⟨cfg, ⟨q, out⟩⟩, B⟩
    cases q with
    | nil => rfl
    | cons opt qt =>
      cases opt with
      | none => rfl
      | some ρ =>
        dsimp only [bfsFoldStep, bfsStep, juntaChildren, Function.comp_apply, List.head?_cons,
          Option.elim_some, List.tail_cons]
        cases hact : juntaNodeAction find cfg ρ B with
        | mk e oi => cases oi <;> simp
  all_goals
    rcases s with ⟨⟨cfg, ⟨q, out⟩⟩, B⟩
    dsimp only [Function.comp_apply]
    have hdef : (encOption encPath default).length = 0 := rfl
    rw [hdef]
    cases q with
    | nil =>
      simp only [List.head?_nil, Option.elim_none]
      have hq_le : (encQueue []).length ≤ (encS ((cfg, ⟨[], out⟩), B)).length := by simp [encQueue]
      dsimp only [encS, encQueue] at *
      omega
    | cons opt qt =>
      simp only [List.head?_cons, Option.elim_some]
      have hq_le : (encQueue (opt :: qt)).length ≤
          (encS ((cfg, BFSAcc.mk (opt :: qt) out), B)).length :=
        (encBFSAcc_queue_length_le ⟨opt :: qt, out⟩).trans
          ((length_le_encProd_right _ encBFSAcc (cfg, BFSAcc.mk (opt :: qt) out)).trans
            (length_le_encProd_left _ Dense.encSystem ((cfg, BFSAcc.mk (opt :: qt) out), B)))
      have hopt_le : (encSilentOption encPath opt).length ≤ (encQueue (opt :: qt)).length :=
        length_le_encList_of_mem (encSilentOption encPath) List.mem_cons_self
      have hS1_le : (encS1 (((cfg, ⟨opt :: qt, out⟩), B), opt)).length ≤
          3 * (encS ((cfg, ⟨opt :: qt, out⟩), B)).length + 1 := by
        dsimp only [encS1]
        rw [length_encProd]
        dsimp only
        omega
      cases opt with
      | none =>
        simp only [Option.elim_none]
        dsimp only [encS, encS1, encQueue] at *
        omega
      | some ρ =>
        simp only [Option.elim_some]
        have hρ_le : (encPath ρ).length ≤ (encSilentOption encPath (some ρ)).length := by enc_len
        have hS2_le :
            (encProd encS1 encPath ((((cfg, ⟨some ρ :: qt, out⟩), B), some ρ), ρ)).length ≤
            7 * (encS ((cfg, ⟨some ρ :: qt, out⟩), B)).length + 3 := by
          rw [length_encProd]
          dsimp only
          omega
        dsimp only [encS, encS1, encQueue] at *
        omega

private def JuntaAccInv (n k i : ℕ) (acc : BFSAcc) : Prop :=
  acc.queue.length ≤ i + 1 ∧ acc.entries.length = i ∧
  (∀ ρ, some ρ ∈ acc.queue → ρ.length ≤ k ∧ ∀ p ∈ ρ, p.coord < n) ∧
  (∀ b j, some ⟨b, some j⟩ ∈ acc.entries → j < n)

private theorem juntaAccInv_step {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) {i : ℕ} {acc : BFSAcc}
    (hinv : JuntaAccInv cfg.dim cfg.juntaSize i acc) (B : Dense.System) :
    JuntaAccInv cfg.dim cfg.juntaSize (i + 1) (bfsFoldStep find cfg acc B) := by
  obtain ⟨hql, hol, hqmem, homem⟩ := hinv
  rcases acc with ⟨q, out⟩
  dsimp only [JuntaAccInv, bfsFoldStep, bfsStep] at *
  cases q with
  | nil =>
    refine ⟨by simp, by simp [hol], by simp, fun b j hj => ?_⟩
    simp only [List.mem_cons, reduceCtorEq, false_or] at hj
    exact homem b j hj
  | cons opt qt =>
    simp only [List.length_cons] at hql
    cases opt with
    | none =>
      refine ⟨by simp; omega, by simp [hol], fun ρ hρ => ?_, fun b j hj => ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self,
          or_false] at hρ
        exact hqmem ρ (List.mem_cons_of_mem _ hρ)
      · simp only [List.mem_cons, reduceCtorEq, false_or] at hj
        exact homem b j hj
    | some ρ₀ =>
      have hρ₀ := hqmem ρ₀ List.mem_cons_self
      have hbnds := juntaNodeAction_bounds find cfg ρ₀ B
      cases hact : juntaNodeAction find cfg ρ₀ B with
      | mk e oi =>
        have h1 : ∀ i, oi = some i → ρ₀.length < cfg.juntaSize ∧ i < cfg.dim := fun i hi =>
          hbnds.1 i (by rw [hact]; exact hi)
        have h2 : ∀ b j, e = some ⟨b, some j⟩ → j < cfg.dim := fun b j hj =>
          hbnds.2 b j (by rw [hact]; exact hj)
        cases oi with
        | none =>
          simp only [hact]
          refine ⟨by simp; omega, by simp [hol], fun ρ hρ => ?_, fun b j hj => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self,
              or_false] at hρ
            exact hqmem ρ (List.mem_cons_of_mem _ hρ)
          · rcases List.mem_cons.mp hj with heq | hj
            · exact h2 b j heq.symm
            · exact homem b j hj
        | some idx =>
          obtain ⟨hρlt, hidxlt⟩ := h1 idx rfl
          simp only [hact]
          refine ⟨by simp; omega, by simp [hol], fun ρ hρ => ?_, fun b j hj => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, Option.some.injEq,
              or_false] at hρ
            rcases hρ with hqt | rfl | rfl
            · exact hqmem ρ (List.mem_cons_of_mem _ hqt)
            · refine ⟨by simp; omega, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hidxlt
              · exact hρ₀.2 p hp
            · refine ⟨by simp; omega, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hidxlt
              · exact hρ₀.2 p hp
          · rcases List.mem_cons.mp hj with heq | hj
            · exact h2 b j heq.symm
            · exact homem b j hj

private theorem juntaAccInv_foldl {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : List Dense.System) :
    ∀ i ≤ blocks.length,
      JuntaAccInv cfg.dim cfg.juntaSize i
        ((blocks.take i).foldl (bfsFoldStep find cfg) ⟨[some []], []⟩) := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨by simp, by simp, fun ρ hρ => ?_, by simp⟩
    simp only [List.take_zero, List.foldl_nil, List.mem_singleton, Option.some.injEq] at hρ
    subst hρ
    simp
  | succ i ih =>
    have hlt : i < blocks.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact juntaAccInv_step find cfg (ih (by omega)) blocks[i]

private theorem length_encPath_of_bound {n k : ℕ} {ρ : PathConstraint}
    (hlen : ρ.length ≤ k) (hmem : ∀ p ∈ ρ, p.coord < n) :
    (encPath ρ).length ≤ k * (4 * n.size + 5) := by
  have helem : ∀ p ∈ ρ, (encPathEntry p).length ≤ 2 * n.size + 2 := fun p hp => by
    have h1 : (encNat p.coord).length ≤ n.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (hmem p hp).le
    have h2 : (encPathEntry p).length ≤
        2 * (encNat p.coord).length + (encBool p.val).length + 1 := by
      enc_len [encPathEntry_apply]
    have h3 : (encBool p.val).length = 1 := by enc_len
    omega
  exact (length_encList_le_mul encPathEntry hlen helem).trans
    (Nat.mul_le_mul_left k (by omega))

private theorem length_encTreeEntries_of_bound {n m : ℕ} {entries : List TreeEntry}
    (hlen : entries.length ≤ m) (hmem : ∀ b j, some ⟨b, some j⟩ ∈ entries → j < n) :
    (encList encTreeEntry entries).length ≤ m * (2 * (n.size + 6) + 1) := by
  refine length_encList_le_mul encTreeEntry hlen fun e he => ?_
  cases e with
  | none =>
    have : (encTreeEntry none).length ≤ 2 := by
      dsimp only [encTreeEntry]
      enc_len
    omega
  | some node =>
    rcases node with ⟨b, oi⟩
    cases oi with
    | none =>
      have : (encTreeEntry (some ⟨b, none⟩)).length ≤ 4 := by
        dsimp only [encTreeEntry]
        cases b <;> enc_len [encTreeNode_apply]
      omega
    | some j =>
      have hj : (encNat j).length ≤ n.size := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size (hmem b j he).le
      have hl : (encTreeEntry (some ⟨b, some j⟩)).length ≤ (encNat j).length + 6 := by
        dsimp only [encTreeEntry]
        cases b <;> enc_len [encTreeNode_apply]
      omega

private theorem length_encAcc_of_inv {n k i : ℕ} {acc : BFSAcc} (hinv : JuntaAccInv n k i acc) :
    (encBFSAcc acc).length ≤ 40 * (i + 1) * (k + 1) * (n.size + 1) + 20 := by
  obtain ⟨hql, hol, hqmem, homem⟩ := hinv
  have hq : (encQueue acc.queue).length ≤ (i + 1) * (2 * (k * (4 * n.size + 5) + 1) + 1) := by
    refine length_encList_le_mul (encSilentOption encPath) hql fun opt hopt => ?_
    cases opt with
    | none =>
      have : (encSilentOption encPath none).length = 0 := by enc_len
      omega
    | some ρ =>
      obtain ⟨hl, hm⟩ := hqmem ρ hopt
      have h1 := length_encPath_of_bound hl hm
      have h2 : (encSilentOption encPath (some ρ)).length ≤ (encPath ρ).length + 1 := by enc_len
      omega
  have ho := length_encTreeEntries_of_bound hol.le homem
  have h1 : (encBFSAcc acc).length = 2 * (encQueue acc.queue).length + 1 +
      (encList encTreeEntry acc.entries).length := by
    rw [encBFSAcc_apply, length_encProd]
  set P := (i + 1) * (k + 1) * (n.size + 1)
  have hq2 : (encQueue acc.queue).length ≤ 10 * P := by
    calc (encQueue acc.queue).length
        ≤ (i + 1) * (2 * (k * (4 * n.size + 5) + 1) + 1) := hq
      _ ≤ (i + 1) * (10 * (k + 1) * (n.size + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 10 * P := by
          dsimp only [P]
          ring
  have ho2 : (encList encTreeEntry acc.entries).length ≤ 13 * P := by
    calc (encList encTreeEntry acc.entries).length
        ≤ i * (2 * (n.size + 6) + 1) := ho
      _ ≤ (i + 1) * (13 * (n.size + 1)) := Nat.mul_le_mul (Nat.le_succ i) (by omega)
      _ ≤ (i + 1) * (13 * (k + 1) * (n.size + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 13 * P := by
          dsimp only [P]
          ring
  have h40 : 40 * (i + 1) * (k + 1) * (n.size + 1) = 40 * P := by
    dsimp only [P]
    ring
  rw [h40]
  omega

/-- Maximum block length across a list of sample blocks. -/
@[expose] def maxBlockLen (blocks : List Dense.System) : ℕ :=
  listMax List.length blocks

/-- Maximum row width across a list of sample blocks. -/
@[expose] def maxBlockWidth (blocks : List Dense.System) : ℕ :=
  listMax Dense.maxRowWidth blocks

/-- Per-block width parameter for `computableInO_juntaTreeNodes`. -/
@[expose] def treeNodesWidth {π : Type} (x : TreeNodesInput π) : ℕ :=
  x.cfg.dim + x.cfg.juntaSize + x.cfg.constSamples.size + x.cfg.findSamples.size +
    (maxBlockLen x.blocks).size + maxBlockWidth x.blocks +
    x.cfg.juntaSize * (x.cfg.dim.size + 1) + 1

private theorem bfsFold_entries_eq {π : Type} (find : FindInput π → Option ℕ)
    (cfg : JuntaConfig π) (blocks : List Dense.System) :
    (blocks.foldl (bfsFoldStep find cfg) ⟨[some []], []⟩).entries.reverse =
      juntaTreeNodes find cfg blocks := by
  have haux : ∀ (L : List Dense.System) (q : List (Option PathConstraint)) (out : List TreeEntry),
      let r1 := L.foldl (bfsFoldStep find cfg) ⟨q, out⟩
      let r2 := L.foldl (fun acc B =>
        let res := bfsStep find cfg acc.1 B
        (res.queue, res.entry :: acc.2)) (q, out)
      r1.queue = r2.1 ∧ r1.entries = r2.2 := by
    intro L
    induction L with
    | nil =>
      intro q out
      exact ⟨rfl, rfl⟩
    | cons B rest ih =>
      intro q out
      simpa only [List.foldl_cons, bfsFoldStep] using
        ih (bfsStep find cfg q B).queue ((bfsStep find cfg q B).entry :: out)
  exact congrArg List.reverse (haux blocks [some []] []).2

private theorem treeNodes_round_bounds {π : Type} {encP : π ↪ List Bool}
    (find : FindInput π → Option ℕ) {dStep D : ℕ} (hd : dStep ≤ D)
    (x : TreeNodesInput π) (i : ℕ) (hi : i < x.blocks.length) :
    let encX := encTreeNodesInput π encP
    let Bstate := 40 * (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) + 20
    let acc := (x.blocks.take i).foldl (bfsFoldStep find x.cfg) ⟨[some []], []⟩
    let B := x.blocks[i]
    (encProd (encProd (encJuntaConfig π encP) encBFSAcc) Dense.encSystem ((x.cfg, acc), B)).length ≤
      5 * (encX x).length + 4 * Bstate + 10 ∧
    (∀ ρ, acc.queue = some ρ :: acc.queue.tail →
      (B.length + 1) * nodeActionWidth ⟨x.cfg, ρ, B⟩ ^ dStep ≤
        5 ^ D * (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D) := by
  intro encX Bstate acc B
  have hBmem : B ∈ x.blocks := List.getElem_mem hi
  have hcfgL : (encJuntaConfig π encP x.cfg).length ≤ (encX x).length :=
    encTreeNodesInput_cfg_length_le π encP x
  have hBL : (Dense.encSystem B).length ≤ (encX x).length :=
    (length_le_encList_of_mem Dense.encSystem hBmem).trans
      (encTreeNodesInput_blocks_length_le π encP x)
  have hinv := juntaAccInv_foldl find x.cfg x.blocks i hi.le
  have haccL : (encBFSAcc acc).length ≤ Bstate := by
    have h1 := length_encAcc_of_inv hinv
    have h2 : 40 * (i + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) ≤
        40 * (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 40 (Nat.add_le_add_right hi.le 1)))
    dsimp only [Bstate]
    exact h1.trans (Nat.add_le_add_right h2 20)
  constructor
  · rw [length_encProd, length_encProd]
    dsimp only
    omega
  · intro ρ hρeq
    have hρmem : some ρ ∈ acc.queue := by
      rw [hρeq]
      exact List.mem_cons_self
    obtain ⟨hρlen, hρlt⟩ := hinv.2.2.1 ρ hρmem
    have hρenc : (encPath ρ).length ≤ 5 * (x.cfg.juntaSize * (x.cfg.dim.size + 1)) := by
      have := length_encPath_of_bound hρlen hρlt
      have : x.cfg.juntaSize * (4 * x.cfg.dim.size + 5) ≤
          5 * (x.cfg.juntaSize * (x.cfg.dim.size + 1)) := by nlinarith
      omega
    have hBlen : B.length ≤ maxBlockLen x.blocks := le_listMax hBmem
    have hBsz : B.length.size ≤ (maxBlockLen x.blocks).size := Nat.size_le_size hBlen
    have hBW : Dense.maxRowWidth B ≤ maxBlockWidth x.blocks := le_listMax hBmem
    have hbase : nodeActionWidth ⟨x.cfg, ρ, B⟩ ≤ 5 * treeNodesWidth x := by
      dsimp only [nodeActionWidth, treeNodesWidth]
      omega
    have hpow : nodeActionWidth ⟨x.cfg, ρ, B⟩ ^ dStep ≤ 5 ^ D * treeNodesWidth x ^ D :=
      (Nat.pow_le_pow_left hbase dStep).trans
        ((Nat.pow_le_pow_right (by dsimp only [treeNodesWidth]; omega) hd).trans_eq
          (Nat.mul_pow _ _ _))
    calc (B.length + 1) * nodeActionWidth ⟨x.cfg, ρ, B⟩ ^ dStep
        ≤ (maxBlockLen x.blocks + 1) * (5 ^ D * treeNodesWidth x ^ D) :=
          Nat.mul_le_mul (Nat.add_le_add_right hBlen 1) hpow
      _ = 5 ^ D * (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D := by ring

private theorem treeNodes_combine_time (L E M R0 Y T A B C1 C2 : ℕ)
    (hA : A ≤ 400 * E + 400 * M + C1 * Y + T) (hB : B ≤ C2 * R0) :
    E + E + E + L * A + B ≤
      (500 * (C1 + C2 + 100)) * (E + R0 + L * (E + M + Y + T) + 1) := by
  have h1 : L * A ≤ L * (400 * E + 400 * M + C1 * Y + T) := Nat.mul_le_mul_left _ hA
  have h2 : L * (400 * E + 400 * M + C1 * Y + T) ≤ (400 + C1) * (L * (E + M + Y + T)) := by
    have : (400 + C1) * (L * (E + M + Y + T)) =
        L * (400 * E + 400 * M + 400 * Y + 400 * T + C1 * E + C1 * M + C1 * Y + C1 * T) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3 : (500 * (C1 + C2 + 100)) * (E + R0 + L * (E + M + Y + T) + 1) =
      (500 * C1 + 500 * C2 + 50000) * E + (500 * C1 + 500 * C2 + 50000) * R0 +
        (500 * C1 + 500 * C2 + 50000) * (L * (E + M + Y + T)) +
        (500 * C1 + 500 * C2 + 50000) := by ring
  have h4 := Nat.mul_le_mul_right (L * (E + M + Y + T))
    (by omega : 400 + C1 ≤ 500 * C1 + 500 * C2 + 50000)
  have h5 := Nat.mul_le_mul_right R0 (by omega : C2 ≤ 500 * C1 + 500 * C2 + 50000)
  have h6 := Nat.mul_le_mul_right E (by omega : 3 ≤ 500 * C1 + 500 * C2 + 50000)
  rw [h3]
  omega

private theorem treeNodes_combine_space (E M R0 Y S A B C1 C2 : ℕ)
    (hA : A ≤ 400 * E + 400 * M + C1 * Y + S) (hB : B ≤ C2 * R0) :
    A + B ≤ (500 * (C1 + C2 + 100)) * (E + R0 + M + Y + S + 1) := by
  have h3 : (500 * (C1 + C2 + 100)) * (E + R0 + M + Y + S + 1) =
      (500 * C1 + 500 * C2 + 50000) * E + (500 * C1 + 500 * C2 + 50000) * R0 +
        (500 * C1 + 500 * C2 + 50000) * M + (500 * C1 + 500 * C2 + 50000) * Y +
        (500 * C1 + 500 * C2 + 50000) * S + (500 * C1 + 500 * C2 + 50000) := by ring
  have hE := Nat.mul_le_mul_right E (by omega : 400 ≤ 500 * C1 + 500 * C2 + 50000)
  have hM := Nat.mul_le_mul_right M (by omega : 400 ≤ 500 * C1 + 500 * C2 + 50000)
  have hY := Nat.mul_le_mul_right Y (by omega : C1 ≤ 500 * C1 + 500 * C2 + 50000)
  have hR := Nat.mul_le_mul_right R0 (by omega : C2 ≤ 500 * C1 + 500 * C2 + 50000)
  have hS := Nat.le_mul_of_pos_left S (by omega : 0 < 500 * C1 + 500 * C2 + 50000)
  rw [h3]
  omega

/-- **Native multi-tape Turing machine complexity of `juntaTreeNodes`**
[O'Donnell, Lemma 6.37, p. 156][ODonnell2014]: given a relevant-coordinate finder `find` whose
time and space on any valid node sub-problem `(cfg, ρ, B)` (`B ∈ blocks`,
`ρ.length ≤ cfg.juntaSize`,
coordinates `< cfg.dim`) are bounded by `T_bound x` and `S_bound x`, `juntaTreeNodes` runs in time
linear in `blocks.length` times the per-node cost (plus polynomial reversal of the output list). -/
theorem computableInO_juntaTreeNodes {π : Type} {encP : π ↪ List Bool}
    {find : FindInput π → Option ℕ} {T_find S_find : FindInput π → ℕ}
    {T_bound S_bound : TreeNodesInput π → ℕ}
    (hfind : ComputableInOWithOutput find (encFindInput π encP) (encSilentOption encNat)
      T_find S_find)
    (hfind_lt : ∀ q j, find q = some j → j < q.dim)
    (hT_bound : ∀ (x : TreeNodesInput π) ρ B, B ∈ x.blocks → ρ.length ≤ x.cfg.juntaSize →
      (∀ p ∈ ρ, p.coord < x.cfg.dim) → T_find (juntaFindArg x.cfg ρ B) ≤ T_bound x)
    (hS_bound : ∀ (x : TreeNodesInput π) ρ B, B ∈ x.blocks → ρ.length ≤ x.cfg.juntaSize →
      (∀ p ∈ ρ, p.coord < x.cfg.dim) → S_find (juntaFindArg x.cfg ρ B) ≤ S_bound x) :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun x : TreeNodesInput π => juntaTreeNodes find x.cfg x.blocks)
      (encTreeNodesInput π encP) (encList encTreeEntry)
      (fun x =>
        (encTreeNodesInput π encP x).length +
        ((x.blocks.length + 1) * (x.cfg.dim.size + 1)) ^ D +
        (x.blocks.length + 1) *
          ((encTreeNodesInput π encP x).length +
            (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) +
            (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D +
            T_bound x))
      (fun x =>
        (encTreeNodesInput π encP x).length +
        ((x.blocks.length + 1) * (x.cfg.dim.size + 1)) ^ D +
        (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) +
        (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D +
        S_bound x) := by
  let encX := encTreeNodesInput π encP
  obtain ⟨dStep, hStep⟩ := computableInO_bfsFoldStep hfind hfind_lt
  obtain ⟨dRev, hRev⟩ := (ComputableInPolyTime.listReverse encTreeEntry).exists_computableInO_pow
  let D := max dStep dRev + 2
  let Bstate (x : TreeNodesInput π) :=
    40 * (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) + 20
  let Rbound (x : TreeNodesInput π) :=
    5 * (encX x).length + 4 * Bstate x + 10 +
      5 ^ D * (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D + T_bound x
  let Qbound (x : TreeNodesInput π) :=
    5 * (encX x).length + 4 * Bstate x + 10 +
      5 ^ D * (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D + S_bound x
  have hstate (x : TreeNodesInput π) (i : ℕ) (hi : i ≤ x.blocks.length) :
      (encBFSAcc ((x.blocks.take i).foldl (bfsFoldStep find x.cfg) ⟨[some []], []⟩)).length ≤
        Bstate x := by
    have h1 := length_encAcc_of_inv (juntaAccInv_foldl find x.cfg x.blocks i hi)
    have h2 : 40 * (i + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) ≤
        40 * (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 40 (Nat.add_le_add_right hi 1)))
    dsimp only [Bstate]
    omega
  have hfold := ComputableInOWithOutput.foldlWith
    (encIn := encX) (encP := encJuntaConfig π encP) (encA := Dense.encSystem)
    (encL := encList Dense.encSystem) (encB := encBFSAcc)
    (encTreeNodesInput_cfg_inO π encP) (encTreeNodesInput_blocks_inO π encP)
    (ComputableInOWithOutput.constZero (encIn := encX) (encMid := encBFSAcc) ⟨[some []], []⟩)
    hStep (R := Rbound) (Q := Qbound) (B := Bstate)
    (fun x i hi => by
      obtain ⟨hL, hP⟩ := treeNodes_round_bounds (encP := encP) find (by omega : dStep ≤ D) x i hi
      dsimp only [Rbound, Bstate, encX] at hL ⊢
      cases hq : ((x.blocks.take i).foldl (bfsFoldStep find x.cfg) ⟨[some []], []⟩).queue with
      | nil =>
        dsimp only
        omega
      | cons opt qt =>
        cases opt with
        | none =>
          dsimp only
          omega
        | some ρ =>
          have hP' := hP ρ (by rw [hq]; rfl)
          have hinv := juntaAccInv_foldl find x.cfg x.blocks i hi.le
          obtain ⟨hρlen, hρlt⟩ := hinv.2.2.1 ρ (by rw [hq]; exact List.mem_cons_self)
          have hTb := hT_bound x ρ x.blocks[i] (List.getElem_mem hi) hρlen hρlt
          exact (Nat.add_le_add hL (Nat.add_le_add hP' hTb)).trans_eq (by omega))
    (fun x i hi => by
      obtain ⟨hL, hP⟩ := treeNodes_round_bounds (encP := encP) find (by omega : dStep ≤ D) x i hi
      dsimp only [Qbound, Bstate, encX] at hL ⊢
      cases hq : ((x.blocks.take i).foldl (bfsFoldStep find x.cfg) ⟨[some []], []⟩).queue with
      | nil =>
        dsimp only
        omega
      | cons opt qt =>
        cases opt with
        | none =>
          dsimp only
          omega
        | some ρ =>
          have hP' := hP ρ (by rw [hq]; rfl)
          have hinv := juntaAccInv_foldl find x.cfg x.blocks i hi.le
          obtain ⟨hρlen, hρlt⟩ := hinv.2.2.1 ρ (by rw [hq]; exact List.mem_cons_self)
          have hSb := hS_bound x ρ x.blocks[i] (List.getElem_mem hi) hρlen hρlt
          exact (Nat.add_le_add hL (Nat.add_le_add hP' hSb)).trans_eq (by omega))
    hstate
  have hout_fold := encBFSAcc_entries_inO.comp_linear hfold
  have hres := (hRev.comp hout_fold).of_enc_eq
    (g := fun x : TreeNodesInput π => juntaTreeNodes find x.cfg x.blocks)
    fun x => congrArg (encList encTreeEntry) (bfsFold_entries_eq find x.cfg x.blocks).symm
  have hrevL_all (x : TreeNodesInput π) : ((encList encTreeEntry
      (x.blocks.foldl (bfsFoldStep find x.cfg) ⟨[some []], []⟩).entries).length + 1) ^ dRev ≤
      14 ^ D * ((x.blocks.length + 1) * (x.cfg.dim.size + 1)) ^ D := by
    have hinv_end := juntaAccInv_foldl find x.cfg x.blocks x.blocks.length le_rfl
    rw [List.take_length] at hinv_end
    have ho := length_encTreeEntries_of_bound hinv_end.2.1.le hinv_end.2.2.2
    have h1 : (encList encTreeEntry
        (x.blocks.foldl (bfsFoldStep find x.cfg) ⟨[some []], []⟩).entries).length + 1 ≤
        14 * ((x.blocks.length + 1) * (x.cfg.dim.size + 1)) := by
      have h2 : x.blocks.length * (2 * (x.cfg.dim.size + 6) + 1) ≤
          13 * ((x.blocks.length + 1) * (x.cfg.dim.size + 1)) := by nlinarith
      have h3 : 1 ≤ (x.blocks.length + 1) * (x.cfg.dim.size + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
    exact (Nat.pow_le_pow_left h1 dRev).trans
      ((Nat.pow_le_pow_right (by positivity) (by omega : dRev ≤ D)).trans_eq (Nat.mul_pow _ _ _))
  refine ⟨D, hres.mono (500 * (5 ^ D + 14 ^ D + 100)) (fun x => ?_) (fun x => ?_)⟩
  · have hrevL := hrevL_all x
    have hcfgL := encTreeNodesInput_cfg_length_le π encP x
    have hblkL := encTreeNodesInput_blocks_length_le π encP x
    have h1_pos : 1 ≤ (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    dsimp only [Rbound, Bstate, encX, Function.comp_apply] at hrevL ⊢
    set M := (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1)
    set Y := (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D
    have h40 : 40 * (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) =
        40 * M := by
      dsimp only [M]
      ring
    have h5Y : 5 ^ D * (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D = 5 ^ D * Y := by
      dsimp only [Y]
      ring
    rw [h40, h5Y]
    exact treeNodes_combine_time (x.blocks.length + 1) _ M _ Y (T_bound x) _ _ (5 ^ D) (14 ^ D)
      (by omega) hrevL
  · have hrevL := hrevL_all x
    have hcfgL := encTreeNodesInput_cfg_length_le π encP x
    have hblkL := encTreeNodesInput_blocks_length_le π encP x
    have h1_pos : 1 ≤ (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    dsimp only [Qbound, Bstate, encX, Function.comp_apply] at hrevL ⊢
    set M := (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1)
    set Y := (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D
    have h40 : 40 * (x.blocks.length + 1) * (x.cfg.juntaSize + 1) * (x.cfg.dim.size + 1) =
        40 * M := by
      dsimp only [M]
      ring
    have h5Y : 5 ^ D * (maxBlockLen x.blocks + 1) * treeNodesWidth x ^ D = 5 ^ D * Y := by
      dsimp only [Y]
      ring
    rw [h40, h5Y]
    exact treeNodes_combine_space _ M _ Y (S_bound x) _ _ (5 ^ D) (14 ^ D) (by omega) hrevL

end Cslib.MachineLearning.UniformLearning
