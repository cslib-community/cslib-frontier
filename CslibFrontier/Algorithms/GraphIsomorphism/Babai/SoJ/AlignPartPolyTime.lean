/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.SoJ.StepPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.GroupTheory.Perm.Support.Finset.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.Perm.Support.Finset.Card

/-!
# Polynomial-Time Colored-Partition Alignment Primitives

Native `Turing.MultiTapeTM` `ComputableInPolyTime` sorting, concrete `FinPerm` assembly, and
colored-partition alignment primitives for Babai's Split-or-Johnson recursion
([Babai2017GraphIsomorphism], Section 7; tracking issue
`https://github.com/cslib-community/cslib-frontier/issues/23324`):

* **Kernel-reducible polytime sorting (`sortListNatList`):** pure `List.filter`-insertion
  lexicographic sort on `List (List ℕ)` that is both certified `ComputableInPolyTime` and
  directly executable under `decide` across `module` boundaries.
* **Concrete `FinPerm` builders (`swapFinPerm`, `permFromLists`, `exchBlocksFinPerm`):**
  transpositions, list-bijection permutations, block-exchange involutions, and a shared
  block-flattening application lemma (`permFromLists_flatten_mem`).
* **Colored-partition alignment (`partStabGens`, `isoPart`):** exact stabilizer generators in
  `Equiv.Perm (Fin m)` (`partStabGens_toSubgroup_eq_stabilizer`) and canonical isomorphism search
  via sorted `(color, blockSize, rep)` keys (`isoPart_some`, `isoPart_none`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.encOptionFinPerm`: framed encoding for
  `Option FinPerm`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.insertLeListNat`, `sortListNatList`:
  kernel-reducible polytime lexicographic sort on `List (List ℕ)`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.swapFinPerm`, `permFromLists`, `exchBlocksFinPerm`:
  concrete `FinPerm` builders for transpositions, list bijections, and block exchanges.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.partBlkList`, `partReps`, `partFirstRep`,
  `partStabGens`, `isoPart`: colored-partition alignment primitives.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.sortListNatList_perm`,
  `pairwise_sortListNatList`, `computableInPolyTime_sortListNatList`: exactness and polytime
  certificate for kernel-reducible lexicographic sorting.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.permFromLists_valid`,
  `permFromLists_flatten_mem`: validity and block-mapping specification for `permFromLists`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.partStabGens_toSubgroup_eq_stabilizer`,
  `isoPart_some`, `isoPart_none`: exact stabilizer and isomorphism characterizations for colored
  partitions.
* `Cslib.Algorithms.GraphIsomorphism.Babai.SoJ.computableInPolyTime_partStabGens`,
  `computableInPolyTime_isoPart`: native `Turing.MultiTapeTM` `ComputableInPolyTime` certificates.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [PartOps.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Align/PartOps.lean).
  Modified per Apache-2.0 Section 4(b): replaced `Array`/PHOAS cost-language programs with native
  `Turing.MultiTapeTM` `ComputableInPolyTime` certificates over `PermRep.FinPerm`,
  `PermGroupGen`, and `SoJPartData`; unified permutation assembly via `permFromLists`; and
  replaced greedy matching and non-exposed `mergeSort` with kernel-reducible `sortListNatList`
  key-sorting.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.SoJ

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Combinatorics.CoherentConfig Cslib.Combinatorics.SplitOrJohnson
open Cslib.Algorithms.GraphIsomorphism.Babai
open scoped Pointwise

/-- Framed encoding for optional concrete permutations (`Option FinPerm`). -/
abbrev encOptionFinPerm : Option FinPerm ↪ List Bool :=
  encSilentOption encFinPerm

/-! ### 1. Kernel-reducible polytime lexicographic sort on `List (List ℕ)` -/

/-- Insert `x` into a sorted `List (List ℕ)` using pure `List.filter` and append. -/
@[expose] def insertLeListNat (acc : List (List ℕ)) (x : List ℕ) : List (List ℕ) :=
  (acc.filter fun y => decide (y ≤ x)) ++ [x] ++ (acc.filter fun y => !(decide (y ≤ x)))

/-- Kernel-reducible lexicographic sort on `List (List ℕ)`, certified `ComputableInPolyTime`. -/
@[expose] def sortListNatList (ls : List (List ℕ)) : List (List ℕ) :=
  ls.foldl insertLeListNat []

private theorem filter_le_append_not_le_perm (acc : List (List ℕ)) (x : List ℕ) :
    ((acc.filter fun y => decide (y ≤ x)) ++
      (acc.filter fun y => !(decide (y ≤ x)))).Perm acc := by
  induction acc with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons, List.filter_cons]
    cases decide (a ≤ x)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

private theorem insertLeListNat_perm (acc : List (List ℕ)) (x : List ℕ) :
    (insertLeListNat acc x).Perm (x :: acc) := by
  have hf := filter_le_append_not_le_perm acc x
  have h1 : (insertLeListNat acc x).Perm
      ([x] ++ ((acc.filter fun y => decide (y ≤ x)) ++
        (acc.filter fun y => !(decide (y ≤ x))))) := by
    dsimp only [insertLeListNat]
    rw [List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  exact h1.trans (by simpa using hf.cons x)

private theorem pairwise_insertLeListNat {acc : List (List ℕ)} (h : acc.Pairwise (· ≤ ·))
    (x : List ℕ) : (insertLeListNat acc x).Pairwise (· ≤ ·) := by
  dsimp only [insertLeListNat]
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨h.filter _, ?_, fun a ha b hb => ?_⟩
  · rw [List.singleton_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, h.filter _⟩
    have hnb : ¬ b ≤ x := by simpa using (List.mem_filter.mp hb).2
    exact le_of_not_ge hnb
  · have ha' : a ≤ x := of_decide_eq_true (List.mem_filter.mp ha).2
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha'
    · exact ha'.trans (le_of_not_ge (by simpa using (List.mem_filter.mp hb').2))

/-- `sortListNatList ls` is a permutation of `ls`. -/
theorem sortListNatList_perm (ls : List (List ℕ)) : (sortListNatList ls).Perm ls := by
  rw [sortListNatList]
  induction ls using List.reverseRecOn with
  | nil => exact List.Perm.refl []
  | append_singleton qs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (insertLeListNat_perm _ x).trans
      ((ih.cons x).trans (List.perm_append_singleton x qs).symm)

/-- `sortListNatList ls` is sorted in nondecreasing lexicographic order. -/
theorem pairwise_sortListNatList (ls : List (List ℕ)) :
    (sortListNatList ls).Pairwise (· ≤ ·) := by
  rw [sortListNatList]
  induction ls using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton qs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact pairwise_insertLeListNat ih x

/-- Taking the first entry of `sortListNatList` preserves nondecreasing `ℕ` order. -/
theorem pairwise_map_headD_sortListNatList (ls : List (List ℕ)) :
    ((sortListNatList ls).map (·.getD 0 0)).Pairwise (· ≤ ·) := by
  refine List.pairwise_map.mpr ((pairwise_sortListNatList ls).imp fun {a b} hab => ?_)
  rcases lt_or_eq_of_le hab with hlt | rfl
  · cases hlt with
    | nil => exact Nat.zero_le _
    | rel h => exact le_of_lt h
    | cons _ => exact le_rfl
  · exact le_rfl

/-- Taking the 2-element prefix of `sortListNatList` preserves lexicographic order. -/
theorem pairwise_map_take2_sortListNatList (ls : List (List ℕ)) :
    ((sortListNatList ls).map (·.take 2)).Pairwise (· ≤ ·) := by
  refine List.pairwise_map.mpr ((pairwise_sortListNatList ls).imp fun {a b} hab => ?_)
  rcases lt_or_eq_of_le hab with hlt | rfl
  · cases hlt with
    | nil =>
      simp only [List.take_nil, List.take_succ_cons]
      exact le_of_lt List.Lex.nil
    | rel h =>
      simp only [List.take_succ_cons]
      exact le_of_lt (List.Lex.rel h)
    | cons h =>
      cases h with
      | nil =>
        simp only [List.take_succ_cons, List.take_nil]
        exact le_of_lt (List.Lex.cons List.Lex.nil)
      | rel h2 =>
        simp only [List.take_succ_cons]
        exact le_of_lt (List.Lex.cons (List.Lex.rel h2))
      | cons _ =>
        simp only [List.take_succ_cons, List.take_zero]
        exact le_rfl
  · exact le_rfl

/-- `sortListNatList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_sortListNatList {γ : Type} {encIn : γ ↪ List Bool}
    {ls : γ → List (List ℕ)} (hls : ComputableInPolyTime ls encIn encTupleTable) :
    ComputableInPolyTime (fun a => sortListNatList (ls a)) encIn encTupleTable := by
  have hle := list_lex_le_unary
  have hstep : ComputableInPolyTime
      (fun p : (Unit × List (List ℕ)) × List ℕ => insertLeListNat p.1.2 p.2)
      (encProd (encProd encUnit encTupleTable) (encList encUnary)) encTupleTable := by
    have hcmp : ComputableInPolyTime
        (fun p : ((Unit × List (List ℕ)) × List ℕ) × List ℕ => decide (p.2 ≤ p.1.2))
        (encProd (encProd (encProd encUnit encTupleTable) (encList encUnary)) (encList encUnary))
        encBool :=
      hle.comp ((snd _ _).prod ((snd _ _).comp (fst _ _)))
    have hflt1 : ComputableInPolyTime
        (fun p : (Unit × List (List ℕ)) × List ℕ => p.1.2.filter fun y => decide (y ≤ p.2))
        (encProd (encProd encUnit encTupleTable) (encList encUnary)) encTupleTable :=
      filterWithInput (by fun_prop) hcmp
    have hflt2 : ComputableInPolyTime
        (fun p : (Unit × List (List ℕ)) × List ℕ => p.1.2.filter fun y => !(decide (y ≤ p.2)))
        (encProd (encProd encUnit encTupleTable) (encList encUnary)) encTupleTable :=
      filterWithInput (by fun_prop) (bool_not.comp hcmp)
    polytime [insertLeListNat]
  have hfn : ComputableInPolyTime sortListNatList encTupleTable encTupleTable := by
    refine foldlWith (par := fun _ : List (List ℕ) => ()) (list := fun l => l) (init := fun _ => [])
      (step := fun _ acc x => insertLeListNat acc x) (const ())
      (ComputableInPolyTime.id' (encIn := encTupleTable)) (const []) hstep
      (B := fun l =>
        let L := (encTupleTable l).length
        L * (2 * L + 1)) (by growth_poly) fun l i _ => ?_
    set L := (encTupleTable l).length
    have hp : (sortListNatList (l.take i)).Perm (l.take i) := sortListNatList_perm (l.take i)
    have hsub := List.take_sublist i l
    have hlen : (sortListNatList (l.take i)).length ≤ L :=
      hp.length_eq.le.trans (hsub.length_le.trans
        (SizedListEncoding.length_le (encA := encList encUnary) (encL := encTupleTable) l))
    exact length_encList_le_mul (encList encUnary) hlen fun ds hds =>
      SizedListEncoding.length_elem_le (encA := encList encUnary) (encL := encTupleTable) l ds
        (hsub.subset (hp.subset hds))
  exact hfn.comp hls

/-! ### 2. Concrete `FinPerm` builders (`swapFinPerm`, `permFromLists`, `exchBlocksFinPerm`) -/

/-- Concrete transposition swapping `a` and `b` on `Fin m`. -/
@[expose] def swapFinPerm (m a b : ℕ) : FinPerm :=
  ⟨m, (List.range m).map fun i => if decide (i = a) then b else if decide (i = b) then a else i⟩

/-- Concrete permutation mapping `src[k] ↦ dst[k]` and fixing points outside `src`. -/
@[expose] def permFromLists (m : ℕ) (src dst : List ℕ) : FinPerm :=
  ⟨m, (List.range m).map fun i => if decide (i ∈ src) then dst.getD (src.idxOf i) i else i⟩

/-- Concrete involution exchanging two disjoint equal-length blocks `L₁` and `L₂` pointwise. -/
@[expose] def exchBlocksFinPerm (m : ℕ) (L₁ L₂ : List ℕ) : FinPerm :=
  permFromLists m (L₁ ++ L₂) (L₂ ++ L₁)

/-- Degree of `swapFinPerm m a b` is `m`. -/
@[simp, scoped grind =] theorem swapFinPerm_deg (m a b : ℕ) : (swapFinPerm m a b).deg = m := rfl

/-- Degree of `permFromLists m src dst` is `m`. -/
@[simp, scoped grind =] theorem permFromLists_deg (m : ℕ) (src dst : List ℕ) :
    (permFromLists m src dst).deg = m := rfl

/-- Degree of `exchBlocksFinPerm m L₁ L₂` is `m`. -/
@[simp, scoped grind =] theorem exchBlocksFinPerm_deg (m : ℕ) (L₁ L₂ : List ℕ) :
    (exchBlocksFinPerm m L₁ L₂).deg = m := rfl

/-- `swapFinPerm m a b` is a valid `FinPerm` whenever `a < m` and `b < m`. -/
theorem swapFinPerm_valid {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (swapFinPerm m a b).Valid := by
  have heq : swapFinPerm m a b = FinPerm.ofEquivPerm (Equiv.swap (⟨a, ha⟩ : Fin m) ⟨b, hb⟩) := by
    refine FinPerm.ext rfl (List.ext_getElem (by simp [swapFinPerm, FinPerm.ofEquivPerm])
      fun i hi _ => ?_)
    have him : i < m := by simpa [swapFinPerm] using hi
    simp only [swapFinPerm, FinPerm.ofEquivPerm, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, Equiv.swap_apply_def, decide_eq_true_eq]
    split_ifs <;> simp_all [Fin.ext_iff]
  exact heq ▸ FinPerm.ofEquivPerm_valid _

/-- `swapFinPerm m a b` decodes directly to `Equiv.swap ⟨a, ha⟩ ⟨b, hb⟩`. -/
@[simp, scoped grind =] theorem toPermAt_swapFinPerm {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (swapFinPerm m a b).toPermAt (swapFinPerm_deg m a b) (swapFinPerm_valid ha hb) =
      Equiv.swap (⟨a, ha⟩ : Fin m) ⟨b, hb⟩ := by
  ext i
  rw [FinPerm.toPermAt_apply, FinPerm.applyNat]
  dsimp only [swapFinPerm]
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
  simp only [Equiv.swap_apply_def, decide_eq_true_eq]
  split_ifs <;> simp_all [Fin.ext_iff]

/-- Pointwise evaluation of `permFromLists` on any index `i < m`. -/
theorem permFromLists_applyNat {m : ℕ} {src dst : List ℕ} {i : ℕ} (hi : i < m) :
    (permFromLists m src dst).applyNat i =
      if i ∈ src then dst.getD (src.idxOf i) i else i := by
  rw [FinPerm.applyNat]
  dsimp only [permFromLists]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  simp only [decide_eq_true_eq]

/-- `permFromLists m src dst` is valid whenever `dst` is duplicate-free, `src` and `dst` have
equal length, `dst` lies below `m`, and `src`, `dst` cover the same subset of `[0, m)`. -/
theorem permFromLists_valid {m : ℕ} {src dst : List ℕ}
    (hdnd : dst.Nodup) (hlen : src.length = dst.length)
    (hdlt : ∀ x ∈ dst, x < m) (hsame : ∀ x < m, x ∈ src ↔ x ∈ dst) :
    (permFromLists m src dst).Valid := by
  refine ⟨by simp [permFromLists], ?_, fun y hy => ?_⟩
  · rw [permFromLists, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    have him := List.mem_range.mp hi
    have hjm := List.mem_range.mp hj
    simp only [decide_eq_true_eq] at hij
    split_ifs at hij with h1 h2 h2
    · have hk1 : src.idxOf i < src.length := List.idxOf_lt_length_of_mem h1
      have hk2 : src.idxOf j < src.length := List.idxOf_lt_length_of_mem h2
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hij
      have hidx : src.idxOf i = src.idxOf j := (List.Nodup.getElem_inj_iff hdnd).mp hij
      rw [← List.getElem_idxOf hk1, ← List.getElem_idxOf hk2]
      simp [hidx]
    · have hk1 : src.idxOf i < dst.length := hlen ▸ List.idxOf_lt_length_of_mem h1
      rw [List.getD_eq_getElem _ _ hk1] at hij
      exact absurd ((hsame j hjm).mpr (hij ▸ List.getElem_mem hk1)) h2
    · have hk2 : src.idxOf j < dst.length := hlen ▸ List.idxOf_lt_length_of_mem h2
      rw [List.getD_eq_getElem _ _ hk2] at hij
      exact absurd ((hsame i him).mpr (hij.symm ▸ List.getElem_mem hk2)) h1
    · exact hij
  · simp only [permFromLists, List.mem_map, List.mem_range, decide_eq_true_eq] at hy
    obtain ⟨i, him, rfl⟩ := hy
    split_ifs with h1
    · have hk : src.idxOf i < dst.length := hlen ▸ List.idxOf_lt_length_of_mem h1
      rw [List.getD_eq_getElem _ _ hk]
      exact hdlt _ (List.getElem_mem hk)
    · exact him

/-- Evaluation of `permFromLists` at `src[k]`. -/
theorem permFromLists_apply_getElem {m : ℕ} {src dst : List ℕ}
    (hsnd : src.Nodup) (hlen : src.length = dst.length) (hslt : ∀ x ∈ src, x < m)
    {k : ℕ} (hk : k < src.length) :
    (permFromLists m src dst).applyNat src[k] = dst[k]'(by omega) := by
  rw [permFromLists_applyNat (hslt _ (List.getElem_mem hk))]
  simp only [List.getElem_mem hk, ↓reduceIte]
  rw [hsnd.idxOf_getElem k hk, List.getD_eq_getElem _ _ (by omega)]

private theorem flatten_getElem_of_block {α : Type*} (blocks : List (List α)) {i pos : ℕ}
    (hi : i < blocks.length) (hpos : pos < blocks[i].length) :
    let off := ((blocks.take i).map List.length).sum
    ∃ hlt : off + pos < blocks.flatten.length, blocks.flatten[off + pos]'hlt = blocks[i][pos] := by
  have hsplit : blocks = blocks.take i ++ blocks[i] :: blocks.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i blocks]
    rw [List.drop_eq_getElem_cons hi]
  have hflat : blocks.flatten =
      (blocks.take i).flatten ++ blocks[i] ++ (blocks.drop (i + 1)).flatten := by
    calc blocks.flatten = (blocks.take i ++ blocks[i] :: blocks.drop (i + 1)).flatten :=
          congrArg List.flatten hsplit
      _ = (blocks.take i).flatten ++ blocks[i] ++ (blocks.drop (i + 1)).flatten := by
          rw [List.flatten_append, List.flatten_cons, ← List.append_assoc]
  have htake : (blocks.take i).flatten.length = ((blocks.take i).map List.length).sum :=
    List.length_flatten
  have hlt : ((blocks.take i).map List.length).sum + pos < blocks.flatten.length := by
    rw [hflat, List.length_append, List.length_append, htake]
    omega
  refine ⟨hlt, ?_⟩
  have h1 : blocks.flatten[((blocks.take i).map List.length).sum + pos]? = some blocks[i][pos] := by
    rw [hflat, List.getElem?_append_left (by rw [List.length_append, htake]; omega),
      List.getElem?_append_right (by rw [htake]; omega), htake, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hpos]
  rw [List.getElem?_eq_getElem hlt] at h1
  exact Option.some.inj h1

/-- Block-mapping specification for `permFromLists` on matching flattened block lists plus optional
trailing tails `sr` and `dr`. -/
theorem permFromLists_flatten_mem {m : ℕ} {srcB dstB : List (List ℕ)} {sr dr : List ℕ}
    (hblen : srcB.length = dstB.length)
    (heq : ∀ i (hi : i < srcB.length), srcB[i].length = (dstB[i]'(by omega)).length)
    (hsnd : (srcB.flatten ++ sr).Nodup)
    (hlen : (srcB.flatten ++ sr).length = (dstB.flatten ++ dr).length)
    (hslt : ∀ x ∈ srcB.flatten ++ sr, x < m)
    {i : ℕ} (hi : i < srcB.length) {x : ℕ} (hx : x ∈ srcB[i]) :
    (permFromLists m (srcB.flatten ++ sr) (dstB.flatten ++ dr)).applyNat x ∈
      dstB[i]'(by omega) := by
  obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hx
  have hpos2 : pos < (dstB[i]'(by omega)).length := by have := heq i hi; omega
  obtain ⟨hlt1, hget1⟩ := flatten_getElem_of_block srcB hi hpos
  obtain ⟨hlt2, hget2⟩ := flatten_getElem_of_block dstB (by omega : i < dstB.length) hpos2
  have hoff : ((srcB.take i).map List.length).sum = ((dstB.take i).map List.length).sum := by
    refine congrArg List.sum (List.ext_getElem (by simp; omega) fun j hj _ => ?_)
    have hj' : j < srcB.length := by simp at hj; omega
    simp only [List.getElem_map, List.getElem_take]
    exact heq j hj'
  set off := ((srcB.take i).map List.length).sum
  have hidx : off + pos < (srcB.flatten ++ sr).length := by rw [List.length_append]; omega
  have hsrc : (srcB.flatten ++ sr)[off + pos]'hidx = srcB[i][pos] := by
    rw [List.getElem_append_left hlt1]; exact hget1
  have hdst : (dstB.flatten ++ dr)[off + pos]'(by omega) = (dstB[i]'(by omega))[pos]'hpos2 := by
    rw [List.getElem_append_left (by omega : off + pos < dstB.flatten.length)]
    simpa only [off, hoff] using hget2
  rw [← hsrc, permFromLists_apply_getElem hsnd hlen hslt hidx, hdst]
  exact List.getElem_mem hpos2

/-- `swapFinPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_swapFinPerm {γ : Type} {encIn : γ ↪ List Bool}
    {m a b : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => swapFinPerm (m x) (a x) (b x)) encIn encFinPerm := by
  polytime [swapFinPerm]

/-- `permFromLists` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_permFromLists {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {src dst : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hs : ComputableInPolyTime src encIn (encList encUnary))
    (hd : ComputableInPolyTime dst encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => permFromLists (m x) (src x) (dst x)) encIn encFinPerm := by
  polytime [permFromLists]

/-- `exchBlocksFinPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_exchBlocksFinPerm {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {l₁ l₂ : γ → List ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (h1 : ComputableInPolyTime l₁ encIn (encList encUnary))
    (h2 : ComputableInPolyTime l₂ encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => exchBlocksFinPerm (m x) (l₁ x) (l₂ x)) encIn encFinPerm := by
  polytime [exchBlocksFinPerm]

/-! ### 3. Colored-partition and subset alignment (`partStabGens`, `isoPart`, `setOps`) -/

/-- Canonical sorted list of vertices `< m` in the block of `v` under `p`. -/
@[expose] def partBlkList (m : ℕ) (p : SoJPartData) (v : ℕ) : List ℕ :=
  (List.range m).filter fun w => decide (w ∈ p.blocks.getD v [])

/-- Canonical sorted list of block representatives (least vertex of each block). -/
@[expose] def partReps (m : ℕ) (p : SoJPartData) : List ℕ :=
  (List.range m).filter fun v => decide ((partBlkList m p v).head? = some v)

/-- First block representative sharing the color of `r`. -/
@[expose] def partFirstRep (m : ℕ) (p : SoJPartData) (r : ℕ) : ℕ :=
  ((partReps m p).find? fun r' => decide (p.colors.getD r' 0 = p.colors.getD r 0)).getD r

/-- Stabilizer generators for a colored partition `p` on `Fin m`: within-block transpositions plus
block exchanges between each block and the first block of its color. -/
@[expose] def partStabGens (m : ℕ) (p : SoJPartData) : PermGroupGen :=
  let reps := partReps m p
  let within := reps.flatMap fun r =>
    ((partBlkList m p r).filter fun w => decide (w ≠ r)).map (swapFinPerm m r)
  let exch := (reps.filter fun r => decide (partFirstRep m p r ≠ r)).map fun r =>
    exchBlocksFinPerm m (partBlkList m p (partFirstRep m p r)) (partBlkList m p r)
  ⟨m, within ++ exch⟩

/-- Canonical isomorphism search between two colored partitions on `Fin m` via sorted
`(color, blockSize, rep)` keys. -/
@[expose] def isoPart (m : ℕ) (p q : SoJPartData) : Option FinPerm :=
  let ks₁ := sortListNatList ((partReps m p).map fun r =>
    [p.colors.getD r 0, (partBlkList m p r).length, r])
  let ks₂ := sortListNatList ((partReps m q).map fun r =>
    [q.colors.getD r 0, (partBlkList m q r).length, r])
  if decide (ks₁.map (·.take 2) = ks₂.map (·.take 2)) then
    let src := ks₁.flatMap fun k => partBlkList m p (k.getD 2 0)
    let dst := ks₂.flatMap fun k => partBlkList m q (k.getD 2 0)
    some (permFromLists m src dst)
  else none

/-- Degree of `partStabGens m p` is `m`. -/
@[simp, scoped grind =] theorem partStabGens_deg (m : ℕ) (p : SoJPartData) :
    (partStabGens m p).deg = m := rfl

/-- Membership in `partBlkList m p v` characterizes vertices `< m` in `p.blocks.getD v []`. -/
theorem mem_partBlkList {m : ℕ} {p : SoJPartData} {v w : ℕ} :
    w ∈ partBlkList m p v ↔ w < m ∧ w ∈ p.blocks.getD v [] := by
  simp only [partBlkList, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- Membership in `partBlkList` for a `Fin m` representative matches `toColoredPartitionAt`. -/
theorem mem_partBlkList_fin {m : ℕ} {p : SoJPartData} {v : Fin m} {w : ℕ} :
    w ∈ partBlkList m p v.val ↔
      ∃ hw : w < m, (⟨w, hw⟩ : Fin m) ∈ (p.toColoredPartitionAt m).blk v := by
  rw [mem_partBlkList]
  exact ⟨fun ⟨hw, h⟩ =>
      ⟨hw, by simpa only [SoJPartData.toColoredPartitionAt_blk, mem_setOf] using h⟩,
    fun ⟨hw, h⟩ =>
      ⟨hw, by simpa only [SoJPartData.toColoredPartitionAt_blk, mem_setOf] using h⟩⟩

/-- `partBlkList m p v` is duplicate-free. -/
theorem partBlkList_nodup (m : ℕ) (p : SoJPartData) (v : ℕ) : (partBlkList m p v).Nodup :=
  List.nodup_range.filter _

private theorem partBlkList_congr {m : ℕ} {p : SoJPartData} {u v : Fin m}
    (h : (p.toColoredPartitionAt m).blk u = (p.toColoredPartitionAt m).blk v) :
    partBlkList m p u.val = partBlkList m p v.val := by
  dsimp only [partBlkList]
  refine List.filter_congr fun w hw => ?_
  have hwm := List.mem_range.mp hw
  have hiff : (⟨w, hwm⟩ : Fin m) ∈ (p.toColoredPartitionAt m).blk u ↔
      (⟨w, hwm⟩ : Fin m) ∈ (p.toColoredPartitionAt m).blk v := by rw [h]
  simp only [SoJPartData.toColoredPartitionAt_blk, mem_setOf] at hiff
  exact decide_eq_decide.mpr hiff

/-- Length of `partBlkList m p v.val` equals the cardinality of the decoded block. -/
theorem length_partBlkList_eq_card {m : ℕ} {p : SoJPartData} (v : Fin m) :
    (partBlkList m p v.val).length = ((p.toColoredPartitionAt m).blk v).card := by
  rw [← List.toFinset_card_of_nodup (partBlkList_nodup m p v.val)]
  refine Finset.card_bij
    (fun w hw => ⟨w, (mem_partBlkList_fin.mp (List.mem_toFinset.mp hw)).1⟩)
    (fun w hw => (mem_partBlkList_fin.mp (List.mem_toFinset.mp hw)).2)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun w hw => ⟨w.val, List.mem_toFinset.mpr (mem_partBlkList_fin.mpr ⟨w.isLt, hw⟩), rfl⟩)

/-- Every vertex belongs to the block of some representative in `partReps m p`. -/
theorem partReps_cover {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) (v : Fin m) :
    ∃ r ∈ partReps m p, ∃ hr : r < m,
      (p.toColoredPartitionAt m).blk ⟨r, hr⟩ = (p.toColoredPartitionAt m).blk v := by
  have hne : partBlkList m p v.val ≠ [] :=
    List.ne_nil_of_mem (mem_partBlkList_fin.mpr ⟨v.isLt, hp.mem_blk v (mem_univ v)⟩)
  cases hl : partBlkList m p v.val with
  | nil => exact absurd hl hne
  | cons r tl =>
    obtain ⟨hr, hrv⟩ := mem_partBlkList_fin.mp (hl ▸ List.mem_cons_self)
    have hblk := hp.blk_eq v (mem_univ v) ⟨r, hr⟩ hrv
    refine ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr hr, decide_eq_true ?_⟩, hr, hblk⟩
    rw [show r = (⟨r, hr⟩ : Fin m).val from rfl, partBlkList_congr hblk, hl]
    rfl

/-- Distinct representatives in `partReps m p` represent distinct blocks. -/
theorem partReps_blk_inj {m : ℕ} {p : SoJPartData} {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (h2 : r₂ ∈ partReps m p)
    (hblk : (p.toColoredPartitionAt m).blk ⟨r₁, (List.mem_range.mp (List.mem_filter.mp h1).1)⟩ =
      (p.toColoredPartitionAt m).blk ⟨r₂, (List.mem_range.mp (List.mem_filter.mp h2).1)⟩) :
    r₁ = r₂ := by
  have hh1 := of_decide_eq_true (List.mem_filter.mp h1).2
  have hh2 := of_decide_eq_true (List.mem_filter.mp h2).2
  rw [partBlkList_congr hblk, hh2] at hh1
  exact Option.some.inj hh1.symm

/-- `partFirstRep m p r` lies in `partReps m p` and shares the color of `r`. -/
theorem partFirstRep_spec {m : ℕ} {p : SoJPartData} {r : ℕ} (hr : r ∈ partReps m p) :
    partFirstRep m p r ∈ partReps m p ∧
      p.colors.getD (partFirstRep m p r) 0 = p.colors.getD r 0 := by
  have hex : ∃ r' ∈ partReps m p, decide (p.colors.getD r' 0 = p.colors.getD r 0) = true :=
    ⟨r, hr, decide_eq_true rfl⟩
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have heq : partFirstRep m p r = r' := by
    rw [partFirstRep, hr']
    rfl
  have hsome := List.find?_some hr'
  have hcol : p.colors.getD r' 0 = p.colors.getD r 0 := of_decide_eq_true hsome
  exact ⟨heq ▸ List.mem_of_find?_eq_some hr', heq ▸ hcol⟩

/-- `partFirstRep` depends only on the color of `r`. -/
theorem partFirstRep_eq_of_col {m : ℕ} {p : SoJPartData} {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (hcol : p.colors.getD r₁ 0 = p.colors.getD r₂ 0) :
    partFirstRep m p r₁ = partFirstRep m p r₂ := by
  have hex : ∃ r' ∈ partReps m p, decide (p.colors.getD r' 0 = p.colors.getD r₁ 0) = true :=
    ⟨r₁, h1, decide_eq_true rfl⟩
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [partFirstRep, partFirstRep, ← hcol, hr']
  rfl

/-- Characterization of the permutation action on a `ColoredPartition`. -/
theorem smul_coloredPartition_eq_iff {Γ : Type*} [DecidableEq Γ]
    (σ : Equiv.Perm Γ) (P Q : ColoredPartition Γ ℕ) :
    σ • P = Q ↔ ∀ x : Γ, Q.col (σ x) = P.col x ∧ Q.blk (σ x) = σ • P.blk x := by
  constructor
  · rintro rfl x
    simp [smul_coloredPartition_col, smul_coloredPartition_blk]
  · intro h
    refine ColoredPartition.ext (funext fun x => ?_) (funext fun x => ?_)
    · have := (h (σ⁻¹ x)).1
      simpa [smul_coloredPartition_col] using this.symm
    · have := (h (σ⁻¹ x)).2
      simpa [smul_coloredPartition_blk] using this.symm

private theorem partBlkList_disj_of_ne {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (h2 : r₂ ∈ partReps m p) (hne : r₁ ≠ r₂) :
    List.Disjoint (partBlkList m p r₁) (partBlkList m p r₂) := fun w hw1 hw2 => by
  have hr1 : r₁ < m := List.mem_range.mp (List.mem_filter.mp h1).1
  have hr2 : r₂ < m := List.mem_range.mp (List.mem_filter.mp h2).1
  obtain ⟨hwm, hb1⟩ := mem_partBlkList_fin (v := ⟨r₁, hr1⟩).mp hw1
  obtain ⟨_, hb2⟩ := mem_partBlkList_fin (v := ⟨r₂, hr2⟩).mp hw2
  have heq := (hp.blk_eq ⟨r₁, hr1⟩ (mem_univ _) ⟨w, hwm⟩ hb1).symm.trans
    (hp.blk_eq ⟨r₂, hr2⟩ (mem_univ _) ⟨w, hwm⟩ hb2)
  exact hne (partReps_blk_inj h1 h2 heq)

/-- `exchBlocksFinPerm` on two distinct equal-color blocks is a valid `FinPerm`. -/
theorem exchBlocksFinPerm_valid {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (h2 : r₂ ∈ partReps m p) (hne : r₁ ≠ r₂)
    (hcol : p.colors.getD r₁ 0 = p.colors.getD r₂ 0) :
    (exchBlocksFinPerm m (partBlkList m p r₁) (partBlkList m p r₂)).Valid := by
  have hr1 : r₁ < m := List.mem_range.mp (List.mem_filter.mp h1).1
  have hr2 : r₂ < m := List.mem_range.mp (List.mem_filter.mp h2).1
  have hdisj := partBlkList_disj_of_ne hp h1 h2 hne
  have hlen : (partBlkList m p r₁).length = (partBlkList m p r₂).length := by
    rw [length_partBlkList_eq_card ⟨r₁, hr1⟩, length_partBlkList_eq_card ⟨r₂, hr2⟩]
    exact hp.card_eq ⟨r₁, hr1⟩ (mem_univ _) ⟨r₂, hr2⟩ (mem_univ _) hcol
  exact permFromLists_valid
    ((partBlkList_nodup m p r₂).append (partBlkList_nodup m p r₁) hdisj.symm)
    (by simp [hlen])
    (fun x hx => (List.mem_append.mp hx).elim (fun h => (mem_partBlkList.mp h).1)
      fun h => (mem_partBlkList.mp h).1)
    (fun x _ => by simp [List.mem_append, or_comm])

private theorem exchBlocksFinPerm_smul_blk_aux {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (h2 : r₂ ∈ partReps m p) (hne : r₁ ≠ r₂)
    (hcol : p.colors.getD r₁ 0 = p.colors.getD r₂ 0) :
    let hg := exchBlocksFinPerm_valid hp h1 h2 hne hcol
    let π := (exchBlocksFinPerm m (partBlkList m p r₁) (partBlkList m p r₂)).toPermAt
      (exchBlocksFinPerm_deg _ _ _) hg
    π • (p.toColoredPartitionAt m).blk ⟨r₁, List.mem_range.mp (List.mem_filter.mp h1).1⟩ =
      (p.toColoredPartitionAt m).blk ⟨r₂, List.mem_range.mp (List.mem_filter.mp h2).1⟩ ∧
    π • (p.toColoredPartitionAt m).blk ⟨r₂, List.mem_range.mp (List.mem_filter.mp h2).1⟩ =
      (p.toColoredPartitionAt m).blk ⟨r₁, List.mem_range.mp (List.mem_filter.mp h1).1⟩ := by
  have hr1 : r₁ < m := List.mem_range.mp (List.mem_filter.mp h1).1
  have hr2 : r₂ < m := List.mem_range.mp (List.mem_filter.mp h2).1
  set L₁ := partBlkList m p r₁
  set L₂ := partBlkList m p r₂
  have hdisj := partBlkList_disj_of_ne hp h1 h2 hne
  have hlen : L₁.length = L₂.length := by
    rw [length_partBlkList_eq_card ⟨r₁, hr1⟩, length_partBlkList_eq_card ⟨r₂, hr2⟩]
    exact hp.card_eq ⟨r₁, hr1⟩ (mem_univ _) ⟨r₂, hr2⟩ (mem_univ _) hcol
  have hnd : ([L₁, L₂].flatten ++ []).Nodup := by
    simpa using (partBlkList_nodup m p r₁).append (partBlkList_nodup m p r₂) hdisj
  have hlt : ∀ x ∈ [L₁, L₂].flatten ++ [], x < m := fun x hx => by
    simp only [List.flatten, List.append_eq, List.append_nil] at hx
    exact (List.mem_append.mp hx).elim (fun h => (mem_partBlkList.mp h).1)
      fun h => (mem_partBlkList.mp h).1
  have hfl : ([L₁, L₂].flatten ++ []).length = ([L₂, L₁].flatten ++ []).length := by simp [hlen]
  have hbe : ∀ i (hi : i < [L₁, L₂].length),
      [L₁, L₂][i].length = ([L₂, L₁][i]'(by simpa using hi)).length :=
    fun i hi => by
      rcases i with _ | _ | i
      · exact hlen
      · exact hlen.symm
      · simp at hi
  have hmap (i : ℕ) (hi : i < 2) (x : Fin m) (hx : x.val ∈ [L₁, L₂][i]) :
      ((exchBlocksFinPerm m L₁ L₂).toPermAt (exchBlocksFinPerm_deg _ _ _)
        (exchBlocksFinPerm_valid hp h1 h2 hne hcol) x).val ∈ [L₂, L₁][i] := by
    rw [FinPerm.toPermAt_apply, exchBlocksFinPerm]
    have hm := permFromLists_flatten_mem (m := m) (srcB := [L₁, L₂]) (dstB := [L₂, L₁])
      (sr := []) (dr := []) rfl hbe hnd hfl hlt hi hx
    simpa using hm
  refine ⟨Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by
      rw [card_smul_finset]
      exact (hp.card_eq ⟨r₁, hr1⟩ (mem_univ _) ⟨r₂, hr2⟩ (mem_univ _) hcol).symm.le),
    Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by
      rw [card_smul_finset]
      exact (hp.card_eq ⟨r₁, hr1⟩ (mem_univ _) ⟨r₂, hr2⟩ (mem_univ _) hcol).le)⟩
  · obtain ⟨x, hx, rfl⟩ := mem_smul_finset.mp hy
    exact (mem_partBlkList_fin (v := ⟨r₂, hr2⟩).mp
      (hmap 0 (by omega) x (mem_partBlkList_fin (v := ⟨r₁, hr1⟩).mpr ⟨x.isLt, hx⟩))).2
  · obtain ⟨x, hx, rfl⟩ := mem_smul_finset.mp hy
    exact (mem_partBlkList_fin (v := ⟨r₁, hr1⟩).mp
      (hmap 1 (by omega) x (mem_partBlkList_fin (v := ⟨r₂, hr2⟩).mpr ⟨x.isLt, hx⟩))).2

/-- `exchBlocksFinPerm` fixes every point outside both exchanged blocks. -/
theorem exchBlocksFinPerm_fix {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (h2 : r₂ ∈ partReps m p) (hne : r₁ ≠ r₂)
    (hcol : p.colors.getD r₁ 0 = p.colors.getD r₂ 0) {x : Fin m}
    (hx1 : x ∉ (p.toColoredPartitionAt m).blk ⟨r₁, List.mem_range.mp (List.mem_filter.mp h1).1⟩)
    (hx2 : x ∉ (p.toColoredPartitionAt m).blk ⟨r₂, List.mem_range.mp (List.mem_filter.mp h2).1⟩) :
    (exchBlocksFinPerm m (partBlkList m p r₁) (partBlkList m p r₂)).toPermAt
      (exchBlocksFinPerm_deg _ _ _) (exchBlocksFinPerm_valid hp h1 h2 hne hcol) x = x := by
  refine Fin.ext ?_
  rw [FinPerm.toPermAt_apply, exchBlocksFinPerm, permFromLists_applyNat x.isLt]
  have hnx1 : x.val ∉ partBlkList m p r₁ := fun h =>
    hx1 (mem_partBlkList_fin (v := ⟨r₁, List.mem_range.mp (List.mem_filter.mp h1).1⟩).mp h).2
  have hnx2 : x.val ∉ partBlkList m p r₂ := fun h =>
    hx2 (mem_partBlkList_fin (v := ⟨r₂, List.mem_range.mp (List.mem_filter.mp h2).1⟩).mp h).2
  simp [List.mem_append, hnx1, hnx2]

/-- `exchBlocksFinPerm` stabilizes `p.toColoredPartitionAt m`. -/
theorem exchBlocksFinPerm_smul {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (h2 : r₂ ∈ partReps m p) (hne : r₁ ≠ r₂)
    (hcol : p.colors.getD r₁ 0 = p.colors.getD r₂ 0) :
    (exchBlocksFinPerm m (partBlkList m p r₁) (partBlkList m p r₂)).toPermAt
      (exchBlocksFinPerm_deg _ _ _) (exchBlocksFinPerm_valid hp h1 h2 hne hcol) •
      p.toColoredPartitionAt m = p.toColoredPartitionAt m := by
  have hr1 : r₁ < m := List.mem_range.mp (List.mem_filter.mp h1).1
  have hr2 : r₂ < m := List.mem_range.mp (List.mem_filter.mp h2).1
  set π := (exchBlocksFinPerm m (partBlkList m p r₁) (partBlkList m p r₂)).toPermAt
    (exchBlocksFinPerm_deg _ _ _) (exchBlocksFinPerm_valid hp h1 h2 hne hcol)
  obtain ⟨hB1, hB2⟩ := exchBlocksFinPerm_smul_blk_aux hp h1 h2 hne hcol
  rw [smul_coloredPartition_eq_iff]
  intro x
  by_cases hx1 : x ∈ (p.toColoredPartitionAt m).blk ⟨r₁, hr1⟩
  · have hπx : π x ∈ (p.toColoredPartitionAt m).blk ⟨r₂, hr2⟩ := hB1 ▸ smul_mem_smul_finset hx1
    refine ⟨(hp.col_eq ⟨r₂, hr2⟩ (mem_univ _) (π x) hπx).trans
        (hcol.symm.trans (hp.col_eq ⟨r₁, hr1⟩ (mem_univ _) x hx1).symm), ?_⟩
    rw [hp.blk_eq ⟨r₂, hr2⟩ (mem_univ _) (π x) hπx, hp.blk_eq ⟨r₁, hr1⟩ (mem_univ _) x hx1, hB1]
  · by_cases hx2 : x ∈ (p.toColoredPartitionAt m).blk ⟨r₂, hr2⟩
    · have hπx : π x ∈ (p.toColoredPartitionAt m).blk ⟨r₁, hr1⟩ := hB2 ▸ smul_mem_smul_finset hx2
      refine ⟨(hp.col_eq ⟨r₁, hr1⟩ (mem_univ _) (π x) hπx).trans
          (hcol.trans (hp.col_eq ⟨r₂, hr2⟩ (mem_univ _) x hx2).symm), ?_⟩
      rw [hp.blk_eq ⟨r₁, hr1⟩ (mem_univ _) (π x) hπx, hp.blk_eq ⟨r₂, hr2⟩ (mem_univ _) x hx2, hB2]
    · have hxf : π x = x := exchBlocksFinPerm_fix hp h1 h2 hne hcol hx1 hx2
      refine ⟨by rw [hxf], ?_⟩
      rw [hxf]
      ext y
      rw [mem_smul_finset]
      have hyf (z : Fin m) (hz : z ∈ (p.toColoredPartitionAt m).blk x) : π z = z :=
        exchBlocksFinPerm_fix hp h1 h2 hne hcol
          (fun h => hx1 (hp.blk_eq ⟨r₁, hr1⟩ (mem_univ _) z h ▸
            (hp.blk_eq x (mem_univ _) z hz).symm ▸ hp.mem_blk x (mem_univ x)))
          (fun h => hx2 (hp.blk_eq ⟨r₂, hr2⟩ (mem_univ _) z h ▸
            (hp.blk_eq x (mem_univ _) z hz).symm ▸ hp.mem_blk x (mem_univ x)))
      exact ⟨fun hy => ⟨y, hy, hyf y hy⟩, fun ⟨z, hz, hzy⟩ => by
        rw [Equiv.Perm.smul_def, hyf z hz] at hzy
        exact hzy ▸ hz⟩

/-- Every generator in `partStabGens m p` is a valid permutation of degree `m`. -/
theorem partStabGens_valid {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) :
    (partStabGens m p).Valid := by
  intro g hg
  simp only [partStabGens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hg
  rcases hg with ⟨r, hr, w, ⟨hw, _⟩, rfl⟩ | ⟨r, ⟨hr, hne⟩, rfl⟩
  · exact ⟨rfl, swapFinPerm_valid (List.mem_range.mp (List.mem_filter.mp hr).1)
      (mem_partBlkList.mp hw).1⟩
  · obtain ⟨hmem₀, hcol₀⟩ := partFirstRep_spec hr
    exact ⟨rfl, exchBlocksFinPerm_valid hp hmem₀ hr hne hcol₀⟩

/-- Swapping two vertices in the same block stabilizes a colored partition. -/
theorem swap_mem_stabilizer_part {m t : ℕ} {P : ColoredPartition (Fin m) ℕ}
    (hp : IsColoredPartition univ t P) {a b : Fin m} (hb : b ∈ P.blk a) :
    Equiv.swap a b • P = P := by
  rw [smul_coloredPartition_eq_iff]
  intro x
  have ha : a ∈ P.blk a := hp.mem_blk a (mem_univ a)
  by_cases hx : x ∈ P.blk a
  · have hswx : Equiv.swap a b x ∈ P.blk a := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    refine ⟨(hp.col_eq a (mem_univ _) _ hswx).trans (hp.col_eq a (mem_univ _) _ hx).symm, ?_⟩
    rw [hp.blk_eq a (mem_univ _) _ hswx, hp.blk_eq a (mem_univ _) _ hx]
    symm
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_smul_finset])
    obtain ⟨z, hz, rfl⟩ := mem_smul_finset.mp hy
    rw [Equiv.Perm.smul_def, Equiv.swap_apply_def]
    split_ifs <;> assumption
  · have hswx : Equiv.swap a b x = x :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ hb))
    refine ⟨by rw [hswx], ?_⟩
    rw [hswx]
    ext y
    rw [mem_smul_finset]
    have hfz (z : Fin m) (hz : z ∈ P.blk x) : Equiv.swap a b z = z :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => hx <| by
          have heq := hp.blk_eq x (mem_univ _) z hz
          subst h
          exact heq ▸ hp.mem_blk x (mem_univ x))
        (fun h => hx <| by
          have heq := (hp.blk_eq a (mem_univ _) b hb).symm.trans (h ▸ hp.blk_eq x (mem_univ _) z hz)
          exact heq ▸ hp.mem_blk x (mem_univ x))
    exact ⟨fun hy => ⟨y, hy, hfz y hy⟩, fun ⟨z, hz, hzy⟩ => by
      rw [Equiv.Perm.smul_def, hfz z hz] at hzy
      exact hzy ▸ hz⟩

/-- Every permutation in `(partStabGens m p).toSubgroupAt` stabilizes
`p.toColoredPartitionAt m`. -/
theorem partStabGens_le_stabilizer {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) :
    (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp) ≤
      MulAction.stabilizer (Equiv.Perm (Fin m)) (p.toColoredPartitionAt m) := by
  rw [PermGroupGen.toSubgroupAt_eq_closure, Subgroup.closure_le]
  rintro _ ⟨g, hg, rfl⟩
  change _ ∈ MulAction.stabilizer (Equiv.Perm (Fin m)) (p.toColoredPartitionAt m)
  rw [MulAction.mem_stabilizer_iff]
  simp only [partStabGens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hg
  rcases hg with ⟨r, hr, w, ⟨hw, _⟩, rfl⟩ | ⟨r, ⟨hr, hne⟩, rfl⟩
  · have hr' := List.mem_range.mp (List.mem_filter.mp hr).1
    obtain ⟨hw', hwb⟩ := mem_partBlkList_fin (v := ⟨r, hr'⟩).mp hw
    have hsw : (swapFinPerm m r w).toPermAt (swapFinPerm_deg m r w) (swapFinPerm_valid hr' hw') =
        Equiv.swap (⟨r, hr'⟩ : Fin m) ⟨w, hw'⟩ := toPermAt_swapFinPerm hr' hw'
    rw [show (swapFinPerm m r w).toPermAt _ _ = Equiv.swap (⟨r, hr'⟩ : Fin m) ⟨w, hw'⟩ from hsw]
    exact swap_mem_stabilizer_part hp hwb
  · obtain ⟨hmem₀, hcol₀⟩ := partFirstRep_spec hr
    exact exchBlocksFinPerm_smul hp hmem₀ hr hne hcol₀

/-- Every within-block transposition lies in `(partStabGens m p).toSubgroupAt`. -/
theorem mem_partStabGens_swap {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {x y : Fin m}
    (hy : y ∈ (p.toColoredPartitionAt m).blk x) :
    Equiv.swap x y ∈
      (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp) := by
  set G := (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp)
  by_cases hxy : x = y
  · subst hxy
    rw [Equiv.swap_self]
    exact G.one_mem
  obtain ⟨r, hr, hr', hblk⟩ := partReps_cover hp x
  have hrx : x ∈ (p.toColoredPartitionAt m).blk ⟨r, hr'⟩ :=
    hblk.symm ▸ hp.mem_blk x (mem_univ x)
  have hry : y ∈ (p.toColoredPartitionAt m).blk ⟨r, hr'⟩ := hblk.symm ▸ hy
  have hmem_sw (z : Fin m) (hz : z ∈ (p.toColoredPartitionAt m).blk ⟨r, hr'⟩) :
      Equiv.swap (⟨r, hr'⟩ : Fin m) z ∈ G := by
    by_cases hzr : z = ⟨r, hr'⟩
    · subst hzr
      rw [Equiv.swap_self]
      exact G.one_mem
    · have hgm : swapFinPerm m r z.val ∈ (partStabGens m p).gens := by
        simp only [partStabGens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inl ⟨r, hr, z.val, ⟨mem_partBlkList_fin (v := ⟨r, hr'⟩).mpr ⟨z.isLt, hz⟩,
          fun h => hzr (Fin.ext h)⟩, rfl⟩
      have hmem := PermGroupGen.mem_toSubgroupAt_of_mem_gens (partStabGens_deg m p)
        (partStabGens_valid hp) hgm
      exact toPermAt_swapFinPerm hr' z.isLt ▸ hmem
  by_cases hxr : x = ⟨r, hr'⟩
  · exact hxr ▸ hmem_sw y hry
  · by_cases hyr : y = ⟨r, hr'⟩
    · rw [hyr, Equiv.swap_comm]
      exact hmem_sw x hrx
    · have hconj : Equiv.swap x y = Equiv.swap ⟨r, hr'⟩ x * Equiv.swap ⟨r, hr'⟩ y *
          Equiv.swap ⟨r, hr'⟩ x := by
        ext z
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      rw [hconj]
      exact G.mul_mem (G.mul_mem (hmem_sw x hrx) (hmem_sw y hry)) (hmem_sw x hrx)

private theorem mem_partStabGens_exch_first {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {r₀ r : ℕ}
    (h0 : r₀ ∈ partReps m p) (hr : r ∈ partReps m p)
    (hfr : partFirstRep m p r = r₀) (hn : r₀ ≠ r) :
    let hcol : p.colors.getD r₀ 0 = p.colors.getD r 0 := hfr ▸ (partFirstRep_spec hr).2
    let hg := exchBlocksFinPerm_valid hp h0 hr hn hcol
    (exchBlocksFinPerm m (partBlkList m p r₀) (partBlkList m p r)).toPermAt
      (exchBlocksFinPerm_deg _ _ _) hg ∈
      (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp) := by
  have hgm : exchBlocksFinPerm m (partBlkList m p r₀) (partBlkList m p r) ∈
      (partStabGens m p).gens := by
    simp only [partStabGens, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact Or.inr ⟨r, ⟨hr, hfr ▸ hn⟩, by rw [hfr]⟩
  exact PermGroupGen.mem_toSubgroupAt_of_mem_gens (partStabGens_deg m p)
    (partStabGens_valid hp) hgm

private theorem exch_conj_spec {m : ℕ} {B₀ B₁ B₂ : Finset (Fin m)} {π₁ π₂ : Equiv.Perm (Fin m)}
    (hd01 : Disjoint B₀ B₁) (hd02 : Disjoint B₀ B₂) (hd12 : Disjoint B₁ B₂)
    (h1_01 : π₁ • B₀ = B₁) (h2_02 : π₂ • B₀ = B₂) (h2_20 : π₂ • B₂ = B₀)
    (hfix1 : ∀ x : Fin m, x ∉ B₀ → x ∉ B₁ → π₁ x = x)
    (hfix2 : ∀ x : Fin m, x ∉ B₀ → x ∉ B₂ → π₂ x = x) :
    (π₂ * π₁⁻¹ * π₂⁻¹) • B₁ = B₂ ∧
      ∀ x : Fin m, x ∉ B₁ → x ∉ B₂ → (π₂ * π₁⁻¹ * π₂⁻¹) x = x := by
  refine ⟨?_, fun x hx1 hx2 => ?_⟩
  · have hfixB1 : π₂⁻¹ • B₁ = B₁ := by
      ext y
      rw [mem_smul_finset]
      have hf (z : Fin m) (hz : z ∈ B₁) : π₂⁻¹ z = z :=
        Equiv.Perm.inv_eq_iff_eq.mpr (hfix2 z (Finset.disjoint_right.mp hd01 hz)
          (Finset.disjoint_left.mp hd12 hz)).symm
      exact ⟨fun ⟨z, hz, hzy⟩ => by rw [Equiv.Perm.smul_def, hf z hz] at hzy; exact hzy ▸ hz,
        fun hy => ⟨y, hy, hf y hy⟩⟩
    rw [mul_smul, mul_smul, hfixB1, inv_smul_eq_iff.mpr h1_01.symm, h2_02]
  · by_cases hx0 : x ∈ B₀
    · have hπ2x : π₂⁻¹ x ∈ B₂ := by
        have := smul_mem_smul_finset (a := π₂⁻¹) hx0
        rwa [inv_smul_eq_iff.mpr h2_20.symm] at this
      have h1f : π₁⁻¹ (π₂⁻¹ x) = π₂⁻¹ x := Equiv.Perm.inv_eq_iff_eq.mpr
        (hfix1 (π₂⁻¹ x) (Finset.disjoint_right.mp hd02 hπ2x)
          (Finset.disjoint_right.mp hd12 hπ2x)).symm
      simp only [Equiv.Perm.mul_apply, h1f]
      exact π₂.apply_symm_apply x
    · have h2f : π₂⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr (hfix2 x hx0 hx2).symm
      have h1f : π₁⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.mpr (hfix1 x hx0 hx1).symm
      simp only [Equiv.Perm.mul_apply, h2f, h1f, hfix2 x hx0 hx2]

/-- Any two distinct equal-color blocks can be exchanged by an element of `partStabGens` fixing all
other blocks pointwise. -/
theorem mem_partStabGens_exch {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) {r₁ r₂ : ℕ}
    (h1 : r₁ ∈ partReps m p) (h2 : r₂ ∈ partReps m p) (hne : r₁ ≠ r₂)
    (hcol : p.colors.getD r₁ 0 = p.colors.getD r₂ 0) :
    ∃ π ∈ (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp),
      π • (p.toColoredPartitionAt m).blk ⟨r₁, List.mem_range.mp (List.mem_filter.mp h1).1⟩ =
        (p.toColoredPartitionAt m).blk ⟨r₂, List.mem_range.mp (List.mem_filter.mp h2).1⟩ ∧
      ∀ x : Fin m,
        x ∉ (p.toColoredPartitionAt m).blk ⟨r₁, List.mem_range.mp (List.mem_filter.mp h1).1⟩ →
        x ∉ (p.toColoredPartitionAt m).blk ⟨r₂, List.mem_range.mp (List.mem_filter.mp h2).1⟩ →
        π x = x := by
  set G := (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp)
  set r₀ := partFirstRep m p r₁
  obtain ⟨h0, hcol0⟩ := partFirstRep_spec h1
  have hfr2 : partFirstRep m p r₂ = r₀ := (partFirstRep_eq_of_col h1 hcol).symm
  by_cases h01 : r₀ = r₁
  · have hfr2' : partFirstRep m p r₂ = r₁ := h01 ▸ hfr2
    refine ⟨_, mem_partStabGens_exch_first hp h1 h2 hfr2' hne,
      (exchBlocksFinPerm_smul_blk_aux hp h1 h2 hne hcol).1,
      fun x hx1 hx2 => exchBlocksFinPerm_fix hp h1 h2 hne hcol hx1 hx2⟩
  · by_cases h02 : r₀ = r₂
    · have hne' : r₂ ≠ r₁ := Ne.symm hne
      have hfr1' : partFirstRep m p r₁ = r₂ := h02
      refine ⟨_, G.inv_mem (mem_partStabGens_exch_first hp h2 h1 hfr1' hne'), ?_,
        fun x hx1 hx2 => ?_⟩
      · rw [inv_smul_eq_iff]
        exact (exchBlocksFinPerm_smul_blk_aux hp h2 h1 hne' hcol.symm).1.symm
      · exact Equiv.Perm.inv_eq_iff_eq.mpr
          (exchBlocksFinPerm_fix hp h2 h1 hne' hcol.symm hx2 hx1).symm
    · have hm1 := mem_partStabGens_exch_first hp h0 h1 rfl h01
      have hm2 := mem_partStabGens_exch_first hp h0 h2 hfr2 h02
      obtain ⟨hB1, _⟩ := exchBlocksFinPerm_smul_blk_aux hp h0 h1 h01 hcol0
      obtain ⟨hB2, hB2'⟩ := exchBlocksFinPerm_smul_blk_aux hp h0 h2 h02 (hcol0.trans hcol)
      have hdisj (a b : ℕ) (ha : a ∈ partReps m p) (hb : b ∈ partReps m p) (hab : a ≠ b) :
          Disjoint ((p.toColoredPartitionAt m).blk ⟨a, List.mem_range.mp (List.mem_filter.mp ha).1⟩)
            ((p.toColoredPartitionAt m).blk ⟨b, List.mem_range.mp (List.mem_filter.mp hb).1⟩) :=
        Finset.disjoint_left.mpr fun z hza hzb =>
          hab (partReps_blk_inj ha hb ((hp.blk_eq _ (mem_univ _) z hza).symm.trans
            (hp.blk_eq _ (mem_univ _) z hzb)))
      have hconj := exch_conj_spec (hdisj r₀ r₁ h0 h1 h01) (hdisj r₀ r₂ h0 h2 h02)
        (hdisj r₁ r₂ h1 h2 hne) hB1 hB2 hB2'
        (fun x hx0 hx1 => exchBlocksFinPerm_fix hp h0 h1 h01 hcol0 hx0 hx1)
        (fun x hx0 hx2 => exchBlocksFinPerm_fix hp h0 h2 h02 (hcol0.trans hcol) hx0 hx2)
      exact ⟨_, G.mul_mem (G.mul_mem hm2 (G.inv_mem hm1)) (G.inv_mem hm2), hconj⟩

/-- Every block-preserving permutation lies in the subgroup generated by within-block swaps. -/
theorem mem_closure_within_of_fix_blks {m t : ℕ} {P : ColoredPartition (Fin m) ℕ}
    (hp : IsColoredPartition univ t P) {G : Subgroup (Equiv.Perm (Fin m))}
    (hsw : ∀ x y : Fin m, y ∈ P.blk x → Equiv.swap x y ∈ G) :
    ∀ n (σ : Equiv.Perm (Fin m)), (Equiv.Perm.supportFinset σ).card = n →
      (∀ x : Fin m, σ x ∈ P.blk x) → σ ∈ G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hn hfix
    by_cases h1 : σ = 1
    · exact h1 ▸ G.one_mem
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra h
      push Not at h
      exact h1 (Equiv.ext h)
    have hτ : ∀ x : Fin m, (Equiv.swap a (σ a) * σ) x ∈ P.blk x := fun x => by
      rw [Equiv.Perm.mul_apply]
      by_cases hxa : σ x = a
      · rw [hxa, Equiv.swap_apply_left]
        have hx : x ∈ P.blk a := by
          rw [hp.blk_eq x (mem_univ _) a (hxa ▸ hfix x)]
          exact hp.mem_blk x (mem_univ x)
        rw [hp.blk_eq a (mem_univ _) x hx]
        exact hfix a
      · by_cases hxsa : σ x = σ a
        · rw [hxsa, Equiv.swap_apply_right, σ.injective hxsa]
          exact hp.mem_blk a (mem_univ a)
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxsa]
          exact hfix x
    have hsub := ih _ (hn ▸ Equiv.Perm.card_supportFinset_swap_mul ha) _ rfl hτ
    have hrew : σ = Equiv.swap a (σ a) * (Equiv.swap a (σ a) * σ) := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hrew]
    exact G.mul_mem (hsw a (σ a) (hfix a)) hsub

/-- Correcting `τ` by a block-exchange `π` sending `P.blk x` onto `P.blk (τ x)` (and fixing all
other blocks pointwise) strictly shrinks the set of points moved outside their block. -/
theorem moved_erase_step {m t : ℕ} {P : ColoredPartition (Fin m) ℕ}
    (hp : IsColoredPartition univ t P) {τ π : Equiv.Perm (Fin m)} (hτ : τ • P = P)
    {x : Fin m} (hxm : τ x ∉ P.blk x) (hπB : π • P.blk x = P.blk (τ x))
    (hπfix : ∀ z : Fin m, z ∉ P.blk x → z ∉ P.blk (τ x) → π z = z) :
    (univ.filter fun z => (π⁻¹ * τ) z ∉ P.blk z) ⊆
      (univ.filter fun z => τ z ∉ P.blk z).erase x := by
  intro z hz
  have hzm : (π⁻¹ * τ) z ∉ P.blk z := (mem_filter.mp hz).2
  have hzx : z ≠ x := by
    rintro rfl
    apply hzm
    rw [Equiv.Perm.mul_apply]
    have h1 : π⁻¹ (τ z) ∈ π⁻¹ • P.blk (τ z) := smul_mem_smul_finset (hp.mem_blk (τ z) (mem_univ _))
    rwa [inv_smul_eq_iff.mpr hπB.symm] at h1
  refine mem_erase.mpr ⟨hzx, mem_filter.mpr ⟨mem_univ z, fun hzb => hzm ?_⟩⟩
  have hne1 : τ z ∉ P.blk x := fun h => by
    have hzx_b : P.blk z = P.blk x :=
      (hp.blk_eq z (mem_univ _) (τ z) hzb).symm.trans (hp.blk_eq x (mem_univ _) (τ z) h)
    have hτb : P.blk (τ z) = P.blk (τ x) :=
      (((smul_coloredPartition_eq_iff τ P P).mp hτ z).2.trans (by rw [hzx_b])).trans
        ((smul_coloredPartition_eq_iff τ P P).mp hτ x).2.symm
    exact hxm ((hp.blk_eq x (mem_univ _) (τ z) h).symm.trans hτb ▸ hp.mem_blk (τ x) (mem_univ _))
  have hne2 : τ z ∉ P.blk (τ x) := fun h => by
    have hzx_b : P.blk z = P.blk (τ x) :=
      (hp.blk_eq z (mem_univ _) (τ z) hzb).symm.trans (hp.blk_eq (τ x) (mem_univ _) (τ z) h)
    have heq : τ • P.blk x = τ • P.blk z := by
      rw [← ((smul_coloredPartition_eq_iff τ P P).mp hτ x).2,
        ← ((smul_coloredPartition_eq_iff τ P P).mp hτ z).2,
        hp.blk_eq z (mem_univ _) (τ z) hzb, hzx_b]
    exact hxm (smul_left_cancel τ heq ▸ hzx_b ▸ hp.mem_blk (τ x) (mem_univ _))
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.mpr (hπfix (τ z) hne1 hne2).symm]
  exact hzb

/-- **Exact stabilizer of a colored partition**: under `IsColoredPartition univ t`,
`(partStabGens m p).toSubgroupAt` equals
`MulAction.stabilizer (Equiv.Perm (Fin m)) (p.toColoredPartitionAt m)`. -/
theorem partStabGens_toSubgroup_eq_stabilizer {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m)) :
    (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp) =
      MulAction.stabilizer (Equiv.Perm (Fin m)) (p.toColoredPartitionAt m) := by
  set P := p.toColoredPartitionAt m
  set G := (partStabGens m p).toSubgroupAt (partStabGens_deg m p) (partStabGens_valid hp)
  have hle : G ≤ MulAction.stabilizer (Equiv.Perm (Fin m)) P := partStabGens_le_stabilizer hp
  refine le_antisymm hle fun σ hσ => ?_
  have hσ' : σ • P = P := MulAction.mem_stabilizer_iff.mp hσ
  suffices ∀ n (τ : Equiv.Perm (Fin m)), τ • P = P →
      (univ.filter fun x => τ x ∉ P.blk x).card ≤ n → τ ∈ G from this _ σ hσ' le_rfl
  intro n
  induction n with
  | zero =>
    intro τ _ h0
    refine mem_closure_within_of_fix_blks hp (fun x y hy => mem_partStabGens_swap hp hy) _ τ rfl
      fun x => by
        by_contra h
        exact Finset.notMem_empty x
          (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0) ▸ mem_filter.mpr ⟨mem_univ x, h⟩)
  | succ n ih =>
    intro τ hτ hle_n
    by_cases hemp : (univ.filter fun x => τ x ∉ P.blk x) = ∅
    · exact ih τ hτ (by simp [hemp])
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    have hxm : τ x ∉ P.blk x := (mem_filter.mp hx).2
    obtain ⟨r₁, hr₁, hr₁', hblk₁⟩ := partReps_cover hp x
    obtain ⟨r₂, hr₂, hr₂', hblk₂⟩ := partReps_cover hp (τ x)
    have hne : r₁ ≠ r₂ := fun h => hxm <| by
      have := hblk₁.symm.trans (by subst h; exact hblk₂)
      rw [this]
      exact hp.mem_blk (τ x) (mem_univ _)
    have hcol : p.colors.getD r₁ 0 = p.colors.getD r₂ 0 :=
      (hp.col_eq ⟨r₁, hr₁'⟩ (mem_univ _) x (hblk₁ ▸ hp.mem_blk x (mem_univ x))).symm.trans
        (((smul_coloredPartition_eq_iff τ P P).mp hτ x).1.symm.trans
          (hp.col_eq ⟨r₂, hr₂'⟩ (mem_univ _) (τ x) (hblk₂ ▸ hp.mem_blk (τ x) (mem_univ _))))
    obtain ⟨π, hπG, hπB, hπfix⟩ := mem_partStabGens_exch hp hr₁ hr₂ hne hcol
    have hτ' : (π⁻¹ * τ) • P = P := by
      rw [mul_smul, hτ, inv_smul_eq_iff]
      exact (MulAction.mem_stabilizer_iff.mp (hle hπG)).symm
    have hsub := moved_erase_step hp hτ hxm (hblk₁ ▸ hblk₂ ▸ hπB)
      (fun z h1 h2 => hπfix z (hblk₁.symm ▸ h1) (hblk₂.symm ▸ h2))
    have hcard : (univ.filter fun z => (π⁻¹ * τ) z ∉ P.blk z).card ≤ n :=
      Nat.le_of_lt_succ
        ((Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hx).trans_le hle_n))
    rw [show τ = π * (π⁻¹ * τ) by simp]
    exact G.mul_mem hπG (ih (π⁻¹ * τ) hτ' hcard)

private theorem flatMap_partBlkList_cover {m t : ℕ} {p : SoJPartData}
    (hp : IsColoredPartition univ t (p.toColoredPartitionAt m))
    {ks : List (List ℕ)} (hperm : (ks.map fun k => k.getD 2 0).Perm (partReps m p)) :
    let L := ks.flatMap fun k => partBlkList m p (k.getD 2 0)
    L.Nodup ∧ (∀ x ∈ L, x < m) ∧ (∀ x < m, x ∈ L) := by
  have hnd_r : (ks.map fun k => k.getD 2 0).Nodup :=
    hperm.nodup_iff.mpr (List.nodup_range.filter _)
  have hmem_r : ∀ k ∈ ks, k.getD 2 0 ∈ partReps m p := fun k hk =>
    hperm.subset (List.mem_map.mpr ⟨k, hk, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => partBlkList_nodup m p _, ?_⟩
    have hpair : ks.Pairwise fun k₁ k₂ => k₁.getD 2 0 ≠ k₂.getD 2 0 := List.pairwise_map.mp hnd_r
    exact hpair.imp_of_mem fun {k₁ k₂} hk1 hk2 hne => List.disjoint_left.mpr fun w hw1 hw2 =>
      partBlkList_disj_of_ne hp (hmem_r k₁ hk1) (hmem_r k₂ hk2) hne hw1 hw2
  · intro x hx
    obtain ⟨k, _, hxk⟩ := List.mem_flatMap.mp hx
    exact (mem_partBlkList.mp hxk).1
  · intro x hx
    obtain ⟨r, hr, hr', hblk⟩ := partReps_cover hp ⟨x, hx⟩
    obtain ⟨k, hk, hkr⟩ := List.mem_map.mp (hperm.symm.subset hr)
    refine List.mem_flatMap.mpr ⟨k, hk, ?_⟩
    rw [hkr]
    exact mem_partBlkList_fin (v := ⟨r, hr'⟩).mpr ⟨hx, hblk ▸ hp.mem_blk ⟨x, hx⟩ (mem_univ _)⟩

private theorem flatMap_partBlkList_length_eq {m : ℕ} {p q : SoJPartData}
    {ks₁ ks₂ : List (List ℕ)} (hklen : ks₁.length = ks₂.length)
    (hblk_len : ∀ i (hi : i < ks₁.length),
      (partBlkList m p (ks₁[i].getD 2 0)).length =
        (partBlkList m q ((ks₂[i]'(by omega)).getD 2 0)).length) :
    (ks₁.flatMap fun k => partBlkList m p (k.getD 2 0)).length =
      (ks₂.flatMap fun k => partBlkList m q (k.getD 2 0)).length := by
  simp only [List.length_flatMap]
  refine congrArg List.sum (List.ext_getElem (by simp [hklen]) fun j hj _ => ?_)
  simpa only [List.getElem_map] using hblk_len j (by simpa using hj)

private theorem isoPart_flatMap_apply {m t₁ : ℕ} {p q : SoJPartData}
    (hp : IsColoredPartition univ t₁ (p.toColoredPartitionAt m))
    {ks₁ ks₂ : List (List ℕ)}
    (hp1 : (ks₁.map fun k => k.getD 2 0).Perm (partReps m p))
    (hklen : ks₁.length = ks₂.length)
    (hblk_len : ∀ i (hi : i < ks₁.length),
      (partBlkList m p (ks₁[i].getD 2 0)).length =
        (partBlkList m q ((ks₂[i]'(by omega)).getD 2 0)).length)
    {i : ℕ} (hi : i < ks₁.length) {x : ℕ}
    (hx : x ∈ partBlkList m p (ks₁[i].getD 2 0)) :
    (permFromLists m (ks₁.flatMap fun k => partBlkList m p (k.getD 2 0))
      (ks₂.flatMap fun k => partBlkList m q (k.getD 2 0))).applyNat x ∈
      partBlkList m q ((ks₂[i]'(by omega)).getD 2 0) := by
  obtain ⟨hsnd, hslt, _⟩ := flatMap_partBlkList_cover hp hp1
  have hflen := flatMap_partBlkList_length_eq hklen hblk_len
  have h1 : ((ks₁.map fun k : List ℕ => partBlkList m p (k.getD 2 0)).flatten ++ []).Nodup := by
    rw [List.append_nil, ← List.flatMap_def]
    exact hsnd
  have h2 : ((ks₁.map fun k : List ℕ => partBlkList m p (k.getD 2 0)).flatten ++ []).length =
      ((ks₂.map fun k : List ℕ => partBlkList m q (k.getD 2 0)).flatten ++ []).length := by
    rw [List.append_nil, List.append_nil, ← List.flatMap_def, ← List.flatMap_def]
    exact hflen
  have h3 : ∀ y ∈ (ks₁.map fun k : List ℕ => partBlkList m p (k.getD 2 0)).flatten ++ [],
      y < m := by
    rw [List.append_nil, ← List.flatMap_def]
    exact hslt
  have hm := permFromLists_flatten_mem (m := m)
    (srcB := ks₁.map fun k : List ℕ => partBlkList m p (k.getD 2 0))
    (dstB := ks₂.map fun k : List ℕ => partBlkList m q (k.getD 2 0)) (sr := []) (dr := [])
    (by simp only [List.length_map, hklen])
    (fun j hj => by
      have hj' : j < ks₁.length := by simpa only [List.length_map] using hj
      simp only [List.getElem_map]
      exact hblk_len j hj')
    h1 h2 h3 (i := i) (by simp only [List.length_map, hi]) (x := x)
    (by
      simp only [List.getElem_map]
      exact hx)
  simp only [List.append_nil, ← List.flatMap_def, List.getElem_map] at hm
  exact hm

/-- Aligned key lists with matching `(color, blockSize)` profiles yield a valid `FinPerm`
transporting `p.toColoredPartitionAt m` onto `q.toColoredPartitionAt m`. -/
theorem isoPart_perm_of_keys {m t₁ t₂ : ℕ} {p q : SoJPartData}
    (hp : IsColoredPartition univ t₁ (p.toColoredPartitionAt m))
    (hq : IsColoredPartition univ t₂ (q.toColoredPartitionAt m))
    {ks₁ ks₂ : List (List ℕ)}
    (hp1 : (ks₁.map fun k => k.getD 2 0).Perm (partReps m p))
    (hp2 : (ks₂.map fun k => k.getD 2 0).Perm (partReps m q))
    (hklen : ks₁.length = ks₂.length)
    (hblk_eq : ∀ i (hi : i < ks₁.length),
      p.colors.getD (ks₁[i].getD 2 0) 0 = q.colors.getD ((ks₂[i]'(by omega)).getD 2 0) 0 ∧
      (partBlkList m p (ks₁[i].getD 2 0)).length =
        (partBlkList m q ((ks₂[i]'(by omega)).getD 2 0)).length)
    {g : FinPerm}
    (hg_eq : g = permFromLists m (ks₁.flatMap fun k => partBlkList m p (k.getD 2 0))
      (ks₂.flatMap fun k => partBlkList m q (k.getD 2 0))) :
    ∃ (hdeg : g.deg = m) (hg : g.Valid),
      g.toPermAt hdeg hg • p.toColoredPartitionAt m = q.toColoredPartitionAt m := by
  obtain ⟨_, _, hscov⟩ := flatMap_partBlkList_cover hp hp1
  obtain ⟨hdnd, hdlt, hdcov⟩ := flatMap_partBlkList_cover hq hp2
  have hflen := flatMap_partBlkList_length_eq hklen fun i hi => (hblk_eq i hi).2
  have hdeg : g.deg = m := hg_eq ▸ permFromLists_deg m _ _
  have hg : g.Valid := hg_eq ▸
    permFromLists_valid hdnd hflen hdlt fun x hx => ⟨fun _ => hdcov x hx, fun _ => hscov x hx⟩
  refine ⟨hdeg, hg, (smul_coloredPartition_eq_iff _ _ _).mpr fun x => ?_⟩
  obtain ⟨r, hr, hr', hblk⟩ := partReps_cover hp x
  obtain ⟨k, hk, hkr⟩ := List.mem_map.mp (hp1.symm.subset hr)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  have hr2m : (ks₂[i]'(by omega)).getD 2 0 ∈ partReps m q :=
    hp2.subset (List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
  have hr2' : (ks₂[i]'(by omega)).getD 2 0 < m := List.mem_range.mp (List.mem_filter.mp hr2m).1
  have hmap (z : Fin m) (hz : z ∈ (p.toColoredPartitionAt m).blk ⟨r, hr'⟩) :
      g.toPermAt hdeg hg z ∈
        (q.toColoredPartitionAt m).blk ⟨(ks₂[i]'(by omega)).getD 2 0, hr2'⟩ := by
    have ha := isoPart_flatMap_apply hp hp1 hklen (fun j hj => (hblk_eq j hj).2) hi
      (by rw [hkr]; exact mem_partBlkList_fin (v := ⟨r, hr'⟩).mpr ⟨z.isLt, hz⟩)
    rw [← hg_eq, ← FinPerm.toPermAt_apply g hdeg hg z] at ha
    exact (mem_partBlkList_fin (v := ⟨_, hr2'⟩).mp ha).2
  have hπx := hmap x (hblk ▸ hp.mem_blk x (mem_univ x))
  refine ⟨?_, ?_⟩
  · rw [hq.col_eq _ (mem_univ _) _ hπx,
      hp.col_eq ⟨r, hr'⟩ (mem_univ _) x (hblk ▸ hp.mem_blk x (mem_univ x))]
    exact (hkr ▸ (hblk_eq i hi).1).symm
  · rw [hq.blk_eq _ (mem_univ _) _ hπx, ← hblk]
    symm
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by
      rw [card_smul_finset, ← length_partBlkList_eq_card ⟨r, hr'⟩,
        ← length_partBlkList_eq_card ⟨_, hr2'⟩]
      dsimp only
      rw [← hkr]
      exact (hblk_eq i hi).2.symm.le)
    obtain ⟨z, hz, rfl⟩ := mem_smul_finset.mp hy
    exact hmap z hz

/-- Soundness of `isoPart`: whenever `isoPart m p q = some g`, `g` is a valid permutation of degree
`m` carrying `p.toColoredPartitionAt m` onto `q.toColoredPartitionAt m`. -/
theorem isoPart_some {m t₁ t₂ : ℕ} {p q : SoJPartData}
    (hp : IsColoredPartition univ t₁ (p.toColoredPartitionAt m))
    (hq : IsColoredPartition univ t₂ (q.toColoredPartitionAt m))
    {g : FinPerm} (hiso : isoPart m p q = some g) :
    ∃ (hdeg : g.deg = m) (hg : g.Valid),
      g.toPermAt hdeg hg • p.toColoredPartitionAt m = q.toColoredPartitionAt m := by
  dsimp only [isoPart] at hiso
  let raw₁ := (partReps m p).map fun r => [p.colors.getD r 0, (partBlkList m p r).length, r]
  let raw₂ := (partReps m q).map fun r => [q.colors.getD r 0, (partBlkList m q r).length, r]
  split_ifs at hiso with hkeys
  have hkEq : (sortListNatList raw₁).map (·.take 2) = (sortListNatList raw₂).map (·.take 2) :=
    of_decide_eq_true hkeys
  cases hiso
  have hp1 : ((sortListNatList raw₁).map fun k => k.getD 2 0).Perm (partReps m p) := by
    have h := (sortListNatList_perm raw₁).map (fun k : List ℕ => k.getD 2 0)
    simpa [raw₁, List.map_map, Function.comp_def] using h
  have hp2 : ((sortListNatList raw₂).map fun k => k.getD 2 0).Perm (partReps m q) := by
    have h := (sortListNatList_perm raw₂).map (fun k : List ℕ => k.getD 2 0)
    simpa [raw₂, List.map_map, Function.comp_def] using h
  have hklen : (sortListNatList raw₁).length = (sortListNatList raw₂).length := by
    have := congrArg List.length hkEq
    simpa using this
  have hblk_eq : ∀ i (hi : i < (sortListNatList raw₁).length),
      p.colors.getD ((sortListNatList raw₁)[i].getD 2 0) 0 =
        q.colors.getD (((sortListNatList raw₂)[i]'(by omega)).getD 2 0) 0 ∧
      (partBlkList m p ((sortListNatList raw₁)[i].getD 2 0)).length =
        (partBlkList m q (((sortListNatList raw₂)[i]'(by omega)).getD 2 0)).length := fun i hi => by
    obtain ⟨r₁, _, hr1⟩ :=
      List.mem_map.mp ((sortListNatList_perm raw₁).subset (List.getElem_mem hi))
    have hi₂ : i < (sortListNatList raw₂).length := by omega
    obtain ⟨r₂, _, hr2⟩ :=
      List.mem_map.mp ((sortListNatList_perm raw₂).subset (List.getElem_mem hi₂))
    have hti := congrArg (fun l => l[i]?) hkEq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i < (sortListNatList raw₂).length),
      Option.map_some, Option.some.injEq] at hti
    rw [← hr1, ← hr2] at hti ⊢
    simpa using hti
  exact isoPart_perm_of_keys hp hq hp1 hp2 hklen hblk_eq rfl

/-- Any isomorphism between colored partitions permutes their `(color, blockSize)` key lists. -/
theorem isoPart_keyPerm_of_smul {m t₁ t₂ : ℕ} {p q : SoJPartData}
    (hp : IsColoredPartition univ t₁ (p.toColoredPartitionAt m))
    (hq : IsColoredPartition univ t₂ (q.toColoredPartitionAt m))
    {σ : Equiv.Perm (Fin m)}
    (hσ : σ • p.toColoredPartitionAt m = q.toColoredPartitionAt m) :
    ((partReps m p).map fun r => [p.colors.getD r 0, (partBlkList m p r).length]).Perm
      ((partReps m q).map fun r => [q.colors.getD r 0, (partBlkList m q r).length]) := by
  have hbij : ∀ r (hr : r ∈ partReps m p), ∃ r' ∈ partReps m q,
      ∃ hr' : r' < m, (q.toColoredPartitionAt m).blk ⟨r', hr'⟩ =
        σ • (p.toColoredPartitionAt m).blk ⟨r, List.mem_range.mp (List.mem_filter.mp hr).1⟩ ∧
      q.colors.getD r' 0 = p.colors.getD r 0 ∧
      (partBlkList m q r').length = (partBlkList m p r).length := by
    intro r hr
    have hr' := List.mem_range.mp (List.mem_filter.mp hr).1
    obtain ⟨r₂, hr₂, hr₂', hblk₂⟩ := partReps_cover hq (σ ⟨r, hr'⟩)
    have hsm := (smul_coloredPartition_eq_iff σ _ _).mp hσ ⟨r, hr'⟩
    refine ⟨r₂, hr₂, hr₂', hblk₂.trans hsm.2, ?_, ?_⟩
    · exact (hq.col_eq ⟨r₂, hr₂'⟩ (mem_univ _) (σ ⟨r, hr'⟩)
        (hblk₂ ▸ hq.mem_blk _ (mem_univ _))).symm.trans hsm.1
    · rw [length_partBlkList_eq_card ⟨r₂, hr₂'⟩, length_partBlkList_eq_card ⟨r, hr'⟩,
        hblk₂, hsm.2, card_smul_finset]
  classical
  let f (r : ℕ) : ℕ := if h : r ∈ partReps m p then (hbij r h).choose else 0
  have hf_mem (r : ℕ) (hr : r ∈ partReps m p) : f r ∈ partReps m q := by
    simp only [f, hr, ↓reduceDIte]
    exact (hbij r hr).choose_spec.1
  have hf_blk (r : ℕ) (hr : r ∈ partReps m p) :
      (q.toColoredPartitionAt m).blk ⟨f r, List.mem_range.mp (List.mem_filter.mp (hf_mem r hr)).1⟩ =
        σ • (p.toColoredPartitionAt m).blk ⟨r, List.mem_range.mp (List.mem_filter.mp hr).1⟩ := by
    simpa only [f, hr, ↓reduceDIte] using (hbij r hr).choose_spec.2.choose_spec.1
  have hf_inj : ∀ r₁ ∈ partReps m p, ∀ r₂ ∈ partReps m p, f r₁ = f r₂ → r₁ = r₂ := by
    intro r₁ h1 r₂ h2 heq
    have hst : σ • (p.toColoredPartitionAt m).blk
          ⟨r₁, List.mem_range.mp (List.mem_filter.mp h1).1⟩ =
        σ • (p.toColoredPartitionAt m).blk
          ⟨r₂, List.mem_range.mp (List.mem_filter.mp h2).1⟩ := by
      rw [← hf_blk r₁ h1, ← hf_blk r₂ h2]
      simp [heq]
    exact partReps_blk_inj h1 h2 (smul_left_cancel σ hst)
  have hf_surj : ∀ r₂ ∈ partReps m q, ∃ r₁ ∈ partReps m p, f r₁ = r₂ := by
    intro r₂ hr₂
    have hr₂' := List.mem_range.mp (List.mem_filter.mp hr₂).1
    obtain ⟨r₁, hr₁, hr₁', hblk₁⟩ := partReps_cover hp (σ⁻¹ ⟨r₂, hr₂'⟩)
    refine ⟨r₁, hr₁, partReps_blk_inj (hf_mem r₁ hr₁) hr₂ ?_⟩
    rw [hf_blk r₁ hr₁, hblk₁]
    have := ((smul_coloredPartition_eq_iff σ _ _).mp hσ (σ⁻¹ ⟨r₂, hr₂'⟩)).2
    simpa using this.symm
  have hpr : ((partReps m p).map f).Perm (partReps m q) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).map_on hf_inj)
      (List.nodup_range.filter _)).mpr fun r₂ =>
        ⟨fun h => let ⟨r₁, h1, e⟩ := List.mem_map.mp h; e ▸ hf_mem r₁ h1,
         fun h => let ⟨r₁, h1, e⟩ := hf_surj r₂ h; List.mem_map.mpr ⟨r₁, h1, e⟩⟩
  have hmap : ((partReps m p).map f).map
        (fun r => [q.colors.getD r 0, (partBlkList m q r).length]) =
      (partReps m p).map fun r => [p.colors.getD r 0, (partBlkList m p r).length] := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have hs := (hbij r hr).choose_spec.2.choose_spec
    simp only [Function.comp_apply, f, hr, ↓reduceDIte, hs.2.1, hs.2.2]
  exact hmap ▸ hpr.map _

/-- Completeness of `isoPart`: whenever `isoPart m p q = none`, no permutation carries
`p.toColoredPartitionAt m` onto `q.toColoredPartitionAt m`. -/
theorem isoPart_none {m t₁ t₂ : ℕ} {p q : SoJPartData}
    (hp : IsColoredPartition univ t₁ (p.toColoredPartitionAt m))
    (hq : IsColoredPartition univ t₂ (q.toColoredPartitionAt m))
    (hnone : isoPart m p q = none) (σ : Equiv.Perm (Fin m)) :
    σ • p.toColoredPartitionAt m ≠ q.toColoredPartitionAt m := by
  intro hσ
  dsimp only [isoPart] at hnone
  let raw₁ := (partReps m p).map fun r => [p.colors.getD r 0, (partBlkList m p r).length, r]
  let raw₂ := (partReps m q).map fun r => [q.colors.getD r 0, (partBlkList m q r).length, r]
  split_ifs at hnone with hkeys
  have hne : (sortListNatList raw₁).map (·.take 2) ≠ (sortListNatList raw₂).map (·.take 2) :=
    decide_eq_false_iff_not.mp (Bool.eq_false_iff.mpr hkeys)
  have hpm (r : SoJPartData) :
      ((sortListNatList ((partReps m r).map fun u =>
          [r.colors.getD u 0, (partBlkList m r u).length, u])).map (·.take 2)).Perm
        ((partReps m r).map fun u => [r.colors.getD u 0, (partBlkList m r u).length]) := by
    have h := (sortListNatList_perm ((partReps m r).map fun u =>
      [r.colors.getD u 0, (partBlkList m r u).length, u])).map (·.take 2)
    simpa [List.map_map, Function.comp_def] using h
  exact hne (((hpm p).trans ((isoPart_keyPerm_of_smul hp hq hσ).trans (hpm q).symm)).eq_of_pairwise'
    (pairwise_map_take2_sortListNatList raw₁) (pairwise_map_take2_sortListNatList raw₂))

/-! ### 4. Polynomial-time certificates for colored-partition alignment -/

/-- `partBlkList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_partBlkList {γ : Type} {encIn : γ ↪ List Bool}
    {m v : γ → ℕ} {p : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encSoJPartData)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => partBlkList (m x) (p x) (v x)) encIn (encList encUnary) := by
  polytime [partBlkList]

/-- `partReps` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_partReps {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {p : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encSoJPartData) :
    ComputableInPolyTime (fun x => partReps (m x) (p x)) encIn (encList encUnary) := by
  polytime [partReps]

/-- `partFirstRep` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_partFirstRep {γ : Type} {encIn : γ ↪ List Bool}
    {m r : γ → ℕ} {p : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encSoJPartData)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => partFirstRep (m x) (p x) (r x)) encIn encUnary := by
  polytime [partFirstRep]

/-- `partStabGens` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_partStabGens {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {p : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encSoJPartData) :
    ComputableInPolyTime (fun x => partStabGens (m x) (p x)) encIn encPermGroupGen := by
  polytime [partStabGens]

/-- `isoPart` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isoPart {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {p q : γ → SoJPartData}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hp : ComputableInPolyTime p encIn encSoJPartData)
    (hq : ComputableInPolyTime q encIn encSoJPartData) :
    ComputableInPolyTime (fun x => isoPart (m x) (p x) (q x)) encIn encOptionFinPerm := by
  polytime [isoPart]

end Cslib.Algorithms.GraphIsomorphism.Babai.SoJ
