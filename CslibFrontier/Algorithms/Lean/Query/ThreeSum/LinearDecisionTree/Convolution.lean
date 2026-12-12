/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.ThreeSum
public import CslibFrontier.Algorithms.ThreeSum.Convolution
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Bounds
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.SortSearch
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Staircase
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic 4-Linear Decision Trees for Real and Integer Convolution-3SUM

This module constructs deterministic 4-linear decision trees solving 3-array and one-array
Real and unrestricted-integer Convolution-3SUM in at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))`
ternary 4-linear queries ([GronlundPettie2018]).

## Main definitions

* `Cslib.Query.ThreeSum.HasThreeArrayConvolution`, `Cslib.Query.ThreeSum.HasRealConvolution`:
  three-array and one-array Convolution-3SUM predicates on `Fin n → G`.
* `Cslib.Query.ThreeSum.realThreeArrayConv3Sum4Linear`: deterministic 4-linear decision tree for
  3-array Real Convolution-3SUM on `concat3 A B C`.
* `Cslib.Query.ThreeSum.realConv3Sum4Linear`: deterministic 4-linear decision tree for one-array
  Real and integer Convolution-3SUM.

## Main results

* `Cslib.Query.ThreeSum.convolution_iff_hasRealConvolution`: equivalence between
  `Cslib.Algorithms.ThreeSum.Convolution` on `ℕ → ℤ` and `HasRealConvolution` on `Fin n → ℝ`.
* `Cslib.Query.ThreeSum.eval_realThreeArrayConv3Sum4Linear`,
  `Cslib.Query.ThreeSum.countQueries_realThreeArrayConv3Sum4Linear_le`: correctness and
  `≤ 20 n^{3/2} √(log₂ (n + 2))` query bound for 3-array Convolution-3SUM.
* `Cslib.Query.ThreeSum.eval_realConv3Sum4Linear`,
  `Cslib.Query.ThreeSum.eval_realConv3Sum4Linear_int`,
  `Cslib.Query.ThreeSum.countQueries_realConv3Sum4Linear_le`: correctness and
  `≤ 20 n^{3/2} √(log₂ (n + 2))` query bound for one-array Real and integer Convolution-3SUM.

## Implementation notes

On any fixed anti-diagonal `i + j = k`, two pairs `(i₁, j₁)` and `(i₂, j₂)` cannot satisfy
`i₁ ≤ i₂ ∧ j₁ ≤ j₂` unless they are equal, so `blockSumCmp` sorts every block anti-diagonal
`antiDiagPairs n s p q k` without sorting `U` or `V` first (`blockSumCmp_respects_antiDiag`).
Each target `k` intersects at most `2 * g - 1` block pairs `(p, t - p)` and `(p, t - 1 - p)`
with `t = k / s`, each searched in at most `⌊log₂ s⌋ + 1` queries.

## References

* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018].
-/

public section

namespace Cslib.Query.ThreeSum

section Predicates

/-- Three-array Convolution-3SUM predicate: there exist `i, j : Fin n` with `i + j < n` and
`A i + B j = C (i + j)`. -/
@[expose] def HasThreeArrayConvolution {n : ℕ} {G : Type*} [AddCommMonoid G]
    (A B C : Fin n → G) : Prop :=
  ∃ i j : Fin n, ∃ h : i.val + j.val < n, A i + B j = C ⟨i.val + j.val, h⟩

/-- One-array Convolution-3SUM predicate on `Fin n → G`. -/
@[expose] def HasRealConvolution {n : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin n → G) : Prop :=
  HasThreeArrayConvolution x x x

/-- Equivalence between `Cslib.Algorithms.ThreeSum.Convolution` on `ℕ → ℤ` and
`HasRealConvolution` on `Fin n → ℝ`. -/
theorem convolution_iff_hasRealConvolution (n : ℕ) (x : ℕ → ℤ) :
    Cslib.Algorithms.ThreeSum.Convolution n x ↔
      HasRealConvolution (fun i : Fin n => (x i.val : ℝ)) := by
  unfold Cslib.Algorithms.ThreeSum.Convolution HasRealConvolution HasThreeArrayConvolution
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, ?_⟩
    have h := congrArg (Int.cast (R := ℝ)) hsum
    simpa only [Int.cast_add] using h
  · rintro ⟨i, j, hij, hsum⟩
    refine ⟨i.val, j.val, hij, ?_⟩
    refine Int.cast_injective (α := ℝ) ?_
    simpa only [Int.cast_add] using hsum

end Predicates

section ConvEngine

/-- Anti-diagonal index pairs in block `(p, q)` summing to `k`. -/
private def antiDiagPairs (n s : ℕ) {g : ℕ} (p q : Fin g) (k : ℕ) : List (BlockPair n) :=
  (blockPairList n s p q).filter fun pr => decide (pr.leftIdx.val + pr.rightIdx.val = k)

private lemma mem_antiDiagPairs {n g s : ℕ} {p q : Fin g} {k : ℕ} {pr : BlockPair n} :
    pr ∈ antiDiagPairs n s p q k ↔
      pr ∈ blockPairList n s p q ∧ pr.leftIdx.val + pr.rightIdx.val = k := by
  simp only [antiDiagPairs, List.mem_filter, decide_eq_true_eq]

private lemma length_antiDiagPairs_le {n g s : ℕ} (p q : Fin g) (k : ℕ) :
    (antiDiagPairs n s p q k).length ≤ s := by
  have hnd : (antiDiagPairs n s p q k).Nodup := List.Nodup.filter _ (nodup_blockPairList p q)
  rw [← List.toFinset_card_of_nodup hnd]
  have hinj : Set.InjOn (fun pr : BlockPair n => pr.leftIdx.val)
      (antiDiagPairs n s p q k).toFinset := by
    intro a ha b hb heq
    have ha' := mem_antiDiagPairs.mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
    have hb' := mem_antiDiagPairs.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hb))
    cases a with
    | mk aL aR =>
      cases b with
      | mk bL bR =>
        dsimp only at heq ha' hb'
        rw [Fin.ext heq, Fin.ext (by omega : aR.val = bR.val)]
  have hsub : ((antiDiagPairs n s p q k).toFinset.image fun pr => pr.leftIdx.val) ⊆
      Finset.Ico (p.val * s) ((p.val + 1) * s) := by
    intro m hm
    obtain ⟨pr, hpr, rfl⟩ := Finset.mem_image.mp hm
    have h1 := mem_blockPairList.mp (mem_antiDiagPairs.mp (List.mem_toFinset.mp hpr)).1
    exact Finset.mem_Ico.mpr h1.1
  have hico : (Finset.Ico (p.val * s) ((p.val + 1) * s)).card ≤ s := by
    rw [Nat.card_Ico, Nat.add_mul, one_mul]
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans hico

/-- On an anti-diagonal `i + j = k`, `blockSumCmp` respects true sums `U i + V j` WITHOUT
requiring `U` or `V` to be sorted. -/
private lemma blockSumCmp_respects_antiDiag {n_vars n g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (hn : 0 < n)
    (U V : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hn U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (p q : Fin g) (k : ℕ) {a b : BlockPair n}
    (ha : a ∈ antiDiagPairs n s p q k) (hb : b ∈ antiDiagPairs n s p q k) :
    (blockSumCmp (decodeDiffEntries g s sortedD) p q a b = true →
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x) ∧
    (blockSumCmp (decodeDiffEntries g s sortedD) p q a b = false →
      (U b.leftIdx).eval x + (V b.rightIdx).eval x ≤
        (U a.leftIdx).eval x + (V a.rightIdx).eval x) := by
  obtain ⟨ha_blk, ha_sum⟩ := mem_antiDiagPairs.mp ha
  obtain ⟨hb_blk, hb_sum⟩ := mem_antiDiagPairs.mp hb
  exact blockSumCmp_respects_of_dom hn U V x sortedD hpw hperm p q ha_blk hb_blk
    (fun hL hR => by rw [Fin.ext (by omega : a.leftIdx.val = b.leftIdx.val),
      Fin.ext (by omega : a.rightIdx.val = b.rightIdx.val)])
    (fun hL hR => by rw [Fin.ext (by omega : b.leftIdx.val = a.leftIdx.val),
      Fin.ext (by omega : b.rightIdx.val = a.rightIdx.val)])

/-- 2-linear pair-sum key for Convolution-3SUM anti-diagonal searches. -/
private def convPairKey {n_vars n : ℕ} (U V : Fin n → LinearQuery n_vars 1) (pr : BlockPair n) :
    LinearQuery n_vars 2 :=
  (U pr.leftIdx).add (V pr.rightIdx)

/-- Offline-sorted anti-diagonal in block `(pF, qF)` for target sum `k`. -/
private def sortedAntiDiag {n g s : ℕ} (sortedEntries : List (DiffEntry g s))
    (pF qF : Fin g) (k : ℕ) : List (BlockPair n) :=
  pureMergeSort (blockSumCmp sortedEntries pF qF) (antiDiagPairs n s pF qF k)

/-- Inner block-pair loop for Convolution-3SUM at fixed target index `k` with `t = k / s`:
tests anti-diagonal `(p, t - p)` and (when `p < t`) `(p, t - 1 - p)` for `p` up to `t`. -/
private def convBlockLoop {n_vars n g : ℕ} (s : ℕ)
    (U V : Fin n → LinearQuery n_vars 1) (target : LinearQuery n_vars 1)
    (sortedEntries : List (DiffEntry g s)) (k t : ℕ) (ht : t < g) (p : ℕ) :
    FreeM (LinearSignQuery n_vars 4) Bool :=
  if hp : p ≤ t then do
    let pF : Fin g := ⟨p, by omega⟩
    let q1 : Fin g := ⟨t - p, by omega⟩
    let f1 ← ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) target.neg
      (sortedAntiDiag sortedEntries pF q1 k)
    if f1 then
      return true
    else if hpt : p < t then do
      let q2 : Fin g := ⟨t - 1 - p, by omega⟩
      let f2 ← ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) target.neg
        (sortedAntiDiag sortedEntries pF q2 k)
      if f2 then return true
      else convBlockLoop s U V target sortedEntries k t ht (p + 1)
    else
      convBlockLoop s U V target sortedEntries k t ht (p + 1)
  else
    pure false
termination_by t + 1 - p
decreasing_by all_goals omega

/-- Outer loop over all target indices `k : Fin n` for Convolution-3SUM. -/
private def convOuterLoop {n_vars n g : ℕ} (s : ℕ) (hg : ∀ k < n, k / s < g)
    (U V W : Fin n → LinearQuery n_vars 1) (sortedEntries : List (DiffEntry g s)) (k : ℕ) :
    FreeM (LinearSignQuery n_vars 4) Bool :=
  if hk : k < n then do
    let found ← convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0
    if found then return true
    else convOuterLoop s hg U V W sortedEntries (k + 1)
  else
    pure false
termination_by n - k
decreasing_by omega

/-- Unified 4-linear Convolution-3SUM decision tree for any triple of 1-linear arrays `U, V, W`
without sorting `U` or `V`. -/
private noncomputable def convSearchCore {n_vars n : ℕ} (hn : 0 < n)
    (U V W : Fin n → LinearQuery n_vars 1) : FreeM (LinearSignQuery n_vars 4) Bool := do
  let s := gpBlockSize n
  have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
  let g := gpGridSize n s
  have hg : ∀ k < n, k / s < g := fun k hk =>
    Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact lt_of_lt_of_le hk
        (by simpa only [g, gpGridSize, Nat.ceilDiv_eq_add_pred_div] using
          Nat.le_ceilDiv_mul (a := n) hs))
  let fD := diffForms g s hn U V
  let sortedD ← fredmanSort fD (realizableLexPerms ℝ fD)
  convOuterLoop s hg U V W (decodeDiffEntries g s sortedD) 0

private lemma div_add_div_eq_or_pred {a b s : ℕ} (hs : 0 < s) :
    a / s + b / s = (a + b) / s ∨ a / s + b / s + 1 = (a + b) / s := by
  have h1 : s * (a / s) + a % s = a := Nat.div_add_mod a s
  have h2 : s * (b / s) + b % s = b := Nat.div_add_mod b s
  have h3 : s * ((a + b) / s) + (a + b) % s = a + b := Nat.div_add_mod (a + b) s
  have hm1 : a % s < s := Nat.mod_lt a hs
  have hm2 : b % s < s := Nat.mod_lt b hs
  have hm3 : (a + b) % s < s := Nat.mod_lt (a + b) hs
  have hpq : s * (a / s + b / s) + (a % s + b % s) = s * ((a + b) / s) + (a + b) % s := by
    rw [mul_add]
    omega
  by_contra hneither
  push Not at hneither
  rcases lt_or_gt_of_ne hneither.1 with hlt1 | hgt1
  · have hmul := Nat.mul_le_mul_left s (by omega : a / s + b / s + 2 ≤ (a + b) / s)
    rw [mul_add, mul_add] at hmul
    omega
  · have hmul := Nat.mul_le_mul_left s (by omega : (a + b) / s + 1 ≤ a / s + b / s)
    rw [mul_add, mul_one] at hmul
    omega

private lemma convDiagSearch_spec {n_vars n g s : ℕ} (hn : 0 < n)
    (U V : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedD : List (Fin (diffEntries g s).length))
    (hD_pw : sortedD.Pairwise (lexLt (diffForms g s hn U V) x))
    (hD_perm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (pF qF : Fin g) (k : ℕ) (w : LinearQuery n_vars 1) :
    ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
        (sortedAntiDiag (decodeDiffEntries g s sortedD) pF qF k)).eval
        (honestLinearOracle x) = true ↔
      ∃ pr ∈ antiDiagPairs n s pF qF k,
        (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
    (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
        (sortedAntiDiag (decodeDiffEntries g s sortedD) pF qF k)).countQueries
        (honestLinearOracle x) ≤ Nat.log 2 s + 1 := by
  set diag := sortedAntiDiag (decodeDiffEntries g s sortedD) pF qF k
  have hsort :
      diag.Pairwise fun a b => (convPairKey U V a).eval x ≤ (convPairKey U V b).eval x := by
    have h1 := pairwise_pureMergeSort_of_strict (fun pr => pr ∈ antiDiagPairs n s pF qF k)
      (fun pr => (U pr.leftIdx).eval x + (V pr.rightIdx).eval x)
      (blockSumCmp (decodeDiffEntries g s sortedD) pF qF)
      (fun a b ha hb ht => (blockSumCmp_respects_antiDiag hn U V x sortedD hD_pw hD_perm
        pF qF k ha hb).1 ht)
      (fun a b ha hb hf => (blockSumCmp_respects_antiDiag hn U V x sortedD hD_pw hD_perm
        pF qF k ha hb).2 hf)
      (antiDiagPairs n s pF qF k) (fun _ ha => ha)
    exact h1.imp fun h => by simpa only [convPairKey, LinearQuery.eval_add] using h
  have hperm_d : diag.Perm (antiDiagPairs n s pF qF k) := pureMergeSort_perm _ _
  have hlen_d : diag.length ≤ s := by
    rw [hperm_d.length_eq]
    exact length_antiDiagPairs_le pF qF k
  refine ⟨?_, ?_⟩
  · rw [eval_ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg diag x hsort]
    constructor
    · rintro ⟨pr, hpr, hsum⟩
      simp only [convPairKey, LinearQuery.eval_add, LinearQuery.eval_neg] at hsum
      exact ⟨pr, hperm_d.subset hpr, by linarith⟩
    · rintro ⟨pr, hpr, hsum⟩
      refine ⟨pr, hperm_d.symm.subset hpr, ?_⟩
      simp only [convPairKey, LinearQuery.eval_add, LinearQuery.eval_neg]
      linarith
  · have hq := countQueries_ternarySearchSorted_le (by decide : 2 + 1 ≤ 4)
      (convPairKey U V) w.neg diag x hsort
    have hlog := Nat.log_mono_right (b := 2) hlen_d
    split_ifs at hq <;> omega

private lemma mem_antiDiagPairs_of_div {n g s k : ℕ} (hs : 1 ≤ s) (pF qF : Fin g)
    {i j : Fin n} (hadd : i.val + j.val = k) (hi : i.val / s = pF.val) (hj : j.val / s = qF.val) :
    BlockPair.mk i j ∈ antiDiagPairs n s pF qF k :=
  mem_antiDiagPairs.mpr ⟨mem_blockPairList.mpr
    ⟨⟨hi ▸ Nat.div_mul_le_self i.val s,
      hi ▸ by rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add hs⟩,
     ⟨hj ▸ Nat.div_mul_le_self j.val s,
      hj ▸ by rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add hs⟩⟩, hadd⟩

private lemma convBlockLoop_spec {n_vars n g s : ℕ} (hs : 1 ≤ s)
    (U V : Fin n → LinearQuery n_vars 1) (w : LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedEntries : List (DiffEntry g s))
    (hdiag_spec : ∀ (pF qF : Fin g) (k : ℕ),
      ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).eval (honestLinearOracle x) = true ↔
        ∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
      (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).countQueries (honestLinearOracle x) ≤
        Nat.log 2 s + 1)
    (k t : ℕ) (ht_def : t = k / s) (ht_lt : t < g) :
    ∀ p ≤ t + 1,
      ((convBlockLoop s U V w sortedEntries k t ht_lt p).eval (honestLinearOracle x) = true ↔
        ∃ i j : Fin n, i.val + j.val = k ∧ p ≤ i.val / s ∧
          (U i).eval x + (V j).eval x = w.eval x) ∧
      (convBlockLoop s U V w sortedEntries k t ht_lt p).countQueries (honestLinearOracle x) ≤
        (if p ≤ t then 2 * (t - p) + 1 else 0) * (Nat.log 2 s + 1) := by
  intro p hp_le
  induction hrem : t + 1 - p generalizing p hp_le with
  | zero =>
    have hgt : ¬ (p ≤ t) := by omega
    unfold convBlockLoop
    simp only [hgt, ↓reduceDIte, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, zero_mul]
    refine ⟨?_, Nat.zero_le _⟩
    simp only [Bool.false_eq_true, false_iff, not_exists]
    rintro i j ⟨hsum, hdiv, _⟩
    have hle_t : i.val / s ≤ t := ht_def ▸ Nat.div_le_div_right (by omega : i.val ≤ k)
    omega
  | succ rem ih =>
    have hp : p ≤ t := by omega
    unfold convBlockLoop
    simp only [hp, ↓reduceDIte, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind]
    set pF : Fin g := ⟨p, by omega⟩
    have hhit : ∀ (qF : Fin g),
        (∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) →
        ∃ i j : Fin n, i.val + j.val = k ∧ p ≤ i.val / s ∧
          (U i).eval x + (V j).eval x = w.eval x := by
      rintro qF ⟨pr, hpr, hsum⟩
      obtain ⟨hblk, hadd⟩ := mem_antiDiagPairs.mp hpr
      obtain ⟨⟨hp1, _⟩, _⟩ := mem_blockPairList.mp hblk
      exact ⟨pr.leftIdx, pr.rightIdx, hadd, (Nat.le_div_iff_mul_le hs).mpr hp1, hsum⟩
    -- First check block pair `(p, t - p)`.
    set q1 : Fin g := ⟨t - p, by omega⟩
    obtain ⟨hd1_ev, hd1_q⟩ := hdiag_spec pF q1 k
    by_cases hf1 : (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
        (sortedAntiDiag sortedEntries pF q1 k)).eval (honestLinearOracle x) = true
    · rw [ite_eq_left hf1]
      simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      refine ⟨hhit q1 (hd1_ev.mp hf1), hd1_q.trans ?_⟩
      simpa only [one_mul] using
        Nat.mul_le_mul_right (Nat.log 2 s + 1) (by omega : 1 ≤ 2 * (t - p) + 1)
    · rw [ite_eq_right hf1]
      by_cases hpt : p < t
      · -- When `p < t`, also check carry block pair `(p, t - 1 - p)` before recursing to `p + 1`.
        simp only [hpt, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
        set q2 : Fin g := ⟨t - 1 - p, by omega⟩
        obtain ⟨hd2_ev, hd2_q⟩ := hdiag_spec pF q2 k
        by_cases hf2 : (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
            (sortedAntiDiag sortedEntries pF q2 k)).eval (honestLinearOracle x) = true
        · rw [ite_eq_left hf2]
          simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
          refine ⟨hhit q2 (hd2_ev.mp hf2), (Nat.add_le_add hd1_q hd2_q).trans ?_⟩
          rw [← two_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        · rw [ite_eq_right hf2]
          obtain ⟨ih_ev, ih_q⟩ := ih (p + 1) (by omega) (by omega)
          have hp1 : p + 1 ≤ t := by omega
          simp only [hp1, ↓reduceIte] at ih_q
          refine ⟨ih_ev.trans ⟨fun ⟨i, j, hadd, hdiv, hsum⟩ => ⟨i, j, hadd, by omega, hsum⟩,
            fun ⟨i, j, hadd, hdiv, hsum⟩ => ?_⟩, ?_⟩
          · by_cases hidiv : i.val / s = p
            · rcases hadd ▸ div_add_div_eq_or_pred (a := i.val) (b := j.val) hs with hq1 | hq2
              · exact absurd (hd1_ev.mpr ⟨BlockPair.mk i j,
                  mem_antiDiagPairs_of_div hs pF q1 hadd hidiv
                    (by dsimp [q1]; omega), hsum⟩) hf1
              · exact absurd (hd2_ev.mpr ⟨BlockPair.mk i j,
                  mem_antiDiagPairs_of_div hs pF q2 hadd hidiv
                    (by dsimp [q2]; omega), hsum⟩) hf2
            · exact ⟨i, j, hadd, by omega, hsum⟩
          · have hmul : 2 * (Nat.log 2 s + 1) + (2 * (t - (p + 1)) + 1) * (Nat.log 2 s + 1) =
                (2 * (t - p) + 1) * (Nat.log 2 s + 1) := by
              rw [← add_mul]
              congr 1
              omega
            exact (Nat.add_le_add hd1_q (Nat.add_le_add hd2_q ih_q)).trans (by omega)
      · -- Final column `p = t`: only `(t, 0)` can contribute.
        simp only [hpt, ↓reduceDIte]
        obtain ⟨ih_ev, ih_q⟩ := ih (p + 1) (by omega) (by omega)
        have hnot_p1 : ¬ (p + 1 ≤ t) := by omega
        simp only [hnot_p1, ↓reduceIte, zero_mul] at ih_q
        refine ⟨ih_ev.trans ⟨fun ⟨i, j, hadd, hdiv, hsum⟩ => ⟨i, j, hadd, by omega, hsum⟩,
          fun ⟨i, j, hadd, hdiv, hsum⟩ => ?_⟩, ?_⟩
        · have hidiv : i.val / s = p := by
            have hle_t : i.val / s ≤ t := ht_def ▸ Nat.div_le_div_right (by omega : i.val ≤ k)
            omega
          have hdiv_sum : i.val / s + j.val / s = t ∨ i.val / s + j.val / s + 1 = t := by
            simpa only [hadd, ← ht_def] using div_add_div_eq_or_pred (a := i.val) (b := j.val) hs
          have hjdiv : j.val / s = q1.val := by
            have hpeqt : p = t := by omega
            change j.val / s = t - p
            rw [hidiv, hpeqt] at hdiv_sum
            rw [hpeqt, Nat.sub_self]
            exact hdiv_sum.elim
              (fun h => Nat.add_left_cancel (h.trans (Nat.add_zero t).symm))
              (fun h => absurd h (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ _))))
          exact absurd (hd1_ev.mpr ⟨BlockPair.mk i j,
            mem_antiDiagPairs_of_div hs pF q1 hadd hidiv hjdiv, hsum⟩) hf1
        · have hcoef : 2 * (t - p) + 1 = 1 := by omega
          have h1 : (2 * (t - p) + 1) * (Nat.log 2 s + 1) = Nat.log 2 s + 1 := by
            rw [hcoef, one_mul]
          exact (Nat.add_le_add hd1_q ih_q).trans (by omega)

private lemma convOuterLoop_spec {n_vars n g s : ℕ} (hs : 1 ≤ s) (hg : ∀ k < n, k / s < g)
    (U V W : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedEntries : List (DiffEntry g s))
    (hdiag_spec : ∀ (pF qF : Fin g) (k : ℕ) (w : LinearQuery n_vars 1),
      ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).eval (honestLinearOracle x) = true ↔
        ∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
      (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).countQueries (honestLinearOracle x) ≤
        Nat.log 2 s + 1) :
    ∀ k ≤ n,
      ((convOuterLoop s hg U V W sortedEntries k).eval (honestLinearOracle x) = true ↔
        ∃ i j : Fin n, ∃ h : i.val + j.val < n, k ≤ i.val + j.val ∧
          (U i).eval x + (V j).eval x = (W ⟨i.val + j.val, h⟩).eval x) ∧
      (convOuterLoop s hg U V W sortedEntries k).countQueries (honestLinearOracle x) ≤
        (n - k) * ((2 * g - 1) * (Nat.log 2 s + 1)) := by
  intro k hkn
  induction hrem : n - k generalizing k hkn with
  | zero =>
    have hk_eq : k = n := by omega
    subst hk_eq
    unfold convOuterLoop
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure, zero_mul]
    refine ⟨?_, Nat.zero_le _⟩
    simp only [Bool.false_eq_true, false_iff, not_exists]
    rintro i j h ⟨hge, _⟩
    omega
  | succ rem ih =>
    have hk : k < n := by omega
    unfold convOuterLoop
    simp only [hk, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
    obtain ⟨hb_ev, hb_q⟩ := convBlockLoop_spec hs U V (W ⟨k, hk⟩) x sortedEntries
      (fun pF qF k' => hdiag_spec pF qF k' (W ⟨k, hk⟩)) k (k / s) rfl (hg k hk) 0 (Nat.zero_le _)
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hb_q
    have hb_q' :
        (convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0).countQueries
          (honestLinearOracle x) ≤ (2 * g - 1) * (Nat.log 2 s + 1) :=
      hb_q.trans (Nat.mul_le_mul_right _ (by have := hg k hk; omega))
    set bProg := convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0
    set stepB := (2 * g - 1) * (Nat.log 2 s + 1)
    by_cases hf : bProg.eval (honestLinearOracle x) = true
    · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      obtain ⟨i, j, hadd, _, hsum⟩ := hb_ev.mp hf
      have h1 : stepB ≤ (rem + 1) * stepB := by
        simpa only [one_mul] using Nat.mul_le_mul_right stepB (by omega : 1 ≤ rem + 1)
      exact ⟨⟨i, j, by omega, by omega, by simpa only [hadd] using hsum⟩, by omega⟩
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih_ev, ih_q⟩ := ih (k + 1) (by omega)
        (by rw [← Nat.sub_sub, hrem, Nat.add_sub_cancel])
      refine ⟨ih_ev.trans ⟨fun ⟨i, j, h, hge, hsum⟩ => ⟨i, j, h, by omega, hsum⟩,
        fun ⟨i, j, h, hge, hsum⟩ => ?_⟩, ?_⟩
      · by_cases hkeq : i.val + j.val = k
        · exact absurd (hb_ev.mpr ⟨i, j, hkeq, Nat.zero_le _, by
            simpa only [hkeq] using hsum⟩) hf
        · exact ⟨i, j, h, by omega, hsum⟩
      · have hmul : stepB + rem * stepB = (rem + 1) * stepB := by
          rw [add_comm, ← Nat.succ_mul]
        omega

private lemma convSearchCore_spec {n_vars n : ℕ} (hn : 0 < n)
    (U V W : Fin n → LinearQuery n_vars 1) (S_UV : Finset (Fin n_vars))
    (hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0)
    (hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0)
    (x : Fin n_vars → ℝ) :
    ((convSearchCore hn U V W).eval (honestLinearOracle x) = true ↔
      ∃ i j : Fin n, ∃ h : i.val + j.val < n,
        (U i).eval x + (V j).eval x = (W ⟨i.val + j.val, h⟩).eval x) ∧
    (convSearchCore hn U V W).countQueries (honestLinearOracle x) ≤
      2 * S_UV.card * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
        2 * (gpDiffCount n (gpBlockSize n) - 1) +
        n * ((2 * gpGridSize n (gpBlockSize n) - 1) * (Nat.log 2 (gpBlockSize n) + 1)) := by
  set s := gpBlockSize n
  set g := gpGridSize n s
  have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
  have hg : ∀ k < n, k / s < g := fun k hk =>
    Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact lt_of_lt_of_le hk
        (by simpa only [g, gpGridSize, Nat.ceilDiv_eq_add_pred_div] using
          Nat.le_ceilDiv_mul (a := n) hs))
  set fD := diffForms g s hn U V
  obtain ⟨hD_pw, hD_perm, hD_q⟩ := fredmanSort_diffForms_spec g s hn U V S_UV hU_supp hV_supp x
  set sortedD := (fredmanSort fD (realizableLexPerms ℝ fD)).eval (honestLinearOracle x)
  obtain ⟨ho_ev, ho_q⟩ := convOuterLoop_spec hs hg U V W x (decodeDiffEntries g s sortedD)
    (fun pF qF k w => convDiagSearch_spec hn U V x sortedD hD_pw hD_perm pF qF k w) 0
    (Nat.zero_le n)
  unfold convSearchCore
  dsimp only
  rw [FreeM.eval_bind, FreeM.countQueries_bind]
  refine ⟨?_, ?_⟩
  · rw [ho_ev]
    exact ⟨fun ⟨i, j, h, _, hsum⟩ => ⟨i, j, h, hsum⟩,
      fun ⟨i, j, h, hsum⟩ => ⟨i, j, h, Nat.zero_le _, hsum⟩⟩
  · simp only [Nat.sub_zero] at ho_q
    exact Nat.add_le_add hD_q ho_q

private lemma conv3Sum_real_bound_one {n_vars : ℕ}
    (U V W : Fin 1 → LinearQuery n_vars 1) (x : Fin n_vars → ℝ) :
    ((convSearchCore (by omega : 0 < 1) U V W).countQueries (honestLinearOracle x) : ℝ) ≤
      20 * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 (((1 : ℕ) : ℝ) + 2)) := by
  have hq := (convSearchCore_spec (by omega : 0 < 1) U V W
    Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
    (fun _ _ h => absurd (Finset.mem_univ _) h) x).2
  have h1 : (convSearchCore (by omega : 0 < 1) U V W).countQueries (honestLinearOracle x) ≤ 20 := by
    have hl : Nat.log 2 1 = 0 := by decide
    refine nat_le_of_gp_one ?_ hq
    unfold gpGridSize
    rw [gpBlockSize_one, hl]
    omega
  simpa only [Nat.cast_ofNat] using real_le_of_le_const_sqrt (c := 20) h1

end ConvEngine

section ConvHeadlines

/-- Deterministic 4-linear decision tree for 3-array Real Convolution-3SUM on `concat3 A B C`. -/
noncomputable def realThreeArrayConv3Sum4Linear (n : ℕ) :
    FreeM (LinearSignQuery (3 * n) 4) Bool :=
  if hn : 0 < n then
    convSearchCore hn
      (fun i => LinearQuery.coord (Concat3.idxA i))
      (fun j => LinearQuery.coord (Concat3.idxB j))
      (fun k => LinearQuery.coord (Concat3.idxC k))
  else
    pure false

/-- Correctness of the 4-linear decision tree for 3-array Real Convolution-3SUM. -/
theorem eval_realThreeArrayConv3Sum4Linear (n : ℕ) (A B C : Fin n → ℝ) :
    (realThreeArrayConv3Sum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeArrayConvolution A B C := by
  unfold realThreeArrayConv3Sum4Linear
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    have hsp := (convSearchCore_spec hn
      (fun i => LinearQuery.coord (Concat3.idxA i))
      (fun j => LinearQuery.coord (Concat3.idxB j))
      (fun k => LinearQuery.coord (Concat3.idxC k))
      Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) (concat3 A B C)).1
    rw [hsp]
    simp only [LinearQuery.eval_coord, Concat3.apply_idxA, Concat3.apply_idxB, Concat3.apply_idxC,
      HasThreeArrayConvolution]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasThreeArrayConvolution, not_exists]
    intro i
    exact i.elim0

/-- Subquadratic query bound for 4-linear 3-array Real Convolution-3SUM:
at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeArrayConv3Sum4Linear_le {n : ℕ} (A B C : Fin n → ℝ) :
    ((realThreeArrayConv3Sum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 =>
    simp [realThreeArrayConv3Sum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    unfold realThreeArrayConv3Sum4Linear
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    exact conv3Sum_real_bound_one _ _ _ (concat3 A B C)
  | n + 2 =>
    have hpos : 0 < n + 2 := by omega
    refine conv3Sum_real_bound_core (by omega) _ ?_
    unfold realThreeArrayConv3Sum4Linear
    simp only [hpos, ↓reduceDIte]
    set S_UV : Finset (Fin (3 * (n + 2))) := Finset.univ.filter fun idx => idx.val < 2 * (n + 2)
    have hq := (convSearchCore_spec hpos
      (fun i => LinearQuery.coord (Concat3.idxA i))
      (fun j => LinearQuery.coord (Concat3.idxB j))
      (fun k => LinearQuery.coord (Concat3.idxC k))
      S_UV (fun i j hj => Concat3.coord_supp (by simp only [Concat3.idxA]; omega) hj)
      (fun i j hj => Concat3.coord_supp (by simp only [Concat3.idxB]; omega) hj)
      (concat3 A B C)).2
    have h4 : 2 * (2 * (n + 2)) = 4 * (n + 2) := by ring
    rw [Fin.card_filter_val_lt_of_le (by omega : 2 * (n + 2) ≤ 3 * (n + 2)), h4] at hq
    exact hq

/-- Deterministic 4-linear decision tree for one-array Real & Integer Convolution-3SUM. -/
noncomputable def realConv3Sum4Linear (n : ℕ) : FreeM (LinearSignQuery n 4) Bool :=
  if hn : 0 < n then
    convSearchCore hn LinearQuery.coord LinearQuery.coord LinearQuery.coord
  else
    pure false

/-- Correctness of the 4-linear decision tree for one-array Real Convolution-3SUM. -/
theorem eval_realConv3Sum4Linear (n : ℕ) (x : Fin n → ℝ) :
    (realConv3Sum4Linear n).eval (honestLinearOracle x) = true ↔ HasRealConvolution x := by
  unfold realConv3Sum4Linear
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    have hsp := (convSearchCore_spec hn LinearQuery.coord LinearQuery.coord LinearQuery.coord
      Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) x).1
    rw [hsp]
    simp only [LinearQuery.eval_coord, HasRealConvolution, HasThreeArrayConvolution]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure]
    simp only [Bool.false_eq_true, false_iff, HasRealConvolution, HasThreeArrayConvolution,
      not_exists]
    intro i
    exact i.elim0

/-- Correctness of the 4-linear decision tree for unrestricted-universe integer Convolution-3SUM
(`Cslib.Algorithms.ThreeSum.Convolution`). -/
theorem eval_realConv3Sum4Linear_int (n : ℕ) (x : ℕ → ℤ) :
    (realConv3Sum4Linear n).eval (honestLinearOracle fun i : Fin n => (x i.val : ℝ)) = true ↔
      Cslib.Algorithms.ThreeSum.Convolution n x :=
  (eval_realConv3Sum4Linear n (fun i : Fin n => (x i.val : ℝ))).trans
    (convolution_iff_hasRealConvolution n x).symm

/-- Subquadratic query bound for 4-linear one-array Real Convolution-3SUM:
at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realConv3Sum4Linear_le {n : ℕ} (x : Fin n → ℝ) :
    ((realConv3Sum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
      20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 =>
    simp [realConv3Sum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    unfold realConv3Sum4Linear
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    exact conv3Sum_real_bound_one _ _ _ x
  | n + 2 =>
    have hpos : 0 < n + 2 := by omega
    refine conv3Sum_real_bound_core (by omega) _ ?_
    unfold realConv3Sum4Linear
    simp only [hpos, ↓reduceDIte]
    have hq := (convSearchCore_spec hpos LinearQuery.coord LinearQuery.coord LinearQuery.coord
      Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) x).2
    simp only [Finset.card_univ, Fintype.card_fin] at hq
    have h24 : 2 * (n + 2) * Nat.clog 2 (gpDiffCount (n + 2) (gpBlockSize (n + 2)) + 1) ≤
        4 * (n + 2) * Nat.clog 2 (gpDiffCount (n + 2) (gpBlockSize (n + 2)) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end ConvHeadlines

end Cslib.Query.ThreeSum
