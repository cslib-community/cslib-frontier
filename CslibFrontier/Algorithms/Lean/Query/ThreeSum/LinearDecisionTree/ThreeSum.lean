/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import CslibFrontier.Algorithms.ThreeSum.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Bounds
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Staircase
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic 4-Linear Decision Trees for Real and Integer 3SUM

This module constructs deterministic 4-linear decision trees solving 3-set Real 3SUM
(`realThreeSetSum4Linear`) and distinct-position Real and unrestricted-integer 3SUM
(`realThreeSum4Linear`) in at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries
([GronlundPettie2018]).

## Main definitions

* `Cslib.Query.ThreeSum.HasThreeSetSum`, `Cslib.Query.ThreeSum.concat3`: 3-set 3SUM predicate and
  3-array vector packing `Fin (3 * n) → G`.
* `Cslib.Query.ThreeSum.realThreeSetSum4Linear`: deterministic 4-linear decision tree for 3-set
  Real 3SUM.
* `Cslib.Query.ThreeSum.HasDistinctThreeSum`: distinct-position 3SUM predicate on `Fin n → G`.
* `Cslib.Query.ThreeSum.realThreeSum4Linear`: deterministic 4-linear decision tree for
  distinct-position Real and unrestricted-integer 3SUM.

## Main results

* `Cslib.Query.ThreeSum.eval_realThreeSetSum4Linear`,
  `Cslib.Query.ThreeSum.countQueries_realThreeSetSum4Linear_le`: correctness and
  `≤ 24 n^{3/2} √(log₂ (n + 2))` query bound for 3-set 3SUM.
* `Cslib.Query.ThreeSum.hasSolution_iff_hasDistinctThreeSum_real`: equivalence between
  `Cslib.Algorithms.ThreeSum.HasSolution` on `ℤ` and `HasDistinctThreeSum` on `ℝ`.
* `Cslib.Query.ThreeSum.eval_realThreeSum4Linear`,
  `Cslib.Query.ThreeSum.eval_realThreeSum4Linear_int`,
  `Cslib.Query.ThreeSum.countQueries_realThreeSum4Linear_le`: correctness and
  `≤ 24 n^{3/2} √(log₂ (n + 2))` query bound for distinct-position Real and integer 3SUM.

## Implementation notes

Distinct-position 3SUM compresses equal-value runs in linear queries (`compressRuns`) to separate
the three solution patterns: (1) three zeros (`hasThree`), (2) a duplicated value plus its negated
double (`checkDupRuns`), and (3) three strictly distinct values (handled by `gpThreeWaySearch` in
`strictMode = true`). Run-compression invariants are bundled in the `Prop` structures `RunInv`,
`ValueRunValid`, and `CompressedRunsSpec`.

## References

* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018].
-/

public section

namespace Cslib.Query.ThreeSum

section ThreeSetSum

/-- Three-set 3SUM predicate: there exist `i, j, k : Fin n` with `A i + B j + C k = 0`. -/
@[expose] def HasThreeSetSum {n : ℕ} {G : Type*} [AddCommMonoid G] (A B C : Fin n → G) : Prop :=
  ∃ i j k : Fin n, A i + B j + C k = 0

/-- Pack three arrays `A, B, C : Fin n → G` into a single vector `Fin (3 * n) → G`. -/
@[expose] def concat3 {n : ℕ} {G : Type*} (A B C : Fin n → G) (idx : Fin (3 * n)) : G :=
  if h1 : idx.val < n then
    A ⟨idx.val, h1⟩
  else if h2 : idx.val < 2 * n then
    B ⟨idx.val - n, by omega⟩
  else
    C ⟨idx.val - 2 * n, by omega⟩

namespace Concat3

/-- Coordinate index of `A i` inside `Fin (3 * n)`. -/
@[expose] def idxA {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨i.val, by omega⟩

/-- Coordinate index of `B j` inside `Fin (3 * n)`. -/
@[expose] def idxB {n : ℕ} (j : Fin n) : Fin (3 * n) := ⟨n + j.val, by omega⟩

/-- Coordinate index of `C k` inside `Fin (3 * n)`. -/
@[expose] def idxC {n : ℕ} (k : Fin n) : Fin (3 * n) := ⟨2 * n + k.val, by omega⟩

/-- Evaluating `concat3 A B C` at `idxA i` yields `A i`. -/
@[simp] lemma apply_idxA {n : ℕ} {G : Type*} (A B C : Fin n → G) (i : Fin n) :
    concat3 A B C (idxA i) = A i := by
  unfold concat3 idxA
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

/-- Evaluating `concat3 A B C` at `idxB j` yields `B j`. -/
@[simp] lemma apply_idxB {n : ℕ} {G : Type*} (A B C : Fin n → G) (j : Fin n) :
    concat3 A B C (idxB j) = B j := by
  unfold concat3 idxB
  have h1 : ¬ (n + j.val < n) := by omega
  have h2 : n + j.val < 2 * n := by omega
  simp only [h1, h2, ↓reduceDIte]
  congr 1
  ext
  dsimp only
  omega

/-- Evaluating `concat3 A B C` at `idxC k` yields `C k`. -/
@[simp] lemma apply_idxC {n : ℕ} {G : Type*} (A B C : Fin n → G) (k : Fin n) :
    concat3 A B C (idxC k) = C k := by
  unfold concat3 idxC
  have h1 : ¬ (2 * n + k.val < n) := by omega
  have h2 : ¬ (2 * n + k.val < 2 * n) := by omega
  simp only [h1, h2, ↓reduceDIte]
  congr 1
  ext
  dsimp only
  omega

/-- The first two array blocks occupy exactly `2 * n` coordinates of `Fin (3 * n)`. -/
lemma card_firstTwo (n : ℕ) :
    (Finset.univ.filter fun idx : Fin (3 * n) => idx.val < 2 * n).card = 2 * n := by
  have hbij : (Finset.univ.filter fun idx : Fin (3 * n) => idx.val < 2 * n).card =
      (Finset.univ : Finset (Fin (2 * n))).card := by
    refine Finset.card_bij (fun idx h => ⟨idx.val, (Finset.mem_filter.mp h).2⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a _ b _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Any coordinate query in the first two blocks of `Fin (3 * n)` vanishes outside them. -/
lemma coord_supp {n : ℕ} {idx j : Fin (3 * n)} (hidx : idx.val < 2 * n)
    (hj : j ∉ Finset.univ.filter fun t : Fin (3 * n) => t.val < 2 * n) :
    (LinearQuery.coord idx).weights j = 0 := by
  have hne : j ≠ idx := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq ▸ hidx⟩)
  change (if j = idx then (1 : ℤ) else 0) = 0
  simp only [hne, ↓reduceIte]

end Concat3

/-- Deterministic 4-linear decision tree for 3-set Real 3SUM on `concat3 A B C`. -/
noncomputable def realThreeSetSum4Linear (n : ℕ) : FreeM (LinearSignQuery (3 * n) 4) Bool :=
  if hn : 0 < n then do
    let fA : Fin n → LinearQuery (3 * n) 1 := fun i => LinearQuery.coord (Concat3.idxA i)
    let fB : Fin n → LinearQuery (3 * n) 1 := fun j => LinearQuery.coord (Concat3.idxB j)
    let fC : Fin n → LinearQuery (3 * n) 1 := fun k => LinearQuery.coord (Concat3.idxC k)
    let ordA ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fA)
    let ordB ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fB)
    if hlen : ordA.length = n ∧ ordB.length = n then
      let U : Fin n → LinearQuery (3 * n) 1 := fun i => fA (ordA[i.val]'(by omega))
      let V : Fin n → LinearQuery (3 * n) 1 := fun j => fB (ordB[j.val]'(by omega))
      let s := gpBlockSize n
      have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
      gpThreeWaySearch (r := 1) le_rfl hn U V fC s hs false (fun _ _ _ => true)
    else
      pure false
  else
    pure false

private lemma realThreeSetSum4Linear_pos_spec {n : ℕ} (hn : 0 < n) (A B C : Fin n → ℝ) :
    ((realThreeSetSum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeSetSum A B C) ∧
    (realThreeSetSum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) ≤
      2 * n * Nat.clog 2 n +
        4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
        2 * (gpDiffCount n (gpBlockSize n) - 1) +
        n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
          (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2)) := by
  unfold realThreeSetSum4Linear
  simp only [hn, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind, eval_weakenLinear,
    countQueries_weakenLinear]
  set x := concat3 A B C
  set fA : Fin n → LinearQuery (3 * n) 1 := fun i => LinearQuery.coord (Concat3.idxA i)
  set fB : Fin n → LinearQuery (3 * n) 1 := fun j => LinearQuery.coord (Concat3.idxB j)
  set fC : Fin n → LinearQuery (3 * n) 1 := fun k => LinearQuery.coord (Concat3.idxC k)
  obtain ⟨hA_pw, hA_perm⟩ := eval_sortIndicesByLinear fA x
  obtain ⟨hB_pw, hB_perm⟩ := eval_sortIndicesByLinear fB x
  set ordA := (sortIndicesByLinear fA).eval (honestLinearOracle x)
  set ordB := (sortIndicesByLinear fB).eval (honestLinearOracle x)
  have hlen : ordA.length = n ∧ ordB.length = n :=
    ⟨by rw [hA_perm.length_eq, List.length_finRange],
     by rw [hB_perm.length_eq, List.length_finRange]⟩
  rw [dite_eq_left hlen]
  set U : Fin n → LinearQuery (3 * n) 1 := fun i => fA (ordA[i.val]'(by omega))
  set V : Fin n → LinearQuery (3 * n) 1 := fun j => fB (ordB[j.val]'(by omega))
  -- Apply `gpThreeWaySearch_spec` to the sorted copies of `A` and `B` supported on the first `2n`
  -- coordinates.
  set S_UV : Finset (Fin (3 * n)) := Finset.univ.filter fun idx => idx.val < 2 * n
  have hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0 := fun i j hj =>
    Concat3.coord_supp (by simp only [Concat3.idxA]; omega) hj
  have hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0 := fun i j hj =>
    Concat3.coord_supp (by simp only [Concat3.idxB]; omega) hj
  have hs : 1 ≤ gpBlockSize n := le_min hn (le_max_left 1 _)
  obtain ⟨hgp_ev, hgp_q⟩ := gpThreeWaySearch_spec (r := 1) le_rfl hn U V fC S_UV hU_supp hV_supp
    (gpBlockSize n) hs false (fun _ _ _ => true) x
    (fun i j hij => getElem_le_of_pairwise_le hA_pw (by omega) (by omega) hij)
    (fun i j hij => getElem_le_of_pairwise_le hB_pw (by omega) (by omega) hij)
    (fun h => absurd h Bool.false_ne_true) (fun _ _ _ _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [hgp_ev]
    constructor
    · rintro ⟨i, j, k, _, hsum⟩
      refine ⟨ordA[i.val]'(by omega), ordB[j.val]'(by omega), k, ?_⟩
      simpa only [U, V, fA, fB, fC, x, LinearQuery.eval_coord, Concat3.apply_idxA,
        Concat3.apply_idxB, Concat3.apply_idxC] using hsum
    · rintro ⟨i, j, k, hsum⟩
      obtain ⟨pi, hpi, rfl⟩ := List.mem_iff_getElem.mp (hA_perm.symm.subset (List.mem_finRange i))
      obtain ⟨pj, hpj, rfl⟩ := List.mem_iff_getElem.mp (hB_perm.symm.subset (List.mem_finRange j))
      refine ⟨⟨pi, by omega⟩, ⟨pj, by omega⟩, k, rfl, ?_⟩
      simpa only [U, V, fA, fB, fC, x, LinearQuery.eval_coord, Concat3.apply_idxA,
        Concat3.apply_idxB, Concat3.apply_idxC] using hsum
  · simp only [Bool.false_eq_true, ↓reduceIte, S_UV, Concat3.card_firstTwo] at hgp_q
    have hqA := countQueries_sortIndicesByLinear_le fA x
    have hqB := countQueries_sortIndicesByLinear_le fB x
    have h2n : 2 * n * Nat.clog 2 n = n * Nat.clog 2 n + n * Nat.clog 2 n := by ring
    have h4n : 2 * (2 * n) = 4 * n := by ring
    rw [h4n] at hgp_q
    unfold gpDiffCount gpGridSize
    omega

/-- Correctness of the 4-linear decision tree for 3-set Real 3SUM. -/
theorem eval_realThreeSetSum4Linear (n : ℕ) (A B C : Fin n → ℝ) :
    (realThreeSetSum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeSetSum A B C := by
  by_cases hn : 0 < n
  · exact (realThreeSetSum4Linear_pos_spec hn A B C).1
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    unfold realThreeSetSum4Linear
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasThreeSetSum, not_exists]
    intro i
    exact i.elim0

/-- Subquadratic query bound for 4-linear 3-set Real 3SUM:
at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeSetSum4Linear_le {n : ℕ} (A B C : Fin n → ℝ) :
    ((realThreeSetSum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 =>
    simp [realThreeSetSum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    have hq := (realThreeSetSum4Linear_pos_spec (by omega : 0 < 1) A B C).2
    have h1 : (realThreeSetSum4Linear 1).countQueries
        (honestLinearOracle (concat3 A B C)) ≤ 24 := by
      have hl : Nat.log 2 (gpBlockSize 1 * gpBlockSize 1) = 0 := by
        rw [gpBlockSize_one]
        decide
      have hc1 : Nat.clog 2 1 = 0 := by decide
      refine nat_le_of_gp_one (k := 2) (by omega) ?_
      unfold gpDiffCount gpGridSize at hq ⊢
      rw [hl, hc1, gpBlockSize_one] at hq
      rw [gpBlockSize_one]
      simp only [Nat.add_sub_cancel, Nat.div_one, Nat.sub_self, mul_zero, zero_add] at hq ⊢
      omega
    simpa only [Nat.cast_ofNat] using real_le_of_le_const_sqrt (c := 24) h1
  | n + 2 =>
    exact threeSum_real_bound_core (by omega) _ (realThreeSetSum4Linear_pos_spec (by omega) A B C).2

end ThreeSetSum

section DistinctThreeSum

/-- Distinct-position 3SUM over an arbitrary additive monoid `G`: there exist three pairwise
distinct indices `i, j, k : Fin n` with `x i + x j + x k = 0`. -/
@[expose] def HasDistinctThreeSum {n : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin n → G) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i + x j + x k = 0

/-- Equivalence between `Cslib.Algorithms.ThreeSum.HasSolution` on `ℤ` and `HasDistinctThreeSum`
on `ℝ` via the embedding `ℤ ↪ ℝ`. -/
theorem hasSolution_iff_hasDistinctThreeSum_real {n : ℕ} (x : Fin n → ℤ) :
    Cslib.Algorithms.ThreeSum.HasSolution x ↔ HasDistinctThreeSum (fun i => (x i : ℝ)) := by
  unfold Cslib.Algorithms.ThreeSum.HasSolution HasDistinctThreeSum
  constructor <;> rintro ⟨i, j, k, hij, hjk, hik, hsum⟩ <;> refine ⟨i, j, k, hij, hjk, hik, ?_⟩
  · have h := congrArg (Int.cast (R := ℝ)) hsum
    simpa only [Int.cast_add, Int.cast_zero] using h
  · refine Int.cast_injective (α := ℝ) ?_
    simpa only [Int.cast_add, Int.cast_zero] using hsum

/-- A value run produced by run-length compression of a sorted index list. -/
private structure ValueRun (n : ℕ) where
  /-- Canonical index representing the value of this run. -/
  rep : Fin n
  /-- Optional second distinct index with the same value (when multiplicity `≥ 2`). -/
  dup : Option (Fin n)
  /-- `true` iff the run contains at least three distinct indices. -/
  hasThree : Bool
  deriving DecidableEq

/-- Push a new index `i` with the same value into an active `ValueRun`. -/
private def pushValueRun {n : ℕ} (cur : ValueRun n) (i : Fin n) : ValueRun n :=
  match cur.dup with
  | none => { cur with dup := some i }
  | some _ => { cur with hasThree := true }

/-- Helper loop for run-length compression on a sorted list of indices. -/
private def compressRunsAux {n : ℕ} (cur : ValueRun n) :
    List (Fin n) → FreeM (LinearSignQuery n 4) (List (ValueRun n))
  | [] => pure [cur]
  | i :: rest => do
    let ord ← LinearSignQuery.askM
      (((LinearQuery.coord cur.rep).sub (LinearQuery.coord i)).weaken (by decide : 1 + 1 ≤ 4))
    match ord with
    | .eq => compressRunsAux (pushValueRun cur i) rest
    | _ => do
      let tail ← compressRunsAux { rep := i, dup := none, hasThree := false } rest
      return cur :: tail

/-- Run-length compression of a sorted index list in at most `ord.length - 1` 2-linear queries. -/
private def compressRuns {n : ℕ} : List (Fin n) → FreeM (LinearSignQuery n 4) (List (ValueRun n))
  | [] => pure []
  | i :: rest => compressRunsAux { rep := i, dup := none, hasThree := false } rest

/-- Validity of a single compressed `ValueRun` relative to `x`. -/
private structure ValueRunValid {n : ℕ} {G : Type*} (x : Fin n → G) (r : ValueRun n) : Prop where
  /-- Any recorded duplicate witness is distinct from `r.rep` and shares its value. -/
  dup_spec : ∀ d, r.dup = some d → d ≠ r.rep ∧ x d = x r.rep
  /-- `hasThree = true` certifies three pairwise distinct indices sharing `x r.rep`. -/
  hasThree_spec : r.hasThree = true →
    ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      x a = x r.rep ∧ x b = x r.rep ∧ x c = x r.rep

/-- Correctness invariant for the run-length compression of an index list `S`. -/
private structure CompressedRunsSpec {n : ℕ} {G : Type*} [LinearOrder G] (x : Fin n → G)
    (S : List (Fin n)) (runs : List (ValueRun n)) : Prop where
  /-- Representative values strictly increase along `runs`. -/
  pairwise_lt : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep
  /-- Every run's multiplicity witnesses are sound. -/
  valid : ∀ r ∈ runs, ValueRunValid x r
  /-- Every index in `S` has its value represented in `runs`. -/
  covers : ∀ a ∈ S, ∃ r ∈ runs, x a = x r.rep
  /-- Every equal-valued pair of distinct indices in `S` has a run with `dup.isSome`. -/
  covers_dup : ∀ a b, a ∈ S → b ∈ S → a ≠ b → x a = x b →
    ∃ r ∈ runs, x a = x r.rep ∧ r.dup.isSome
  /-- Every equal-valued triple of distinct indices in `S` has a run with `hasThree = true`. -/
  covers_triple : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a ≠ b → b ≠ c → a ≠ c →
    x a = x b → x b = x c → ∃ r ∈ runs, x a = x r.rep ∧ r.hasThree = true

/-- Loop invariant for the active run `(cur, Scur)` inside `compressRunsAux`. -/
private structure RunInv {n : ℕ} {G : Type*} (x : Fin n → G) (cur : ValueRun n)
    (Scur : List (Fin n)) : Prop where
  nodup : Scur.Nodup
  rep_mem : cur.rep ∈ Scur
  val_eq : ∀ a ∈ Scur, x a = x cur.rep
  dup_spec : ∀ d, cur.dup = some d → d ∈ Scur ∧ d ≠ cur.rep
  dup_of_two : 2 ≤ Scur.length → cur.dup.isSome
  hasThree_iff : cur.hasThree = true ↔ 3 ≤ Scur.length

private lemma valueRun_valid_of_inv {n : ℕ} {G : Type*} (x : Fin n → G)
    {cur : ValueRun n} {Scur : List (Fin n)} (hinv : RunInv x cur Scur) :
    ValueRunValid x cur where
  dup_spec d hd := ⟨(hinv.dup_spec d hd).2, hinv.val_eq d (hinv.dup_spec d hd).1⟩
  hasThree_spec htr := by
    have hlen3 : 3 ≤ Scur.length := hinv.hasThree_iff.mp htr
    match Scur with
    | a :: b :: c :: _ =>
      have hnd1 := List.nodup_cons.mp hinv.nodup
      have hnd2 := List.nodup_cons.mp hnd1.2
      have hab : a ≠ b := fun h => hnd1.1 (by simp only [h, List.mem_cons, true_or])
      have hac : a ≠ c := fun h => hnd1.1 (by simp only [h, List.mem_cons, true_or, or_true])
      have hbc : b ≠ c := fun h => hnd2.1 (by simp only [h, List.mem_cons, true_or])
      exact ⟨a, b, c, hab, hbc, hac, hinv.val_eq a List.mem_cons_self,
        hinv.val_eq b (List.mem_cons_of_mem _ List.mem_cons_self),
        hinv.val_eq c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    | [] | [_] | [_, _] =>
      simp only [List.length_nil, List.length_cons] at hlen3
      omega

private lemma two_le_length_of_mem_ne {α : Type*} {l : List α} {a b : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ l.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hab, List.toFinset_card_of_nodup hnd] at hle

private lemma three_le_length_of_mem_ne {α : Type*} {l : List α} {a b c : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : 3 ≤ l.length := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ l.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac⟩
  have hle := Finset.card_le_card hsub
  rwa [hcard3, List.toFinset_card_of_nodup hnd] at hle

private lemma runInv_singleton {n : ℕ} {G : Type*} (x : Fin n → G) (i : Fin n) :
    RunInv x { rep := i, dup := none, hasThree := false } [i] where
  nodup := List.nodup_singleton i
  rep_mem := List.mem_cons_self
  val_eq a ha := by rw [List.mem_singleton.mp ha]
  dup_spec _ hd := by cases hd
  dup_of_two h := by
    simp only [List.length_singleton] at h
    omega
  hasThree_iff := by
    simp only [Bool.false_eq_true, List.length_singleton, false_iff]
    omega

private lemma runInv_push_eq {n : ℕ} {G : Type*} (x : Fin n → G) {cur : ValueRun n}
    {Scur : List (Fin n)} {i : Fin n} (hinv : RunInv x cur Scur) (hi : i ∉ Scur)
    (heq : x cur.rep = x i) :
    (pushValueRun cur i).rep = cur.rep ∧ RunInv x (pushValueRun cur i) (i :: Scur) := by
  have hr_eq : (pushValueRun cur i).rep = cur.rep := by
    cases hcd : cur.dup <;> simp only [pushValueRun, hcd]
  refine ⟨hr_eq, List.nodup_cons.mpr ⟨hi, hinv.nodup⟩,
    hr_eq ▸ List.mem_cons_of_mem i hinv.rep_mem, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hr_eq]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact heq.symm
    · exact hinv.val_eq a ha'
  · cases hcd : cur.dup with
    | none =>
      intro d hd
      have hdeq : d = i := by
        simp only [pushValueRun, hcd, Option.some.injEq] at hd
        exact hd.symm
      subst hdeq
      rw [hr_eq]
      exact ⟨List.mem_cons_self, fun h => hi (h ▸ hinv.rep_mem)⟩
    | some d₀ =>
      intro d hd
      have hdeq : d = d₀ := by
        simp only [pushValueRun, hcd, Option.some.injEq] at hd
        exact hd.symm
      subst hdeq
      rw [hr_eq]
      exact ⟨List.mem_cons_of_mem i (hinv.dup_spec d hcd).1, (hinv.dup_spec d hcd).2⟩
  · intro _
    cases hcd : cur.dup <;> simp only [pushValueRun, hcd, Option.isSome_some]
  · cases hcd : cur.dup with
    | none =>
      simp only [pushValueRun, hcd]
      have hlen1 : Scur.length < 2 := by
        by_contra hge
        push Not at hge
        have hsome := hinv.dup_of_two hge
        rw [hcd] at hsome
        exact Bool.false_ne_true hsome
      have hcur3 : cur.hasThree = false := by
        cases h : cur.hasThree
        · rfl
        · have := hinv.hasThree_iff.mp h
          omega
      simp only [hcur3, Bool.false_eq_true, List.length_cons, false_iff]
      omega
    | some d₀ =>
      simp only [pushValueRun, hcd, true_iff, List.length_cons]
      have hd0 := hinv.dup_spec d₀ hcd
      have hlen2 := two_le_length_of_mem_ne hinv.nodup hd0.1 hinv.rep_mem hd0.2
      omega

private lemma compressRunsAux_flush_dup_tri {n : ℕ} {G : Type*} [LinearOrder G]
    (x : Fin n → G) {cur : ValueRun n} {Scur tail : List (Fin n)} {tailRuns : List (ValueRun n)}
    (hinv : RunInv x cur Scur) (hlt_all : ∀ b ∈ tail, x cur.rep < x b)
    (ih_dup : ∀ a b, a ∈ tail → b ∈ tail → a ≠ b → x a = x b →
      ∃ r ∈ tailRuns, x a = x r.rep ∧ r.dup.isSome)
    (ih_tri : ∀ a b c, a ∈ tail → b ∈ tail → c ∈ tail → a ≠ b → b ≠ c → a ≠ c →
      x a = x b → x b = x c → ∃ r ∈ tailRuns, x a = x r.rep ∧ r.hasThree = true) :
    (∀ a b, a ∈ Scur ++ tail → b ∈ Scur ++ tail → a ≠ b → x a = x b →
      ∃ r ∈ cur :: tailRuns, x a = x r.rep ∧ r.dup.isSome) ∧
    (∀ a b c, a ∈ Scur ++ tail → b ∈ Scur ++ tail → c ∈ Scur ++ tail →
      a ≠ b → b ≠ c → a ≠ c → x a = x b → x b = x c →
      ∃ r ∈ cur :: tailRuns, x a = x r.rep ∧ r.hasThree = true) := by
  refine ⟨fun a b ha hb hab hxab => ?_, fun a b c ha hb hc hab hbc hac hxab hxbc => ?_⟩
  · rcases List.mem_append.mp ha with haS | haR <;>
      rcases List.mem_append.mp hb with hbS | hbR
    · exact ⟨cur, List.mem_cons_self, hinv.val_eq a haS,
        hinv.dup_of_two (two_le_length_of_mem_ne hinv.nodup haS hbS hab)⟩
    · exact absurd (by rw [← hinv.val_eq a haS, hxab]) (ne_of_lt (hlt_all b hbR))
    · exact absurd (by rw [← hinv.val_eq b hbS, ← hxab]) (ne_of_lt (hlt_all a haR))
    · obtain ⟨r, hr, hxr, hdp⟩ := ih_dup a b haR hbR hab hxab
      exact ⟨r, List.mem_cons_of_mem cur hr, hxr, hdp⟩
  · rcases List.mem_append.mp ha with haS | haR
    · have hbS : b ∈ Scur := (List.mem_append.mp hb).resolve_right fun hbR =>
        ne_of_lt (hlt_all b hbR) (by rw [← hinv.val_eq a haS, hxab])
      have hcS : c ∈ Scur := (List.mem_append.mp hc).resolve_right fun hcR =>
        ne_of_lt (hlt_all c hcR) (by rw [← hinv.val_eq a haS, hxab, hxbc])
      exact ⟨cur, List.mem_cons_self, hinv.val_eq a haS,
        hinv.hasThree_iff.mpr (three_le_length_of_mem_ne hinv.nodup haS hbS hcS hab hbc hac)⟩
    · have hbR : b ∈ tail := (List.mem_append.mp hb).resolve_left fun hbS =>
        ne_of_lt (hlt_all a haR) (by rw [← hinv.val_eq b hbS, ← hxab])
      have hcR : c ∈ tail := (List.mem_append.mp hc).resolve_left fun hcS =>
        ne_of_lt (hlt_all a haR) (by rw [← hinv.val_eq c hcS, ← hxbc, ← hxab])
      obtain ⟨r, hr, hxr, htr⟩ := ih_tri a b c haR hbR hcR hab hbc hac hxab hxbc
      exact ⟨r, List.mem_cons_of_mem cur hr, hxr, htr⟩

private lemma compressRunsAux_spec {n : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : Fin n → G) :
    ∀ (rest : List (Fin n)) (cur : ValueRun n) (Scur : List (Fin n)),
      RunInv x cur Scur →
      (∀ a ∈ Scur, ∀ b ∈ rest, a ≠ b) →
      (rest.Pairwise fun a b => x a ≤ x b) →
      rest.Nodup →
      (∀ b ∈ rest, x cur.rep ≤ x b) →
      CompressedRunsSpec x (Scur ++ rest) ((compressRunsAux cur rest).eval (honestLinearOracle x)) ∧
      (∀ r ∈ (compressRunsAux cur rest).eval (honestLinearOracle x), x cur.rep ≤ x r.rep) ∧
      ((compressRunsAux cur rest).eval (honestLinearOracle x)).length ≤ rest.length + 1 ∧
      (compressRunsAux cur rest).countQueries (honestLinearOracle x) ≤ rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro cur Scur hinv _ _ _ _
    simp only [compressRunsAux, FreeM.eval_pure, FreeM.countQueries_pure, List.append_nil,
      List.length_nil, zero_add]
    refine ⟨?_, ?_, le_rfl, Nat.zero_le _⟩
    · exact
        { pairwise_lt := List.pairwise_singleton _ _
          valid := fun r hr => (List.mem_singleton.mp hr) ▸ valueRun_valid_of_inv x hinv
          covers := fun a ha => ⟨cur, List.mem_singleton_self _, hinv.val_eq a ha⟩
          covers_dup := fun a b ha hb hab _ => ⟨cur, List.mem_singleton_self _, hinv.val_eq a ha,
            hinv.dup_of_two (two_le_length_of_mem_ne hinv.nodup ha hb hab)⟩
          covers_triple := fun a b c ha hb hc hab hbc hac _ _ =>
            ⟨cur, List.mem_singleton_self _, hinv.val_eq a ha,
              hinv.hasThree_iff.mpr (three_le_length_of_mem_ne hinv.nodup ha hb hc hab hbc hac)⟩ }
    · intro r hr
      rw [List.mem_singleton.mp hr]
  | cons i rest ih =>
    intro cur Scur hinv hdisj hpw_r hnd_r hle_r
    have hpw_r' := List.pairwise_cons.mp hpw_r
    have hnd_r' := List.nodup_cons.mp hnd_r
    have hle_i : x cur.rep ≤ x i := hle_r i List.mem_cons_self
    have hi_not_S : i ∉ Scur := fun h => hdisj i h i List.mem_cons_self rfl
    unfold compressRunsAux
    simp only [FreeM.eval_bind, FreeM.countQueries_bind, eval_askM, countQueries_askM]
    simp only [LinearQuery.eval_weaken, LinearQuery.eval_sub, LinearQuery.eval_coord]
    rcases eq_or_lt_of_le hle_i with heq | hlt
    · -- Same value: absorb `i` into the active run.
      rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq)]
      dsimp only
      obtain ⟨hr_eq, hinv'⟩ := runInv_push_eq x hinv hi_not_S heq
      have hdisj' : ∀ a ∈ i :: Scur, ∀ b ∈ rest, a ≠ b := fun a ha b hb =>
        (List.mem_cons.mp ha).elim (fun h he => hnd_r'.1 (h ▸ he ▸ hb))
          (fun ha' => hdisj a ha' b (List.mem_cons_of_mem i hb))
      have hle_r' : ∀ b ∈ rest, x (pushValueRun cur i).rep ≤ x b := fun b hb =>
        hr_eq ▸ hle_r b (List.mem_cons_of_mem i hb)
      obtain ⟨ih_spec, ih_ge, ih_len, ih_q⟩ :=
        ih (pushValueRun cur i) (i :: Scur) hinv' hdisj' hpw_r'.2 hnd_r'.2 hle_r'
      have hmem_eq : ∀ z, z ∈ Scur ++ i :: rest → z ∈ (i :: Scur) ++ rest := fun z hz =>
        (List.mem_append.mp hz).elim
          (fun hS => List.mem_append_left rest (List.mem_cons_of_mem i hS))
          (fun hR => (List.mem_cons.mp hR).elim
            (fun h => h ▸ List.mem_append_left rest List.mem_cons_self)
            (List.mem_append_right (i :: Scur)))
      refine ⟨?_, fun r hr => hr_eq ▸ ih_ge r hr, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega⟩
      exact
        { pairwise_lt := ih_spec.pairwise_lt
          valid := ih_spec.valid
          covers := fun a ha => ih_spec.covers a (hmem_eq a ha)
          covers_dup := fun a b ha hb => ih_spec.covers_dup a b (hmem_eq a ha) (hmem_eq b hb)
          covers_triple := fun a b c ha hb hc =>
            ih_spec.covers_triple a b c (hmem_eq a ha) (hmem_eq b hb) (hmem_eq c hc) }
    · -- Strictly larger value: flush `cur` and start a fresh singleton run at `i`.
      rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hlt)]
      dsimp only
      simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero]
      set cur₁ : ValueRun n := { rep := i, dup := none, hasThree := false }
      obtain ⟨ih_spec, ih_ge, ih_len, ih_q⟩ :=
        ih cur₁ [i] (runInv_singleton x i)
          (fun a ha b hb => by rw [List.mem_singleton.mp ha]; exact fun h => hnd_r'.1 (h ▸ hb))
          hpw_r'.2 hnd_r'.2 (fun b hb => hpw_r'.1 b hb)
      have hlt_all : ∀ b ∈ i :: rest, x cur.rep < x b := fun b hb =>
        (List.mem_cons.mp hb).elim (fun h => h ▸ hlt)
          (fun hb' => lt_of_lt_of_le hlt (hpw_r'.1 b hb'))
      have hcur_valid := valueRun_valid_of_inv x hinv
      obtain ⟨hdup_flush, htri_flush⟩ := compressRunsAux_flush_dup_tri x hinv hlt_all
        (fun a b ha hb => ih_spec.covers_dup a b (List.singleton_append.symm ▸ ha)
          (List.singleton_append.symm ▸ hb))
        (fun a b c ha hb hc => ih_spec.covers_triple a b c (List.singleton_append.symm ▸ ha)
          (List.singleton_append.symm ▸ hb) (List.singleton_append.symm ▸ hc))
      refine ⟨?_, ?_, by simp only [List.length_cons]; omega,
        by simp only [List.length_cons]; omega⟩
      · exact
          { pairwise_lt :=
              List.pairwise_cons.mpr ⟨fun r hr => lt_of_lt_of_le hlt (ih_ge r hr),
                ih_spec.pairwise_lt⟩
            valid := fun r hr =>
              (List.mem_cons.mp hr).elim (fun h => h ▸ hcur_valid) (ih_spec.valid r)
            covers := fun a ha => (List.mem_append.mp ha).elim
              (fun haS => ⟨cur, List.mem_cons_self, hinv.val_eq a haS⟩)
              (fun haR => let ⟨r, hr, hxr⟩ := ih_spec.covers a (List.singleton_append.symm ▸ haR)
                ⟨r, List.mem_cons_of_mem cur hr, hxr⟩)
            covers_dup := hdup_flush
            covers_triple := htri_flush }
      · intro r hr
        exact (List.mem_cons.mp hr).elim (fun h => h ▸ le_rfl)
          (fun hr' => le_of_lt (lt_of_lt_of_le hlt (ih_ge r hr')))

/-- Sorted coordinate index list produced by `sortIndicesByLinear` on `x`. -/
private noncomputable abbrev sortedCoordIndices {n : ℕ} (x : Fin n → ℝ) : List (Fin n) :=
  (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).eval (honestLinearOracle x)

/-- Compressed value runs produced by `compressRuns` on `sortedCoordIndices x`. -/
private noncomputable abbrev compressedCoordRuns {n : ℕ} (x : Fin n → ℝ) : List (ValueRun n) :=
  (compressRuns (sortedCoordIndices x)).eval (honestLinearOracle x)

private lemma compressRuns_sorted_spec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    CompressedRunsSpec x (List.finRange n) (compressedCoordRuns x) ∧
    (compressedCoordRuns x).length ≤ n ∧
    (compressRuns (sortedCoordIndices x)).countQueries (honestLinearOracle x) ≤ n - 1 := by
  obtain ⟨hord_pw, hord_perm⟩ := eval_sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i) x
  have hord_perm' : (sortedCoordIndices x).Perm (List.finRange n) := hord_perm
  have hord_nd : (sortedCoordIndices x).Nodup := hord_perm'.nodup_iff.mpr (List.nodup_finRange n)
  have hord_len : (sortedCoordIndices x).length = n := by
    rw [hord_perm'.length_eq, List.length_finRange]
  have hord_pw_x : (sortedCoordIndices x).Pairwise fun a b => x a ≤ x b :=
    hord_pw.imp fun h => by simpa only [LinearQuery.eval_coord] using h
  cases hord_eq : sortedCoordIndices x with
  | nil =>
    rw [hord_eq] at hord_len
    simp only [List.length_nil] at hord_len
    omega
  | cons i₀ rest =>
    rw [hord_eq] at hord_nd hord_len hord_pw_x hord_perm'
    have hnd' := List.nodup_cons.mp hord_nd
    have hpw' := List.pairwise_cons.mp hord_pw_x
    set cur₀ : ValueRun n := { rep := i₀, dup := none, hasThree := false }
    obtain ⟨hspec, _, hlen_r, hq⟩ := compressRunsAux_spec x rest cur₀ [i₀]
      (runInv_singleton x i₀)
      (fun a ha b hb => by rw [List.mem_singleton.mp ha]; exact fun h => hnd'.1 (h ▸ hb))
      hpw'.2 hnd'.2 (fun b hb => hpw'.1 b hb)
    have hmem_all : ∀ a : Fin n, a ∈ [i₀] ++ rest := fun a => by
      simpa only [List.singleton_append] using hord_perm'.symm.subset (List.mem_finRange a)
    simp only [List.length_cons] at hord_len
    unfold compressedCoordRuns
    rw [hord_eq]
    refine ⟨?_, hlen_r.trans (by omega), hq.trans (by omega)⟩
    exact
      { pairwise_lt := hspec.pairwise_lt
        valid := hspec.valid
        covers := fun a _ => hspec.covers a (hmem_all a)
        covers_dup := fun a b _ _ => hspec.covers_dup a b (hmem_all a) (hmem_all b)
        covers_triple := fun a b c _ _ _ =>
          hspec.covers_triple a b c (hmem_all a) (hmem_all b) (hmem_all c) }

/-- Case-3 strict block search on `runs : List (ValueRun n)` when `3 ≤ runs.length`. -/
private noncomputable def threeSumCase3Prog {n : ℕ} (runs : List (ValueRun n))
    (hR : 3 ≤ runs.length) : FreeM (LinearSignQuery n 4) Bool :=
  let U : Fin runs.length → LinearQuery n 1 := fun i => LinearQuery.coord runs[i.val].rep
  let s := gpBlockSize runs.length
  gpThreeWaySearch (r := 1) le_rfl (by omega : 0 < runs.length) U U U s
    (le_min (by omega) (le_max_left 1 _)) true (fun a b c => decide (a ≠ b ∧ b ≠ c ∧ a ≠ c))

private lemma realThreeSum4Linear_case3_spec {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hR : 3 ≤ runs.length) (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) :
    ((threeSumCase3Prog runs hR).eval (honestLinearOracle x) = true ↔
      ∃ a b c : Fin runs.length, (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
        x runs[a.val].rep + x runs[b.val].rep + x runs[c.val].rep = 0) ∧
    (threeSumCase3Prog runs hR).countQueries (honestLinearOracle x) ≤
      2 * n * Nat.clog 2 (gpDiffCount runs.length (gpBlockSize runs.length) + 1) +
        2 * (gpDiffCount runs.length (gpBlockSize runs.length) - 1) +
        runs.length * ((2 * gpGridSize runs.length (gpBlockSize runs.length) - 1) *
          (Nat.log 2 (gpBlockSize runs.length * gpBlockSize runs.length) + 3)) := by
  set U : Fin runs.length → LinearQuery n 1 := fun i => LinearQuery.coord runs[i.val].rep
  have hU_st : ∀ i j : Fin runs.length, i < j → (U i).eval x < (U j).eval x := fun i j hij => by
    simp only [U, LinearQuery.eval_coord]
    exact List.pairwise_iff_getElem.mp hruns_pw i.val j.val i.isLt j.isLt hij
  have hU_mono : ∀ i j : Fin runs.length, i ≤ j → (U i).eval x ≤ (U j).eval x := fun i j hij =>
    (eq_or_lt_of_le hij).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hU_st i j h))
  obtain ⟨hev, hq⟩ := gpThreeWaySearch_spec (r := 1) le_rfl (by omega : 0 < runs.length)
    U U U Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
    (fun _ _ h => absurd (Finset.mem_univ _) h) (gpBlockSize runs.length)
    (le_min (by omega) (le_max_left 1 _)) true
    (fun a b c => decide (a ≠ b ∧ b ≠ c ∧ a ≠ c)) x hU_mono hU_mono
    (fun _ => ⟨hU_st, hU_st⟩) (fun h => absurd h.symm Bool.false_ne_true)
  unfold threeSumCase3Prog gpDiffCount gpGridSize
  refine ⟨by simpa only [decide_eq_true_eq, U, LinearQuery.eval_coord] using hev,
    by simpa only [Finset.card_univ, Fintype.card_fin, ↓reduceIte] using hq⟩

/-- Check Case 2 (`a, a, -2a` with `a ≠ 0` and multiplicity `≥ 2`) across all runs. -/
private def checkDupRuns {n : ℕ} (allRuns : List (ValueRun n)) :
    List (ValueRun n) → FreeM (LinearSignQuery n 4) Bool
  | [] => pure false
  | r :: rest =>
    match r.dup with
    | none => checkDupRuns allRuns rest
    | some d => do
      let found ← searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns
      if found then return true else checkDupRuns allRuns rest

private lemma checkDupRuns_spec {n : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : Fin n → G) (allRuns : List (ValueRun n))
    (hsorted : allRuns.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) :
    ∀ (sub : List (ValueRun n)),
      ((checkDupRuns allRuns sub).eval (honestLinearOracle x) = true ↔
        ∃ r ∈ sub, ∃ d, r.dup = some d ∧ ∃ q ∈ allRuns,
          q.rep ≠ r.rep ∧ x q.rep + (x r.rep + x d) = 0) ∧
      (checkDupRuns allRuns sub).countQueries (honestLinearOracle x) ≤
        sub.length * (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) := by
  have hle_pw : allRuns.Pairwise fun r₁ r₂ =>
      (LinearQuery.coord r₁.rep).eval x ≤ (LinearQuery.coord r₂.rep).eval x :=
    hsorted.imp fun h => le_of_lt (by simpa only [LinearQuery.eval_coord] using h)
  intro sub
  induction sub with
  | nil => simp [checkDupRuns]
  | cons r rest ih =>
    unfold checkDupRuns
    cases hd : r.dup with
    | none =>
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [ih.1]
        constructor
        · rintro ⟨r', hr', d, hd', hq⟩
          exact ⟨r', List.mem_cons_of_mem r hr', d, hd', hq⟩
        · rintro ⟨r', hr', d, hd', hq⟩
          rcases List.mem_cons.mp hr' with rfl | hr''
          · rw [hd] at hd'
            cases hd'
          · exact ⟨r', hr'', d, hd', hq⟩
      · calc (checkDupRuns allRuns rest).countQueries (honestLinearOracle x)
            ≤ rest.length * (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) := ih.2
          _ ≤ (r :: rest).length *
              (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) :=
            Nat.mul_le_mul_right _ (by simp only [List.length_cons]; omega)
    | some d =>
      dsimp only
      rw [FreeM.eval_bind, FreeM.countQueries_bind]
      have hsf_ev := eval_searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns x hle_pw
      have hsf_q := countQueries_searchSortedFiltered_le (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns x
      set sProg := searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns
      by_cases hf : sProg.eval (honestLinearOracle x) = true
      · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
        obtain ⟨q, hq, hne, hsum⟩ := hsf_ev.mp hf
        simp only [decide_eq_true_eq, LinearQuery.eval_coord, LinearQuery.eval_add] at hne hsum
        refine ⟨⟨r, List.mem_cons_self, d, hd, q, hq, hne, hsum⟩, ?_⟩
        have hlen1 : 1 ≤ (r :: rest).length := by
          simp only [List.length_cons]
          omega
        have h1 := Nat.mul_le_mul_right
          (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) hlen1
        rw [one_mul] at h1
        omega
      · have hf' : sProg.eval (honestLinearOracle x) = false := Bool.eq_false_iff.mpr hf
        simp only [hf', Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [ih.1]
          constructor
          · rintro ⟨r', hr', d', hd', hq⟩
            exact ⟨r', List.mem_cons_of_mem r hr', d', hd', hq⟩
          · rintro ⟨r', hr', d', hd', q, hq, hne, hsum⟩
            rcases List.mem_cons.mp hr' with rfl | hr''
            · rw [hd] at hd'
              have hdeq : d = d' := Option.some.inj hd'
              subst hdeq
              have htrue : sProg.eval (honestLinearOracle x) = true := hsf_ev.mpr
                ⟨q, hq, decide_eq_true hne, by
                  simpa only [LinearQuery.eval_coord, LinearQuery.eval_add] using hsum⟩
              exact absurd htrue hf
            · exact ⟨r', hr'', d', hd', q, hq, hne, hsum⟩
        · have hmul : (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) +
              rest.length * (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) =
              (r :: rest).length *
                (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) := by
            simp only [List.length_cons]
            rw [Nat.add_mul, one_mul, add_comm]
          omega

/-- Deterministic 4-linear decision tree for distinct-position Real 3SUM (`HasDistinctThreeSum`)
and unrestricted-universe integer 3SUM (`Cslib.Algorithms.ThreeSum.HasSolution`). -/
noncomputable def realThreeSum4Linear (n : ℕ) : FreeM (LinearSignQuery n 4) Bool :=
  if hn : 3 ≤ n then do
    let fX : Fin n → LinearQuery n 1 := fun i => LinearQuery.coord i
    let ord ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fX)
    let runs ← compressRuns ord
    let hasZeroTriple ← searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep)
      (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs
    if hasZeroTriple then
      return true
    else do
      let hasDupTriple ← checkDupRuns runs runs
      if hasDupTriple then
        return true
      else if hR : 3 ≤ runs.length then
        threeSumCase3Prog runs hR
      else
        return false
  else
    pure false

private lemma distinct_reps_of_strict_pairwise {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep)
    {u v : Fin runs.length} (huv : u ≠ v) : runs[u.val].rep ≠ runs[v.val].rep :=
  fun heq => (lt_or_gt_of_ne huv).elim
    (fun hlt => ne_of_lt (List.pairwise_iff_getElem.mp hruns_pw u.val v.val u.isLt v.isLt hlt)
      (congrArg x heq))
    (fun hgt => ne_of_gt (List.pairwise_iff_getElem.mp hruns_pw v.val u.val v.isLt u.isLt hgt)
      (congrArg x heq))

private lemma distinctThreeSum_case3_iff {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep)
    (hruns_mem : ∀ a : Fin n, ∃ r ∈ runs, x a = x r.rep)
    (hno_same_val : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      x i + x j + x k = 0 → x i ≠ x j ∧ x j ≠ x k ∧ x i ≠ x k) :
    (∃ a b c : Fin runs.length, (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
      x runs[a.val].rep + x runs[b.val].rep + x runs[c.val].rep = 0) ↔
      HasDistinctThreeSum x := by
  constructor
  · rintro ⟨a, b, c, ⟨hab, hbc, hac⟩, hsum⟩
    exact ⟨runs[a.val].rep, runs[b.val].rep, runs[c.val].rep,
      distinct_reps_of_strict_pairwise x runs hruns_pw hab,
      distinct_reps_of_strict_pairwise x runs hruns_pw hbc,
      distinct_reps_of_strict_pairwise x runs hruns_pw hac, hsum⟩
  · rintro ⟨i, j, k, hij, hjk, hik, hsum⟩
    obtain ⟨hxij, hxjk, hxik⟩ := hno_same_val i j k hij hjk hik hsum
    obtain ⟨ri, hri, hxi⟩ := hruns_mem i
    obtain ⟨rj, hrj, hxj⟩ := hruns_mem j
    obtain ⟨rk, hrk, hxk⟩ := hruns_mem k
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hri
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hrj
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hrk
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨?_, ?_, ?_⟩, by linarith⟩
    · intro h
      obtain rfl : a = b := congrArg Fin.val h
      exact hxij (by rw [hxi, hxj])
    · intro h
      obtain rfl : b = c := congrArg Fin.val h
      exact hxjk (by rw [hxj, hxk])
    · intro h
      obtain rfl : a = c := congrArg Fin.val h
      exact hxik (by rw [hxi, hxk])

private lemma no_equal_val_triple_of_no_zero_or_dup {n : ℕ} (x : Fin n → ℝ)
    (runs : List (ValueRun n)) (hspec : CompressedRunsSpec x (List.finRange n) runs)
    (hno_zero : ∀ r ∈ runs, r.hasThree = true → x r.rep ≠ 0)
    (hno_dup : ¬ ∃ r ∈ runs, ∃ d, r.dup = some d ∧ ∃ q ∈ runs,
      q.rep ≠ r.rep ∧ x q.rep + (x r.rep + x d) = 0) :
    ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      x i + x j + x k = 0 → x i ≠ x j ∧ x j ≠ x k ∧ x i ≠ x k := by
  have hpair_ne : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      x a + x b + x c = 0 → x a ≠ x b := by
    intro a b c hab hbc hac hsum hxab
    by_cases hxbc : x b = x c
    · obtain ⟨r, hr, hxr, htr⟩ := hspec.covers_triple a b c (List.mem_finRange a)
        (List.mem_finRange b) (List.mem_finRange c) hab hbc hac hxab hxbc
      exact hno_zero r hr htr (by linarith)
    · obtain ⟨r, hr, hxr, hdp⟩ := hspec.covers_dup a b (List.mem_finRange a)
        (List.mem_finRange b) hab hxab
      obtain ⟨d, hdeq⟩ := Option.isSome_iff_exists.mp hdp
      obtain ⟨_, hxd⟩ := (hspec.valid r hr).dup_spec d hdeq
      obtain ⟨q, hq, hxq⟩ := hspec.covers c (List.mem_finRange c)
      have hqne : q.rep ≠ r.rep := fun h => hxbc (by rw [← hxab, hxr, ← h, ← hxq])
      exact hno_dup ⟨r, hr, d, hdeq, q, hq, hqne, by linarith⟩
  intro i j k hij hjk hik hsum
  exact ⟨hpair_ne i j k hij hjk hik hsum,
    hpair_ne j k i hjk hik.symm hij.symm (by linarith),
    hpair_ne i k j hik hjk.symm hij (by linarith)⟩

/-- Correctness of the 4-linear decision tree for distinct-position Real 3SUM. -/
theorem eval_realThreeSum4Linear (n : ℕ) (x : Fin n → ℝ) :
    (realThreeSum4Linear n).eval (honestLinearOracle x) = true ↔ HasDistinctThreeSum x := by
  unfold realThreeSum4Linear
  by_cases hn : 3 ≤ n
  · simp only [hn, ↓reduceDIte, FreeM.eval_bind, eval_weakenLinear]
    set runs := compressedCoordRuns x
    obtain ⟨hspec, _, _⟩ := compressRuns_sorted_spec (by omega) x
    have hruns_le : runs.Pairwise fun r₁ r₂ =>
        (LinearQuery.coord r₁.rep).eval x ≤ (LinearQuery.coord r₂.rep).eval x :=
      hspec.pairwise_lt.imp fun h => le_of_lt (by simpa only [LinearQuery.eval_coord] using h)
    have hzero_ev := eval_searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs x hruns_le
    set pZero := searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs
    -- Case 1: three distinct indices equal to `0`.
    by_cases hz : pZero.eval (honestLinearOracle x) = true
    · simp only [hz, ↓reduceIte, FreeM.eval_pure, true_iff]
      obtain ⟨r, hr, htr, hxr0⟩ := hzero_ev.mp hz
      simp only [LinearQuery.eval_coord, LinearQuery.eval_zero, add_zero] at hxr0
      obtain ⟨a, b, c, hab, hbc, hac, hxa, hxb, hxc⟩ := (hspec.valid r hr).hasThree_spec htr
      exact ⟨a, b, c, hab, hbc, hac, by linarith⟩
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind]
      have hdup_ev := (checkDupRuns_spec x runs hspec.pairwise_lt runs).1
      set pDup := checkDupRuns runs runs
      -- Case 2: a duplicated value `a` plus a distinct-run witness `-2a`.
      by_cases hd : pDup.eval (honestLinearOracle x) = true
      · simp only [hd, ↓reduceIte, FreeM.eval_pure, true_iff]
        obtain ⟨r, hr, d, hdp, q, hq, hne, hsum⟩ := hdup_ev.mp hd
        obtain ⟨hdne, hxd⟩ := (hspec.valid r hr).dup_spec d hdp
        have hq_ne_d : q.rep ≠ d := by
          intro heq
          have hxrq : x q.rep = x r.rep := by rw [heq, hxd]
          obtain ⟨iq, hiq, rfl⟩ := List.mem_iff_getElem.mp hq
          obtain ⟨ir, hir, rfl⟩ := List.mem_iff_getElem.mp hr
          rcases lt_trichotomy iq ir with hlt | rfl | hgt
          · exact ne_of_lt (List.pairwise_iff_getElem.mp hspec.pairwise_lt iq ir hiq hir hlt) hxrq
          · exact hne rfl
          · exact ne_of_gt (List.pairwise_iff_getElem.mp hspec.pairwise_lt ir iq hir hiq hgt) hxrq
        exact ⟨r.rep, d, q.rep, hdne.symm, hq_ne_d.symm, hne.symm, by linarith⟩
      · -- Case 3: all solution triples must have three pairwise distinct values.
        simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte]
        have hno_same_val := no_equal_val_triple_of_no_zero_or_dup x runs hspec
          (fun r hr htr hxr0 => hz (hzero_ev.mpr ⟨r, hr, htr, by
            simp only [LinearQuery.eval_coord, LinearQuery.eval_zero, add_zero]
            exact hxr0⟩))
          (fun h => hd (hdup_ev.mpr h))
        by_cases hR : 3 ≤ runs.length
        · rw [dite_eq_left hR]
          exact (realThreeSum4Linear_case3_spec x runs hR hspec.pairwise_lt).1.trans
            (distinctThreeSum_case3_iff x runs hspec.pairwise_lt
              (fun a => hspec.covers a (List.mem_finRange a)) hno_same_val)
        · rw [dite_eq_right hR]
          simp only [FreeM.eval_pure, Bool.false_eq_true, false_iff]
          rintro ⟨i, j, k, hij, hjk, hik, hsum⟩
          obtain ⟨hxij, hxjk, hxik⟩ := hno_same_val i j k hij hjk hik hsum
          obtain ⟨ri, hri, hxi⟩ := hspec.covers i (List.mem_finRange i)
          obtain ⟨rj, hrj, hxj⟩ := hspec.covers j (List.mem_finRange j)
          obtain ⟨rk, hrk, hxk⟩ := hspec.covers k (List.mem_finRange k)
          have hne_ij : ri ≠ rj := fun h => hxij (by rw [hxi, hxj, h])
          have hne_jk : rj ≠ rk := fun h => hxjk (by rw [hxj, hxk, h])
          have hne_ik : ri ≠ rk := fun h => hxik (by rw [hxi, hxk, h])
          have hri' : ri ∈ runs.toFinset := List.mem_toFinset.mpr hri
          have hrj' : rj ∈ runs.toFinset := List.mem_toFinset.mpr hrj
          have hrk' : rk ∈ runs.toFinset := List.mem_toFinset.mpr hrk
          have hle := List.toFinset_card_le runs
          have h3 : 3 ≤ runs.toFinset.card := by finset_card
          omega
  · simp only [hn, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasDistinctThreeSum, not_exists]
    rintro i j k ⟨hij, hjk, hik, _⟩
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have h1 : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have h2 : j.val ≠ k.val := Fin.val_ne_of_ne hjk
    have h3 : i.val ≠ k.val := Fin.val_ne_of_ne hik
    omega

/-- Correctness of the 4-linear decision tree for unrestricted-universe integer 3SUM
(`Cslib.Algorithms.ThreeSum.HasSolution`). -/
theorem eval_realThreeSum4Linear_int (n : ℕ) (x : Fin n → ℤ) :
    (realThreeSum4Linear n).eval (honestLinearOracle fun i => (x i : ℝ)) = true ↔
      Cslib.Algorithms.ThreeSum.HasSolution x :=
  (eval_realThreeSum4Linear n (fun i => (x i : ℝ))).trans
    (hasSolution_iff_hasDistinctThreeSum_real x).symm

private lemma distinctThreeSum_countQueries_nat_le {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → ℝ) :
    (compressedCoordRuns x).length ≤ n ∧
    (realThreeSum4Linear n).countQueries (honestLinearOracle x) ≤
      (2 * n * logParam n + 3 * n) +
      (if 3 ≤ (compressedCoordRuns x).length then
        2 * n * (2 * logParam n + 1) +
        (2 * (gpDiffCount (compressedCoordRuns x).length
            (gpBlockSize (compressedCoordRuns x).length) - 1) +
          (compressedCoordRuns x).length *
            ((2 * gpGridSize (compressedCoordRuns x).length
                (gpBlockSize (compressedCoordRuns x).length) - 1) *
              (Nat.log 2 (gpBlockSize (compressedCoordRuns x).length *
                gpBlockSize (compressedCoordRuns x).length) + 3)))
      else 0) := by
  unfold realThreeSum4Linear
  simp only [hn3, ↓reduceDIte, FreeM.countQueries_bind, eval_weakenLinear,
    countQueries_weakenLinear]
  set runs := compressedCoordRuns x
  set R := runs.length
  obtain ⟨hspec, hruns_len, hruns_q⟩ := compressRuns_sorted_spec (by omega) x
  have hq_sort := countQueries_sortIndicesByLinear_le (fun i : Fin n => LinearQuery.coord i) x
  have hq_zero := countQueries_searchSortedFiltered_le (by decide : 1 + 0 ≤ 4)
    (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0) (fun r => r.hasThree)
    runs x
  have hq_dup := (checkDupRuns_spec x runs hspec.pairwise_lt runs).2
  have hlog_r : Nat.log 2 runs.length ≤ Nat.log 2 n := Nat.log_mono_right (b := 2) hruns_len
  have hq_zero' : (searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs).countQueries (honestLinearOracle x) ≤ Nat.log 2 n + 2 := by
    split_ifs at hq_zero <;> omega
  have hq_dup' : (checkDupRuns runs runs).countQueries (honestLinearOracle x) ≤
      n * (Nat.log 2 n + 2) :=
    hq_dup.trans (Nat.mul_le_mul hruns_len (by split_ifs <;> omega))
  have hpref := distinctThreeSum_prefix_nat_le hn3
  refine ⟨hruns_len, ?_⟩
  by_cases hz : (searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs).eval (honestLinearOracle x) = true
  · rw [ite_eq_left hz, FreeM.countQueries_pure]
    change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
      ((compressRuns (sortedCoordIndices x)).countQueries _ +
        ((searchSortedFiltered (by decide : 1 + 0 ≤ 4)
          (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
          (fun r => r.hasThree) runs).countQueries _ + 0)) ≤ _
    omega
  · rw [ite_eq_right hz, FreeM.countQueries_bind]
    by_cases hd : (checkDupRuns runs runs).eval (honestLinearOracle x) = true
    · rw [ite_eq_left hd, FreeM.countQueries_pure, add_zero]
      change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
        ((compressRuns (sortedCoordIndices x)).countQueries _ +
          ((searchSortedFiltered (by decide : 1 + 0 ≤ 4)
            (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
            (fun r => r.hasThree) runs).countQueries _ +
            (checkDupRuns runs runs).countQueries _)) ≤ _
      omega
    · rw [ite_eq_right hd]
      by_cases hR : 3 ≤ R
      · have hR' : 3 ≤ runs.length := hR
        rw [dite_eq_left hR', ite_eq_left hR]
        have hcase3 := (realThreeSum4Linear_case3_spec x runs hR' hspec.pairwise_lt).2
        have hclog_mR := clog_gpBlock_le (R := runs.length) (by omega) hruns_len
        have hm1 : 2 * n * Nat.clog 2 (gpDiffCount runs.length (gpBlockSize runs.length) + 1) ≤
            2 * n * (2 * logParam n + 1) := Nat.mul_le_mul_left (2 * n) hclog_mR
        change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
          ((compressRuns (sortedCoordIndices x)).countQueries _ +
            ((searchSortedFiltered (by decide : 1 + 0 ≤ 4)
              (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
              (fun r => r.hasThree) runs).countQueries _ +
              ((checkDupRuns runs runs).countQueries _ +
                (threeSumCase3Prog runs hR').countQueries _))) ≤
          (2 * n * logParam n + 3 * n) +
          (2 * n * (2 * logParam n + 1) +
            (2 * (gpDiffCount runs.length (gpBlockSize runs.length) - 1) +
              runs.length * ((2 * gpGridSize runs.length (gpBlockSize runs.length) - 1) *
                (Nat.log 2 (gpBlockSize runs.length * gpBlockSize runs.length) + 3))))
        omega
      · have hR' : ¬ (3 ≤ runs.length) := hR
        rw [dite_eq_right hR', ite_eq_right hR, FreeM.countQueries_pure, add_zero, add_zero]
        change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
          ((compressRuns (sortedCoordIndices x)).countQueries _ +
            ((searchSortedFiltered (by decide : 1 + 0 ≤ 4)
              (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
              (fun r => r.hasThree) runs).countQueries _ +
              (checkDupRuns runs runs).countQueries _)) ≤ _
        omega

/-- Subquadratic query bound for 4-linear distinct-position Real 3SUM:
at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeSum4Linear_le {n : ℕ} (x : Fin n → ℝ) :
    ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
      24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨hRn, htot_nat⟩ := distinctThreeSum_countQueries_nat_le hn3 x
    set R := (compressedCoordRuns x).length
    have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_ofNat]
    rw [hcast, real_rpow_three_halves]
    have hpref_r := distinctThreeSum_prefix_real_le hn3
    have hnn : 0 ≤ gpLogScaleReal n := by
      unfold gpLogScaleReal
      positivity
    by_cases hR3 : 3 ≤ R
    · simp only [hR3, ↓reduceIte] at htot_nat
      have htot_r : ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
          ((2 * n * logParam n + 3 * n : ℕ) : ℝ) +
          ((2 * n * (2 * logParam n + 1) : ℕ) : ℝ) +
          ((2 * (gpDiffCount R (gpBlockSize R) - 1) +
            R * ((2 * gpGridSize R (gpBlockSize R) - 1) *
              (Nat.log 2 (gpBlockSize R * gpBlockSize R) + 3)) : ℕ) : ℝ) := by
        have hc := (Nat.cast_le (α := ℝ)).mpr htot_nat
        simpa only [Nat.cast_add, add_assoc] using hc
      have ht1 := distinctThreeSum_case3_term1_real_le hn3
      have ht2 := distinctThreeSum_case3_term2_real_le hR3
      have hmonoR : gpLogScaleReal R ≤ gpLogScaleReal n := by
        have hRn' : (R : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hRn
        have hlog : Real.logb 2 ((R + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (Nat.cast_le.mpr (by omega : R + 2 ≤ n + 2))
        unfold gpLogScaleReal
        exact mul_le_mul (mul_le_mul hRn' (Real.sqrt_le_sqrt hRn') (Real.sqrt_nonneg _)
          (Nat.cast_nonneg n)) (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) (by positivity)
      unfold gpLogScaleReal at hpref_r ht1 ht2 hmonoR hnn
      linarith
    · simp only [hR3, ↓reduceIte, add_zero] at htot_nat
      have htot_r : ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
          ((2 * n * logParam n + 3 * n : ℕ) : ℝ) := Nat.cast_le.mpr htot_nat
      unfold gpLogScaleReal at hpref_r hnn
      linarith
  · unfold realThreeSum4Linear
    simp only [hn3, ↓reduceDIte, FreeM.countQueries_pure, Nat.cast_zero]
    have := one_le_sqrt_logb_add_two n
    positivity

end DistinctThreeSum

end Cslib.Query.ThreeSum
