/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time–space lower bounds for finding unique elements on `R`-way branching programs

This module proves unconditional quadratic time–space lower bounds `T · S = Ω(n²)` for the
multi-output **Unique Elements** problem on deterministic `R`-way multi-output branching programs
(`Cslib.BranchingPrograms.MultiOutputBranchingProgram`) and canonical multi-tape Turing machines
(`Turing.MultiTapeTM`), after [Beame1991] (journal version of [Beame1989]).

Given an input vector `x : Fin n → Fin R` with `2 ≤ n` and `n ≤ R`, a value `v : Fin R` is
*unique* (`IsUniqueVal x v`) when it occurs at exactly one coordinate `i : Fin n`. Unlike ordered
sorting ([BorodinCook1982], `BorodinCookSorting.lean`), the value-stream lower bounds below allow
the branching program or Turing machine to emit the unique values in **arbitrary order** and even
with repeated emissions (`∀ v, v ∈ out ↔ IsUniqueVal x v`), with no logarithmic factor loss.

## Scope and comparison with [Beame1991]

* This module formalizes the multi-output Unique Elements lower bound in three output conventions:
  1. **Arbitrary-order `Fin R` value stream** (`beame_uniqueElements_timeSpace_lower_bound`):
     `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3)` whenever `∀ x v, v ∈ P.eval x ↔ IsUniqueVal x v`.
  2. **Ordered `n`-bit uniqueness indicator** (`uniqueIndicator`,
     `beame_uniqueIndicator_timeSpace_lower_bound`):
     `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + Nat.clog 2 (n + 1) + 3)`.
  3. **Arbitrary-order `b`-bit aligned binary value stream** (`encodeValList`,
     `beame_bitStream_uniqueElements_timeSpace_lower_bound`):
     `n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 3)` for `R ≤ 2 ^ b`.
* Both bit-stream models lower directly from canonical `Turing.MultiTapeTM` via
  `Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime` [BorodinCook1982] (including
  explicit linear-space-parameter forms via `storageBoundBase` and `storageBoundExp`).
* The proof uses the uniform input distribution on `{0, …, n - 1} ⊆ Fin R`, a reverse-Markov tail
  bound `n ^ n ≤ 7 * |{y | n ≤ 4 * |uniqueIndices y|}|`, direct step-length induction on fixed
  query cylinders, and exponential elimination via `Real.add_one_le_exp`.
* Single-bit decision Element Distinctness and arbitrary-order sorting are not formalized here.

## Main definitions

* `Cslib.BranchingPrograms.countVal`: multiplicity of `v : Fin R` in `x : Fin n → Fin R`.
* `Cslib.BranchingPrograms.IsUniqueVal`: predicate `countVal x v = 1`.
* `Cslib.BranchingPrograms.uniqueVals`: finset of unique values of `x`.
* `Cslib.BranchingPrograms.uniqueIndices`: finset of coordinates carrying unique values.
* `Cslib.BranchingPrograms.uniqueIndicator`: `n`-bit list marking whether each coordinate is unique.
* `Cslib.BranchingPrograms.encodeValList`: flat little-endian `b`-bit encoding of a value list.

## Main results

* `Cslib.BranchingPrograms.beame_uniqueElements_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.beame_uniqueElements_sq_range_timeSpace_lower_bound`:
  arbitrary-order `R`-way branching-program lower bound `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3)`.
* `Cslib.BranchingPrograms.beame_uniqueIndicator_timeSpace_lower_bound`:
  `n`-bit indicator branching-program lower bound.
* `Cslib.BranchingPrograms.beame_bitStream_uniqueElements_timeSpace_lower_bound`:
  arbitrary-order `b`-bit value-stream branching-program lower bound.
* `Turing.MultiTapeTM.beame_uniqueIndicator_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueIndicator_linearSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueElements_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.beame_uniqueElements_linearSpace_lower_bound`:
  native `Turing.MultiTapeTM` time–space lower bounds.

## References

* [P. Beame, *A general sequential time-space tradeoff for finding unique elements*,
  STOC 1989][Beame1989].
* [P. Beame, *A general sequential time-space tradeoff for finding unique elements*,
  *SIAM J. Comput.* 20(2):270–277][Beame1991].
* [A. Borodin and S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*, *SIAM J. Comput.* 11(2):287–297][BorodinCook1982].
-/

public section

namespace Cslib.BranchingPrograms

open Finset Function
open scoped BigOperators

/-! ### Part 1: Unique-elements specifications and little-endian value-list encoding -/

/-- The multiplicity of value `v` in the input tuple `x : Fin n → Fin R`. -/
def countVal {n R : ℕ} (x : Fin n → Fin R) (v : Fin R) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = v).card

@[simp]
theorem countVal_def {n R : ℕ} (x : Fin n → Fin R) (v : Fin R) :
    countVal x v = (Finset.univ.filter fun i : Fin n => x i = v).card := by
  unfold countVal
  rfl

/-- Value `v` is *unique* in `x` when it appears at exactly one coordinate of `x`. -/
def IsUniqueVal {n R : ℕ} (x : Fin n → Fin R) (v : Fin R) : Prop :=
  countVal x v = 1

instance instDecidableIsUniqueVal {n R : ℕ} (x : Fin n → Fin R) (v : Fin R) :
    Decidable (IsUniqueVal x v) :=
  inferInstanceAs (Decidable (countVal x v = 1))

theorem isUniqueVal_iff_existsUnique {n R : ℕ} {x : Fin n → Fin R} {v : Fin R} :
    IsUniqueVal x v ↔ ∃! i : Fin n, x i = v := by
  simp only [IsUniqueVal, countVal, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The finset of all values appearing exactly once in `x`. -/
def uniqueVals {n R : ℕ} (x : Fin n → Fin R) : Finset (Fin R) :=
  Finset.univ.filter (IsUniqueVal x)

@[simp]
theorem mem_uniqueVals {n R : ℕ} {x : Fin n → Fin R} {v : Fin R} :
    v ∈ uniqueVals x ↔ IsUniqueVal x v := by
  simp [uniqueVals]

/-- The finset of coordinates `i : Fin n` whose value `x i` appears uniquely in `x`. -/
def uniqueIndices {n R : ℕ} (x : Fin n → Fin R) : Finset (Fin n) :=
  Finset.univ.filter fun i => IsUniqueVal x (x i)

@[simp]
theorem mem_uniqueIndices {n R : ℕ} {x : Fin n → Fin R} {i : Fin n} :
    i ∈ uniqueIndices x ↔ ∀ j : Fin n, x j = x i → j = i := by
  simp only [uniqueIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    isUniqueVal_iff_existsUnique]
  exact ⟨fun ⟨k, hk, huniq⟩ j hj => (huniq j hj).trans (huniq i rfl).symm,
    fun h => ⟨i, rfl, h⟩⟩

theorem card_uniqueVals_eq_card_uniqueIndices {n R : ℕ} (x : Fin n → Fin R) :
    (uniqueVals x).card = (uniqueIndices x).card := by
  refine (Finset.card_bij (fun i _ => x i) ?_ ?_ ?_).symm
  · intro i hi
    simp only [mem_uniqueVals, isUniqueVal_iff_existsUnique]
    exact ⟨i, rfl, (mem_uniqueIndices.mp hi)⟩
  · intro i₁ hi₁ i₂ _ heq
    exact (mem_uniqueIndices.mp hi₁ i₂ heq.symm).symm
  · intro v hv
    obtain ⟨i, hi, huniq⟩ := isUniqueVal_iff_existsUnique.mp (mem_uniqueVals.mp hv)
    exact ⟨i, mem_uniqueIndices.mpr fun j hj => huniq j (hj.trans hi), hi⟩

/-- Ordered `n`-bit indicator vector: entry `i` is `true` iff `x i` occurs uniquely in `x`. -/
def uniqueIndicator {n R : ℕ} (x : Fin n → Fin R) : List Bool :=
  List.ofFn fun i : Fin n => decide (IsUniqueVal x (x i))

@[simp]
theorem length_uniqueIndicator {n R : ℕ} (x : Fin n → Fin R) :
    (uniqueIndicator x).length = n := by
  simp [uniqueIndicator]

@[simp]
theorem getElem_uniqueIndicator {n R : ℕ} (x : Fin n → Fin R) (i : ℕ) (hi : i < n) :
    (uniqueIndicator x)[i]'(by
        rw [length_uniqueIndicator]
        exact hi) =
      decide (IsUniqueVal x (x ⟨i, hi⟩)) := by
  simp [uniqueIndicator]

/-- Encode a list of values in `Fin R` as a flat little-endian `b`-bit-per-value bit stream. -/
def encodeValList {R : ℕ} (b : ℕ) (L : List (Fin R)) : List Bool :=
  L.flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val

@[simp]
theorem encodeValList_nil {R : ℕ} (b : ℕ) :
    encodeValList (R := R) b [] = [] := by
  unfold encodeValList
  rfl

@[simp]
theorem encodeValList_cons {R : ℕ} (b : ℕ) (a : Fin R) (L : List (Fin R)) :
    encodeValList b (a :: L) =
      (List.ofFn fun r : Fin b => a.val.testBit r.val) ++ encodeValList b L := by
  unfold encodeValList
  rfl

theorem length_encodeValList {R : ℕ} (b : ℕ) (L : List (Fin R)) :
    (encodeValList b L).length = L.length * b := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-! ### Part 2: Little-endian bit decoding and aligned complete words -/

private def decodeBitsLE : List Bool → ℕ
  | [] => 0
  | bit :: rest => (if bit then 1 else 0) + 2 * decodeBitsLE rest

private theorem decodeBitsLE_ofFn_testBit (m : ℕ) :
    ∀ b : ℕ, m < 2 ^ b → decodeBitsLE (List.ofFn fun r : Fin b => m.testBit r.val) = m
  | 0, hm => by
    simp only [pow_zero] at hm
    simp only [List.ofFn_zero, decodeBitsLE]
    omega
  | b + 1, hm => by
    rw [List.ofFn_succ, decodeBitsLE]
    have hdiv : m / 2 < 2 ^ b := by
      have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
      omega
    have hrec := decodeBitsLE_ofFn_testBit (m / 2) b hdiv
    have hshift : (List.ofFn fun r : Fin b => m.testBit r.succ.val) =
        List.ofFn fun r : Fin b => (m / 2).testBit r.val := by
      congr 1 with r
      exact Nat.testBit_succ m r.val
    rw [hshift, hrec, Fin.val_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [h0]
      omega
    · simp [h1]
      omega

private theorem slice_encodeValList {R : ℕ} {b : ℕ} (L : List (Fin R)) (j : ℕ)
    (hj : j < L.length) :
    ((encodeValList b L).drop (j * b)).take b =
      List.ofFn fun r : Fin b => (L[j]'hj).val.testBit r.val := by
  induction L generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons a L ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, encodeValList_cons, List.getElem_cons_zero]
      rw [List.take_left' (by simp)]
    | succ j =>
      have hj' : j < L.length := Nat.lt_of_succ_lt_succ hj
      simp only [encodeValList_cons, List.getElem_cons_succ, Nat.succ_mul]
      have hlen0 : (List.ofFn fun r : Fin b => a.val.testBit r.val).length = b :=
        List.length_ofFn
      have hle : (List.ofFn fun r : Fin b => a.val.testBit r.val).length ≤ b + j * b := by
        rw [hlen0]
        exact Nat.le_add_right b (j * b)
      rw [Nat.add_comm (j * b) b, List.drop_append,
        List.drop_eq_nil_of_le hle, List.nil_append, hlen0, Nat.add_sub_cancel_left]
      exact ih j hj'

/-- Extract all complete `b`-bit little-endian words aligned to offset `offMod` inside `bits`. -/
private def alignedChunks (b : ℕ) (hb : 1 ≤ b) (bits : List Bool) : List ℕ :=
  if _hlen : b ≤ bits.length then
    decodeBitsLE (bits.take b) :: alignedChunks b hb (bits.drop b)
  else []
termination_by bits.length
decreasing_by
  rw [List.length_drop]
  exact Nat.sub_lt (Nat.lt_of_lt_of_le hb ‹_›) hb

private theorem mem_alignedChunks_of_slice {b : ℕ} (hb : 1 ≤ b) (bits : List Bool) (m : ℕ)
    (hm : (m + 1) * b ≤ bits.length) :
    decodeBitsLE ((bits.drop (m * b)).take b) ∈ alignedChunks b hb bits := by
  induction m generalizing bits with
  | zero =>
    unfold alignedChunks
    rw [dite_eq_left (by simpa using hm)]
    simp
  | succ m ih =>
    have hle : b ≤ bits.length := by
      have : b ≤ (m + 1 + 1) * b := Nat.le_mul_of_pos_left b (by omega)
      omega
    unfold alignedChunks
    rw [dite_eq_left hle]
    refine List.mem_cons_of_mem _ ?_
    have hm' : (m + 1) * b ≤ (bits.drop b).length := by
      rw [List.length_drop]
      have : (m + 1 + 1) * b = b + (m + 1) * b := by ring
      omega
    have hdrop : (bits.drop b).drop (m * b) = bits.drop ((m + 1) * b) := by
      rw [List.drop_drop, show b + m * b = (m + 1) * b by ring]
    simpa only [hdrop] using ih (bits.drop b) hm'

private def alignedWords (b : ℕ) (hb : 1 ≤ b) (offMod : Fin b) (bits : List Bool) : List ℕ :=
  alignedChunks b hb (bits.drop ((b - offMod.val) % b))

/-! ### Part 3: Local phase stepping for `MultiOutputBranchingProgram` -/

private def stepState {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (st : Fin P.size × Bool) : Fin P.size × Bool :=
  if st.2 then st
  else match P.nodes.stepOf st.1 with
    | .sink _ => (st.1, true)
    | .branch i _ next => (next (x i), false)

private def stepOut {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (st : Fin P.size × Bool) : List Out :=
  if st.2 then []
  else match P.nodes.stepOf st.1 with
    | .sink out => out
    | .branch i em _ => em (x i)

private def runState {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (st : Fin P.size × Bool) : ℕ → Fin P.size × Bool
  | 0 => st
  | t + 1 => runState P x (stepState P x st) t

private def runEmit {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (st : Fin P.size × Bool) : ℕ → List Out
  | 0 => []
  | t + 1 => stepOut P x st ++ runEmit P x (stepState P x st) t

private theorem runEmit_done {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (v : Fin P.size) : ∀ t : ℕ, runEmit P x (v, true) t = []
  | 0 => rfl
  | t + 1 => by simp [runEmit, stepOut, stepState, runEmit_done P x v t]

private theorem runState_add {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (st : Fin P.size × Bool) (t₁ t₂ : ℕ) :
    runState P x st (t₁ + t₂) = runState P x (runState P x st t₁) t₂ := by
  induction t₁ generalizing st with
  | zero => simp [runState]
  | succ t₁ ih => simp [Nat.succ_add, runState, ih]

private theorem runEmit_add {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (st : Fin P.size × Bool) (t₁ t₂ : ℕ) :
    runEmit P x st (t₁ + t₂) = runEmit P x st t₁ ++ runEmit P x (runState P x st t₁) t₂ := by
  induction t₁ generalizing st with
  | zero => simp [runEmit, runState]
  | succ t₁ ih => simp [Nat.succ_add, runEmit, runState, ih, List.append_assoc]

private theorem runEmit_eq_eval_of_ge {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) : ∀ (t : ℕ) (v : Fin P.size),
      P.nodes.evalTime x v + 1 ≤ t → runEmit P x (v, false) t = P.nodes.eval x v
  | 0, _, h => by omega
  | t + 1, v, h => by
    rw [runEmit]
    cases hst : P.nodes.stepOf v with
    | sink out =>
      rw [(P.nodes.eval_of_stepOf_sink x hst).1]
      simp [stepOut, stepState, hst, runEmit_done]
    | branch i em next =>
      obtain ⟨he, ht⟩ := P.nodes.eval_of_stepOf_branch x hst
      rw [he]
      rw [ht] at h
      simp only [stepOut, stepState, hst, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (em (x i) ++ ·)
        (runEmit_eq_eval_of_ge P x t (next (x i)) (Nat.le_of_succ_le_succ h))

private theorem runEmit_mul_eq_flatMap {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) (st : Fin P.size × Bool) (q : ℕ) : ∀ r : ℕ,
      runEmit P x st (r * q) =
        (List.finRange r).flatMap fun p => runEmit P x (runState P x st (p.val * q)) q
  | 0 => by simp [runEmit]
  | r + 1 => by
    rw [show (r + 1) * q = q + r * q by ring, runEmit_add, List.finRange_succ,
      List.flatMap_cons, List.flatMap_map]
    congr 1
    · simp [runState]
    · rw [runEmit_mul_eq_flatMap P x (runState P x st q) q r]
      congr 1 with p
      simp [← runState_add, show q + p.val * q = (p.val + 1) * q by ring]

private theorem le_time_of_distinguishes_id_update {n R T : ℕ} {Out : Type*}
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (hT : P.RunsInTime T)
    (hdist : ∀ i₀ i₁ : Fin n, i₀ ≠ i₁ →
      P.eval (fun i => Fin.castLE hnR i) ≠
        P.eval (Function.update (fun i => Fin.castLE hnR i) i₀ (Fin.castLE hnR i₁))) :
    n ≤ T := by
  let x₀ : Fin n → Fin R := fun i => Fin.castLE hnR i
  by_contra hlt
  have hcard : (P.nodes.queriedCoords x₀ P.start).card < n :=
    (P.nodes.card_queriedCoords_le x₀ P.start).trans_lt ((hT x₀).trans_lt (Nat.lt_of_not_ge hlt))
  have hne : (Finset.univ \ P.nodes.queriedCoords x₀ P.start).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_not : i₀ ∉ P.nodes.queriedCoords x₀ P.start := (Finset.mem_sdiff.mp hi₀).2
  have hex : ∃ i₁ : Fin n, i₀ ≠ i₁ := by
    by_cases h0 : i₀.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by
        simp only [Fin.ext_iff] at h
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by
        simp only [Fin.ext_iff] at h
        omega⟩
  obtain ⟨i₁, hne01⟩ := hex
  apply hdist i₀ i₁ hne01
  symm
  exact P.nodes.eval_eq_of_eq_on_queriedCoords P.start fun j hj =>
    Function.update_of_ne (fun h => by
      subst h
      exact hi₀_not hj) _ x₀

/-! ### Part 4: Uniform input expectation, reverse Markov, and exponential elimination -/

private def embed {n R : ℕ} (hnR : n ≤ R) (y : Fin n → Fin n) : Fin n → Fin R :=
  fun i => Fin.castLE hnR (y i)

private theorem isUniqueVal_embed_iff {n R : ℕ} (hnR : n ≤ R) (y : Fin n → Fin n) (v : Fin n) :
    IsUniqueVal (embed hnR y) (Fin.castLE hnR v) ↔ IsUniqueVal y v := by
  simp only [IsUniqueVal, countVal]
  have hcard : (Finset.univ.filter fun i : Fin n =>
      embed hnR y i = Fin.castLE hnR v).card =
      (Finset.univ.filter fun i : Fin n => y i = v).card := by
    refine Finset.card_bij (fun i _ => i) ?_ (fun _ _ _ _ h => h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, embed, Fin.ext_iff,
        Fin.val_castLE] at hi ⊢
      exact hi
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp only [embed, hi]⟩, rfl⟩
  rw [hcard]

private theorem sum_card_uniqueIndices (n : ℕ) :
    (∑ y : Fin n → Fin n, (uniqueIndices y).card) = n ^ 2 * (n - 1) ^ (n - 1) := by
  classical
  have hswap : (∑ y : Fin n → Fin n, (uniqueIndices y).card) =
      ∑ i : Fin n, (Finset.univ.filter fun y : Fin n → Fin n => i ∈ uniqueIndices y).card := by
    have h1 : ∀ y : Fin n → Fin n, (uniqueIndices y).card =
        ∑ i : Fin n, if i ∈ uniqueIndices y then 1 else 0 := by
      intro y
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_eq_sum_ones]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [hswap]
  have hsingle : ∀ i : Fin n,
      (Finset.univ.filter fun y : Fin n → Fin n => i ∈ uniqueIndices y).card =
        n * (n - 1) ^ (n - 1) := by
    intro i
    let e : {y : Fin n → Fin n // i ∈ uniqueIndices y} ≃
        (v : Fin n) × ({j : Fin n // j ≠ i} → {w : Fin n // w ≠ v}) :=
      { toFun := fun ⟨y, hy⟩ =>
          ⟨y i, fun ⟨j, hji⟩ => ⟨y j, fun h => hji (mem_uniqueIndices.mp hy j h)⟩⟩
        invFun := fun ⟨v, f⟩ =>
          ⟨fun j => if hj : j = i then v else (f ⟨j, hj⟩).val,
            mem_uniqueIndices.mpr fun j hj => by
              by_cases hji : j = i
              · exact hji
              · exfalso
                simp only [hji, ↓reduceDIte] at hj
                exact (f ⟨j, hji⟩).property hj⟩
        left_inv := fun ⟨y, _⟩ => by
          ext j
          by_cases hji : j = i <;> simp [hji]
        right_inv := fun ⟨v, f⟩ => by
          have hmk : ∀ (a : Fin n) (_ha : a = v)
              (g : {j : Fin n // j ≠ i} → {w : Fin n // w ≠ a}),
              (∀ j : {j : Fin n // j ≠ i}, (g j).val = (f j).val) →
              (⟨a, g⟩ : (v : Fin n) × ({j : Fin n // j ≠ i} → {w : Fin n // w ≠ v})) =
                ⟨v, f⟩ := by
            rintro a rfl g hg
            congr 1
            funext j
            exact Subtype.ext (hg j)
          exact hmk _ (dite_eq_left rfl) _ fun ⟨j, hji⟩ => by simp [hji] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
    have hsub : ∀ v : Fin n, Fintype.card {w : Fin n // w ≠ v} = n - 1 := by
      intro v
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    simp only [Fintype.card_fun, hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  simp_rw [hsingle]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem four_mul_pow_le_eleven_mul_pow {n : ℕ} (hn2 : 2 ≤ n) :
    4 * n ^ (n - 1) ≤ 11 * (n - 1) ^ (n - 1) := by
  have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hstep : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((n - 1 : ℕ) : ℝ)) := by
    have hsplit : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 / ((n - 1 : ℕ) : ℝ) + 1 := by
      have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : n = (n - 1) + 1 := by omega
        exact_mod_cast this
      rw [hn_eq, add_div, div_self hm_pos.ne', add_comm]
    rw [hsplit]
    exact Real.add_one_le_exp _
  have hpow : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) ≤ Real.exp 1 := by
    calc ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)
        ≤ (Real.exp (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) hstep _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_natCast_mul]
      _ = Real.exp 1 := by rw [mul_one_div_cancel hm_pos.ne']
  have he : Real.exp 1 ≤ (11 : ℝ) / 4 := by linarith [Real.exp_one_lt_d9]
  have hmul : (n : ℝ) ^ (n - 1) ≤ ((11 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by
    rw [div_pow] at hpow
    exact (div_le_iff₀ (pow_pos hm_pos _)).mp (hpow.trans he)
  have hreal : (4 : ℝ) * (n : ℝ) ^ (n - 1) ≤ (11 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - 1) := by linarith
  exact_mod_cast hreal

private def goodInputs (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun y => n ≤ 4 * (uniqueIndices y).card

private theorem pow_le_seven_mul_card_goodInputs {n : ℕ} (hn2 : 2 ≤ n) :
    n ^ n ≤ 7 * (goodInputs n).card := by
  set G := goodInputs n
  have hsum_le : 4 * (∑ y : Fin n → Fin n, (uniqueIndices y).card) ≤
      n * (n ^ n - G.card) + 4 * n * G.card := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin n → Fin n => n ≤ 4 * (uniqueIndices y).card)]
    have h1 : ∑ y ∈ G, 4 * (uniqueIndices y).card ≤ 4 * n * G.card := by
      calc ∑ y ∈ G, 4 * (uniqueIndices y).card
          ≤ ∑ _y ∈ G, 4 * n := Finset.sum_le_sum fun y _ =>
            Nat.mul_le_mul_left 4 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        _ = 4 * n * G.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin n => ¬ n ≤ 4 * (uniqueIndices y).card),
        4 * (uniqueIndices y).card ≤ n * (n ^ n - G.card) := by
      have hGdef : Finset.univ.filter (fun y : Fin n → Fin n =>
          n ≤ 4 * (uniqueIndices y).card) = G := rfl
      have hcard_c : (Finset.univ.filter (fun y : Fin n → Fin n =>
          ¬ n ≤ 4 * (uniqueIndices y).card)).card = n ^ n - G.card := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n → Fin n)))
          (p := fun y => n ≤ 4 * (uniqueIndices y).card)
        rw [hGdef, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
        omega
      calc _ ≤ ∑ _y ∈ Finset.univ.filter (fun y : Fin n → Fin n =>
              ¬ n ≤ 4 * (uniqueIndices y).card), n :=
            Finset.sum_le_sum fun y hy =>
              Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2)
        _ = n * (n ^ n - G.card) := by rw [Finset.sum_const, smul_eq_mul, hcard_c, mul_comm]
    have hGdef : Finset.univ.filter (fun y : Fin n → Fin n =>
        n ≤ 4 * (uniqueIndices y).card) = G := rfl
    rw [hGdef]
    linarith
  rw [sum_card_uniqueIndices] at hsum_le
  have hG_le : G.card ≤ n ^ n := by
    calc G.card ≤ (Finset.univ : Finset (Fin n → Fin n)).card := Finset.card_le_univ _
      _ = n ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hrat := four_mul_pow_le_eleven_mul_pow hn2
  have h16 : 16 * n ^ (n + 1) ≤ 11 * (4 * (n ^ 2 * (n - 1) ^ (n - 1))) := by
    have hpow : n ^ (n + 1) = n ^ 2 * n ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    calc 16 * (n ^ 2 * n ^ (n - 1)) = 4 * n ^ 2 * (4 * n ^ (n - 1)) := by ring
      _ ≤ 4 * n ^ 2 * (11 * (n - 1) ^ (n - 1)) := Nat.mul_le_mul_left _ hrat
      _ = 11 * (4 * (n ^ 2 * (n - 1) ^ (n - 1))) := by ring
  have hlin : n * (n ^ n - G.card) + 4 * n * G.card = n ^ (n + 1) + 3 * n * G.card := by
    zify [hG_le]
    ring
  have hcomb : 16 * n ^ (n + 1) ≤ 11 * (n ^ (n + 1) + 3 * n * G.card) :=
    h16.trans ((Nat.mul_le_mul_left 11 hsum_le).trans_eq (congrArg (11 * ·) hlin))
  have h5 : n * (5 * n ^ n) ≤ n * (33 * G.card) := by
    have : n ^ (n + 1) = n * n ^ n := by rw [pow_succ, mul_comm]
    linarith
  have h5' : 5 * n ^ n ≤ 33 * G.card := Nat.le_of_mul_le_mul_left h5 (by omega)
  omega

/-- Pure `Real.add_one_le_exp` elimination: `n ^ d ≤ 2 ^ M * (n - k) ^ d` implies
`k * d ≤ n * M`. -/
private theorem mul_le_mul_of_pow_le_two_pow_mul_sub_pow {n k d M : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hcnt : n ^ d ≤ 2 ^ M * (n - k) ^ d) :
    k * d ≤ n * M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub_nonneg : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) := by positivity
  have hstep : ((n - k : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (-(k : ℝ) / (n : ℝ)) := by
    have heq : ((n - k : ℕ) : ℝ) / (n : ℝ) = -(k : ℝ) / (n : ℝ) + 1 := by
      rw [Nat.cast_sub hk]
      field_simp [hn_pos.ne']
      ring
    rw [heq]
    exact Real.add_one_le_exp _
  have hpow : (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ d ≤ Real.exp (-((k * d : ℕ) : ℝ) / (n : ℝ)) := by
    calc (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ d
        ≤ (Real.exp (-(k : ℝ) / (n : ℝ))) ^ d := pow_le_pow_left₀ hsub_nonneg hstep d
      _ = Real.exp ((d : ℝ) * (-(k : ℝ) / (n : ℝ))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (-((k * d : ℕ) : ℝ) / (n : ℝ)) := by
          push_cast
          ring_nf
  have hcnt_r : (n : ℝ) ^ d ≤ (2 : ℝ) ^ M * ((n - k : ℕ) : ℝ) ^ d := by exact_mod_cast hcnt
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M * Real.exp (-((k * d : ℕ) : ℝ) / (n : ℝ)) := by
    have hdiv : (1 : ℝ) ≤ (2 : ℝ) ^ M * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ d := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ hnd_pos, one_mul]
      exact hcnt_r
    exact hdiv.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hexp_le : Real.exp (((k * d : ℕ) : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ M := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (((k * d : ℕ) : ℝ) / (n : ℝ))).le
    rw [mul_one, mul_left_comm, ← Real.exp_add] at hmul
    have hzero : ((k * d : ℕ) : ℝ) / (n : ℝ) + -((k * d : ℕ) : ℝ) / (n : ℝ) = 0 := by ring
    rwa [hzero, Real.exp_zero, mul_one] at hmul
  have h2e : (2 : ℝ) ^ M ≤ Real.exp (M : ℝ) := by
    calc (2 : ℝ) ^ M ≤ (Real.exp 1) ^ M :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) M
      _ = Real.exp ((M : ℝ) * 1) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (M : ℝ) := by rw [mul_one]
  have harg : ((k * d : ℕ) : ℝ) / (n : ℝ) ≤ (M : ℝ) :=
    Real.exp_le_exp.mp (hexp_le.trans h2e)
  have hreal : ((k * d : ℕ) : ℝ) ≤ ((n * M : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, mul_comm] using (div_le_iff₀ hn_pos).mp harg
  exact_mod_cast hreal

/-! ### Part 5: Cylinder counting lemmas (Models 1 & 2) -/

private def cylinder {n : ℕ} (S : Finset (Fin n)) (assign : Fin n → Fin n) :
    Finset (Fin n → Fin n) :=
  Finset.univ.filter fun y => ∀ i ∈ S, y i = assign i

private theorem cylinder_exp_rebalance {n m a k d c : ℕ}
    (hcard : c ≤ n ^ a * (n - k) ^ (m - a)) (hda : d + a ≤ m) :
    c * n ^ d ≤ n ^ m * (n - k) ^ d := by
  set e := m - a - d
  have hsplit : m - a = d + e := by omega
  have hsum_exp : a + d + e = m := by omega
  calc c * n ^ d
      ≤ n ^ a * (n - k) ^ (d + e) * n ^ d := by
        rw [← hsplit]
        exact Nat.mul_le_mul_right _ hcard
    _ = n ^ (a + d) * (n - k) ^ e * (n - k) ^ d := by
        rw [pow_add (n - k) d e, pow_add n a d]
        ring
    _ ≤ n ^ (a + d) * n ^ e * (n - k) ^ d :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le n k) e))
    _ = n ^ m * (n - k) ^ d := by
        rw [← pow_add, hsum_exp]

private theorem card_sigma_emb_fun {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] :
    Fintype.card (Σ j : α ↪ β, ({b : β // b ∉ Set.range j} → γ)) =
      (Fintype.card β).descFactorial (Fintype.card α) *
        (Fintype.card γ) ^ (Fintype.card β - Fintype.card α) := by
  classical
  rw [Fintype.card_sigma]
  have hterm : ∀ j : α ↪ β,
      Fintype.card ({b : β // b ∉ Set.range j} → γ) =
        (Fintype.card γ) ^ (Fintype.card β - Fintype.card α) := fun j => by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_range j]
  trans ∑ _j : α ↪ β, (Fintype.card γ) ^ (Fintype.card β - Fintype.card α)
  · refine Finset.sum_congr rfl fun j _ => ?_
    convert hterm j
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, smul_eq_mul]

private theorem uniqueVal_mem_compl_of_not_assigned {n : ℕ}
    {S : Finset (Fin n)} {assign : Fin n → Fin n} {U : Finset (Fin n)}
    {y : Fin n → Fin n} (hyC : y ∈ cylinder S assign)
    (hyU : ∀ u ∈ U, IsUniqueVal y u) {u : Fin n}
    (hu : u ∈ U \ U.filter fun u => ∃ i ∈ S, assign i = u) :
    ∃! t : {t : Fin n // t ∈ (Finset.univ \ S : Finset (Fin n))}, y t.val = u := by
  have ⟨huU, huNot1⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨i, hi, huniq⟩ := isUniqueVal_iff_existsUnique.mp (hyU u huU)
  have hiT : i ∈ (Finset.univ \ S : Finset (Fin n)) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS => huNot1 ?_⟩
    exact Finset.mem_filter.mpr
      ⟨huU, i, hiS, ((Finset.mem_filter.mp hyC).2 i hiS).symm.trans hi⟩
  exact ⟨⟨i, hiT⟩, hi, fun t ht => Subtype.ext (huniq t.val ht)⟩

private theorem heq_subtype_fun_apply {α β γ : Type*} {p : α → β → Prop}
    {a₁ a₂ : α} {f₁ : {b : β // p a₁ b} → γ} {f₂ : {b : β // p a₂ b} → γ}
    (ha : a₁ = a₂) (hf : HEq f₁ f₂) (b : β) (hb₁ : p a₁ b) (hb₂ : p a₂ b) :
    f₁ ⟨b, hb₁⟩ = f₂ ⟨b, hb₂⟩ := by
  subst ha
  cases eq_of_heq hf
  rfl

private theorem card_cylinder_all_unique_vals_descFactorial_le {n k : ℕ}
    (S : Finset (Fin n)) (assign : Fin n → Fin n) (U : Finset (Fin n)) (hUk : U.card = k) :
    ((cylinder S assign).filter fun y => ∀ u ∈ U, IsUniqueVal y u).card ≤
      (Finset.univ \ S : Finset (Fin n)).card.descFactorial
        (U \ U.filter fun u => ∃ i ∈ S, assign i = u).card *
      (n - k) ^ ((Finset.univ \ S : Finset (Fin n)).card -
        (U \ U.filter fun u => ∃ i ∈ S, assign i = u).card) := by
  classical
  set A := (cylinder S assign).filter fun y => ∀ u ∈ U, IsUniqueVal y u
  set T : Finset (Fin n) := Finset.univ \ S
  set U₁ : Finset (Fin n) := U.filter fun u => ∃ i ∈ S, assign i = u
  set U₀ : Finset (Fin n) := U \ U₁
  have hfind : ∀ y ∈ A, ∀ u ∈ U₀, ∃! t : T, y t.val = u := fun y hy _ hu =>
    uniqueVal_mem_compl_of_not_assigned (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2 hu
  let embOf (y : {y // y ∈ A}) : {u // u ∈ U₀} ↪ {t // t ∈ T} :=
    { toFun := fun u => Classical.choose (hfind y.val y.property u.val u.property)
      inj' := fun u₁ u₂ heq => Subtype.ext <|
        (Classical.choose_spec (hfind y.val y.property u₁.val u₁.property)).1.symm.trans <|
          (congrArg (fun t : T => y.val t.val) heq).trans
            (Classical.choose_spec (hfind y.val y.property u₂.val u₂.property)).1 }
  let φ (y : {y // y ∈ A}) :
      Σ j : ({u // u ∈ U₀} ↪ {t // t ∈ T}),
        ({t : {t // t ∈ T} // t ∉ Set.range j} → {w : Fin n // w ∈ (Finset.univ \ U)}) :=
    ⟨embOf y, fun t => ⟨y.val t.val.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
      have ⟨hyC, hyU⟩ := Finset.mem_filter.mp y.property
      have huniq := isUniqueVal_iff_existsUnique.mp (hyU (y.val t.val.val) hmem)
      by_cases h1 : y.val t.val.val ∈ U₁
      · obtain ⟨_, i, hiS, hia⟩ := Finset.mem_filter.mp h1
        have hyi : y.val i = y.val t.val.val := ((Finset.mem_filter.mp hyC).2 i hiS).trans hia
        obtain ⟨_, _, hk⟩ := huniq
        have heq : i = t.val.val := (hk i hyi).trans (hk t.val.val rfl).symm
        exact (Finset.mem_sdiff.mp t.val.property).2 (heq ▸ hiS)
      · have hu0 : y.val t.val.val ∈ U₀ := Finset.mem_sdiff.mpr ⟨hmem, h1⟩
        exact t.property ⟨⟨y.val t.val.val, hu0⟩,
          ((Classical.choose_spec (hfind y.val y.property _ hu0)).2 t.val rfl).symm⟩⟩⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ heq
    have hj : embOf y₁ = embOf y₂ := congrArg Sigma.fst heq
    have hrest : HEq (φ y₁).2 (φ y₂).2 := (Sigma.ext_iff.mp heq).2
    apply Subtype.ext
    funext i
    by_cases hiS : i ∈ S
    · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp y₁.property).1).2 i hiS).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp y₂.property).1).2 i hiS).symm
    · have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
      by_cases hrg : (⟨i, hiT⟩ : T) ∈ Set.range (embOf y₁)
      · obtain ⟨u, hu⟩ := hrg
        have hch1 : (Classical.choose (hfind y₁.val y₁.property u.val u.property)).val = i :=
          congrArg Subtype.val hu
        have hch2 : (Classical.choose (hfind y₂.val y₂.property u.val u.property)).val = i :=
          congrArg Subtype.val (hj ▸ hu)
        have h1 : y₁.val i = u.val :=
          hch1 ▸ (Classical.choose_spec (hfind y₁.val y₁.property u.val u.property)).1
        have h2 : y₂.val i = u.val :=
          hch2 ▸ (Classical.choose_spec (hfind y₂.val y₂.property u.val u.property)).1
        exact h1.trans h2.symm
      · exact congrArg Subtype.val
          (heq_subtype_fun_apply (p := fun (j : {u // u ∈ U₀} ↪ {t // t ∈ T}) (t : T) =>
            t ∉ Set.range j) hj hrest ⟨i, hiT⟩ hrg (hj ▸ hrg))
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_coe, card_sigma_emb_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hUk]
    at hcard
  exact hcard

private theorem card_cylinder_all_unique_vals_le {n k d : ℕ}
    (S : Finset (Fin n)) (assign : Fin n → Fin n) (U : Finset (Fin n))
    (hUk : U.card = k) (hd : d + k ≤ n - S.card) :
    ((cylinder S assign).filter fun y => ∀ u ∈ U, IsUniqueVal y u).card * n ^ d ≤
      n ^ (n - S.card) * (n - k) ^ d := by
  set T : Finset (Fin n) := Finset.univ \ S
  set U₀ : Finset (Fin n) := U \ U.filter fun u => ∃ i ∈ S, assign i = u
  have hTm : T.card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hU₀_le : U₀.card ≤ k := by
    rw [← hUk]
    exact Finset.card_le_card Finset.sdiff_subset
  have hstep1 : ((cylinder S assign).filter fun y => ∀ u ∈ U, IsUniqueVal y u).card ≤
      n ^ U₀.card * (n - k) ^ (n - S.card - U₀.card) := by
    refine (card_cylinder_all_unique_vals_descFactorial_le S assign U hUk).trans ?_
    rw [hTm]
    exact Nat.mul_le_mul_right _
      ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n S.card) _))
  exact cylinder_exp_rebalance hstep1 (by omega)

private theorem card_biUnion_mul_le {α ι : Type*} [DecidableEq α] [Fintype ι]
    {G : Finset α} {F : ι → Finset α} {B C : ℕ}
    (hsub : G ⊆ Finset.univ.biUnion F) (hF : ∀ x : ι, (F x).card * B ≤ C) :
    G.card * B ≤ Fintype.card ι * C := by
  calc G.card * B
      ≤ (∑ x : ι, (F x).card) * B :=
        Nat.mul_le_mul_right B ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ x : ι, (F x).card * B := Finset.sum_mul _ _ _
    _ ≤ ∑ _x : ι, C := Finset.sum_le_sum fun x _ => hF x
    _ = Fintype.card ι * C := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Generic `rem`-step cylinder induction for any leaf predicate
`good : List Out → (Fin n → Fin n) → Prop`. -/
private theorem card_cylinder_phase_le {n R k d : ℕ} {Out : Type*}
    (hnR : n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (good : List Out → (Fin n → Fin n) → Prop) [∀ L, DecidablePred (good L)] (q : ℕ)
    (hleaf : ∀ (S : Finset (Fin n)) (assign : Fin n → Fin n) (acc : List Out),
      S.card ≤ q →
      ((cylinder S assign).filter (good acc)).card * n ^ d ≤ n ^ (n - S.card) * (n - k) ^ d) :
    ∀ (rem : ℕ) (S : Finset (Fin n)) (assign : Fin n → Fin n)
      (st : Fin P.size × Bool) (acc : List Out),
      S.card + rem ≤ q →
      ((cylinder S assign).filter fun y =>
        good (acc ++ runEmit P (embed hnR y) st rem) y).card * n ^ d ≤
        n ^ (n - S.card) * (n - k) ^ d
  | 0, S, assign, _, acc, hSq => by
    simpa only [runEmit, List.append_nil] using hleaf S assign acc (by omega)
  | rem + 1, S, assign, (v, true), acc, hSq => by
    simpa only [runEmit_done, List.append_nil] using hleaf S assign acc (by omega)
  | rem + 1, S, assign, (v, false), acc, hSq => by
    cases hst : P.nodes.stepOf v with
    | sink out =>
      simpa only [runEmit, stepOut, stepState, hst, Bool.false_eq_true, ↓reduceIte,
        runEmit_done, List.append_nil, List.append_assoc] using
        hleaf S assign (acc ++ out) (by omega)
    | branch i em next =>
      by_cases hiS : i ∈ S
      · have hih := card_cylinder_phase_le hnR P good q hleaf rem S assign
          (next (Fin.castLE hnR (assign i)), false) (acc ++ em (Fin.castLE hnR (assign i)))
          (by omega)
        refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_)).trans hih
        obtain ⟨hyC, hgood⟩ := Finset.mem_filter.mp hy
        have hyi : embed hnR y i = Fin.castLE hnR (assign i) := by
          simp [embed, (Finset.mem_filter.mp hyC).2 i hiS]
        exact Finset.mem_filter.mpr ⟨hyC, by
          simpa only [runEmit, stepOut, stepState, hst, Bool.false_eq_true, ↓reduceIte,
            hyi, List.append_assoc] using hgood⟩
      · have hpart : ((cylinder S assign).filter fun y =>
            good (acc ++ runEmit P (embed hnR y) (v, false) (rem + 1)) y) ⊆
            Finset.univ.biUnion fun a : Fin n =>
              (cylinder (insert i S) (Function.update assign i a)).filter fun y =>
                good ((acc ++ em (Fin.castLE hnR a)) ++
                  runEmit P (embed hnR y) (next (Fin.castLE hnR a), false) rem) y := by
          intro y hy
          obtain ⟨hyC, hgood⟩ := Finset.mem_filter.mp hy
          refine Finset.mem_biUnion.mpr ⟨y i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun j hj => ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjS
            · simp
            · rw [Function.update_of_ne (fun h => by
                  subst h
                  exact hiS hjS)]
              exact (Finset.mem_filter.mp hyC).2 j hjS
          · simpa only [runEmit, stepOut, stepState, hst, Bool.false_eq_true, ↓reduceIte,
              embed, List.append_assoc] using hgood
        have hS1 : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hiS
        have hstep := card_biUnion_mul_le hpart fun a => by
          have := card_cylinder_phase_le hnR P good q hleaf rem (insert i S)
            (Function.update assign i a) (next (Fin.castLE hnR a), false)
            (acc ++ em (Fin.castLE hnR a)) (by omega)
          rwa [hS1] at this
        refine hstep.trans_eq ?_
        rw [Fintype.card_fin, ← mul_assoc, ← pow_succ']
        have hSlt : S.card < n := by
          have := Finset.card_le_univ (insert i S)
          rw [Fintype.card_fin, hS1] at this
          omega
        congr 2
        omega

/-- Generic `rem`-step induction for any value-extractor `extract : List Out → Finset (Fin n)`. -/
private theorem card_cylinder_phase_vals_le {n R k d : ℕ} {Out : Type*}
    (hnR : n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out)
    (extract : List Out → Finset (Fin n)) (q : ℕ) (hd : d + k ≤ n - q) :
    ∀ (rem : ℕ) (S : Finset (Fin n)) (assign : Fin n → Fin n)
      (st : Fin P.size × Bool) (acc : List Out),
      S.card + rem ≤ q →
      ((cylinder S assign).filter fun y =>
        k ≤ (extract (acc ++ runEmit P (embed hnR y) st rem)).card ∧
        ∀ u ∈ extract (acc ++ runEmit P (embed hnR y) st rem), IsUniqueVal y u).card * n ^ d ≤
        n ^ (n - S.card) * (n - k) ^ d := by
  classical
  refine card_cylinder_phase_le hnR P
    (fun L y => k ≤ (extract L).card ∧ ∀ u ∈ extract L, IsUniqueVal y u) q
    fun S assign acc hSq => ?_
  by_cases hk : k ≤ (extract acc).card
  · obtain ⟨U, hUsub, hUk⟩ := Finset.exists_subset_card_eq hk
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_)).trans
      (card_cylinder_all_unique_vals_le S assign U hUk (by omega))
    obtain ⟨hyC, _, hall⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyC, fun u hu => hall u (hUsub hu)⟩
  · have hempty : ((cylinder S assign).filter fun y =>
        k ≤ (extract acc).card ∧ ∀ u ∈ extract acc, IsUniqueVal y u) = ∅ := by
      ext y
      simp [hk]
    rw [hempty, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

private theorem card_cylinder_unique_indices_fiber_le {n k : ℕ}
    (S : Finset (Fin n)) (assign : Fin n → Fin n) (I₀ : Finset (Fin n))
    (hIk : I₀.card = k) (f : {i // i ∈ I₀ \ S} → Fin n) :
    (((cylinder S assign).filter fun y => ∀ i ∈ I₀, i ∈ uniqueIndices y).filter
      fun y => ∀ i : {i // i ∈ I₀ \ S}, y i.val = f i).card ≤
      (n - k) ^ ((Finset.univ \ S : Finset (Fin n)).card - (I₀ \ S).card) := by
  classical
  set A := (cylinder S assign).filter fun y => ∀ i ∈ I₀, i ∈ uniqueIndices y
  set F := A.filter fun y => ∀ i : {i // i ∈ I₀ \ S}, y i.val = f i
  set T : Finset (Fin n) := Finset.univ \ S
  set I_unseen : Finset (Fin n) := I₀ \ S
  set R_rest : Finset (Fin n) := T \ I_unseen
  have hIun_sub : I_unseen ⊆ T := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩
  have hR_card : R_rest.card = T.card - I_unseen.card := Finset.card_sdiff_of_subset hIun_sub
  by_cases hF : F.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hF
    have hy₀A : y₀ ∈ A := (Finset.mem_filter.mp hy₀).1
    have hvals_card : (I₀.image y₀).card = k := by
      rw [Finset.card_image_of_injOn, hIk]
      intro i₁ _ i₂ hi₂ heq
      exact mem_uniqueIndices.mp ((Finset.mem_filter.mp hy₀A).2 i₂ hi₂) i₁ heq
    have hsame : ∀ y ∈ F, ∀ i ∈ I₀, y i = y₀ i := by
      intro y hy i hi
      by_cases hiS : i ∈ S
      · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2
            i hiS).trans
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hy₀A).1).2 i hiS).symm
      · have hiU : i ∈ I_unseen := Finset.mem_sdiff.mpr ⟨hi, hiS⟩
        exact ((Finset.mem_filter.mp hy).2 ⟨i, hiU⟩).trans
          ((Finset.mem_filter.mp hy₀).2 ⟨i, hiU⟩).symm
    let ψ (y : {y // y ∈ F}) :
        {t // t ∈ R_rest} → {w : Fin n // w ∈ Finset.univ \ I₀.image y₀} :=
      fun t => ⟨y.val t.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
        obtain ⟨i, hiI₀, hiy₀⟩ := Finset.mem_image.mp hmem
        have hiy : y.val i = y.val t.val := (hsame y.val y.property i hiI₀).trans hiy₀
        have heq : t.val = i :=
          mem_uniqueIndices.mp
            ((Finset.mem_filter.mp (Finset.mem_filter.mp y.property).1).2 i hiI₀) t.val hiy.symm
        have ⟨htT, htNotU⟩ := Finset.mem_sdiff.mp t.property
        exact htNotU (Finset.mem_sdiff.mpr ⟨heq ▸ hiI₀, (Finset.mem_sdiff.mp htT).2⟩)⟩⟩
    have hψ_inj : Function.Injective ψ := by
      intro y₁ y₂ heq
      apply Subtype.ext
      funext i
      by_cases hiS : i ∈ S
      · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
          y₁.property).1).1).2 i hiS).trans
          ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
            y₂.property).1).1).2 i hiS).symm
      · by_cases hiU : i ∈ I_unseen
        · exact ((Finset.mem_filter.mp y₁.property).2 ⟨i, hiU⟩).trans
            ((Finset.mem_filter.mp y₂.property).2 ⟨i, hiU⟩).symm
        · exact congrArg Subtype.val (congrFun heq
            ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩, hiU⟩⟩)
    have hc := Fintype.card_le_of_injective ψ hψ_inj
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hvals_card, hR_card] at hc
    exact hc
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
    exact Nat.zero_le _

/-- Model 2 base-case leaf bound: for a fixed index set `I₀` of size `k`, completions where every
`i ∈ I₀` is unique satisfy the same `(n - k) ^ d / n ^ d` bound. -/
private theorem card_cylinder_all_unique_indices_le {n k d : ℕ}
    (S : Finset (Fin n)) (assign : Fin n → Fin n) (I₀ : Finset (Fin n))
    (hIk : I₀.card = k) (hd : d + k ≤ n - S.card) :
    ((cylinder S assign).filter fun y => ∀ i ∈ I₀, i ∈ uniqueIndices y).card * n ^ d ≤
      n ^ (n - S.card) * (n - k) ^ d := by
  classical
  set A := (cylinder S assign).filter fun y => ∀ i ∈ I₀, i ∈ uniqueIndices y
  set T : Finset (Fin n) := Finset.univ \ S
  set I_unseen : Finset (Fin n) := I₀ \ S
  have hTm : T.card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hIun_le : I_unseen.card ≤ k := by
    rw [← hIk]
    exact Finset.card_le_card Finset.sdiff_subset
  have hA_le : A.card ≤ ∑ f : ({i // i ∈ I_unseen} → Fin n),
      (A.filter fun y => ∀ i : {i // i ∈ I_unseen}, y i.val = f i).card := by
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro y hy
    exact Finset.mem_biUnion.mpr
      ⟨fun i => y i.val, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy, fun _ => rfl⟩⟩
  have hstep1 : A.card ≤ n ^ I_unseen.card * (n - k) ^ (n - S.card - I_unseen.card) := by
    refine hA_le.trans
      ((Finset.sum_le_sum fun f _ =>
        card_cylinder_unique_indices_fiber_le S assign I₀ hIk f).trans_eq ?_)
    rw [hTm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, smul_eq_mul]
  exact cylinder_exp_rebalance hstep1 (by omega)

private def trueIndicesAt (n off : ℕ) (bits : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    ∃ h : off ≤ i.val ∧ i.val - off < bits.length, bits[i.val - off]'h.2 = true

private theorem card_cylinder_phase_indices_le {n R k d : ℕ}
    (hnR : n ≤ R) (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (off q : ℕ) (hd : d + k ≤ n - q) :
    ∀ (rem : ℕ) (S : Finset (Fin n)) (assign : Fin n → Fin n)
      (st : Fin P.size × Bool) (acc : List Bool),
      S.card + rem ≤ q →
      ((cylinder S assign).filter fun y =>
        k ≤ (trueIndicesAt n off (acc ++ runEmit P (embed hnR y) st rem)).card ∧
        ∀ i ∈ trueIndicesAt n off (acc ++ runEmit P (embed hnR y) st rem),
          i ∈ uniqueIndices y).card * n ^ d ≤
        n ^ (n - S.card) * (n - k) ^ d := by
  classical
  refine card_cylinder_phase_le hnR P
    (fun L y => k ≤ (trueIndicesAt n off L).card ∧ ∀ i ∈ trueIndicesAt n off L, i ∈ uniqueIndices y)
    q fun S assign acc hSq => ?_
  by_cases hk : k ≤ (trueIndicesAt n off acc).card
  · obtain ⟨I₀, hIsub, hIk⟩ := Finset.exists_subset_card_eq hk
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card fun y hy => ?_)).trans
      (card_cylinder_all_unique_indices_le S assign I₀ hIk (by omega))
    obtain ⟨hyC, _, hall⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyC, fun i hi => hall i (hIsub hi)⟩
  · have hempty : ((cylinder S assign).filter fun y =>
        k ≤ (trueIndicesAt n off acc).card ∧
        ∀ i ∈ trueIndicesAt n off acc, i ∈ uniqueIndices y) = ∅ := by
      ext y
      simp [hk]
    rw [hempty, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

/-! ### Part 6: Parameter arithmetic helpers -/

private theorem phase_params_bound {n T : ℕ} (hn4 : 4 ≤ n) (hT : n ≤ T) :
    1 ≤ n / 2 ∧ T + 1 ≤ (T / (n / 2) + 1) * (n / 2) ∧
      3 ≤ T / (n / 2) + 1 ∧ n * (T / (n / 2) + 1) ≤ 4 * T := by
  set q := n / 2
  set r := T / q + 1
  have hq1 : 1 ≤ q := by omega
  have h2n5q : 2 * n ≤ 5 * q := by omega
  have hcover : T + 1 ≤ r * q := by
    have := Nat.lt_div_mul_add (a := T) (b := q) (by omega)
    have hrq : r * q = T / q * q + q := by
      dsimp only [r]
      rw [Nat.add_mul, one_mul]
    omega
  have hr3 : 3 ≤ r := by
    have h2 : 2 ≤ T / q := (Nat.le_div_iff_mul_le hq1).mpr (by omega)
    dsimp only [r]
    omega
  have h2rq : 2 * (r * q) ≤ 3 * T := by
    have hdm : T / q * q ≤ T := Nat.div_mul_le_self T q
    have hrq : r * q = T / q * q + q := by
      dsimp only [r]
      rw [Nat.add_mul, one_mul]
    omega
  have h4nr : 4 * (n * r) ≤ 15 * T := by
    calc 4 * (n * r) = 2 * (2 * n) * r := by ring
      _ ≤ 2 * (5 * q) * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 h2n5q)
      _ = 5 * (2 * (r * q)) := by ring
      _ ≤ 5 * (3 * T) := Nat.mul_le_mul_left 5 h2rq
      _ = 15 * T := by ring
  exact ⟨hq1, hcover, hr3, by omega⟩

private theorem phase_k_bounds {n r c : ℕ} (hn4 : 4 ≤ n) (hr3 : 3 ≤ r) (hc : 4 ≤ c) :
    1 ≤ (n + c * r - 1) / (c * r) ∧ n ≤ c * r * ((n + c * r - 1) / (c * r)) ∧
      4 * ((n + c * r - 1) / (c * r)) ≤ n ∧
      ((n + c * r - 1) / (c * r) - 1) * (c * r) < n := by
  set k := (n + c * r - 1) / (c * r)
  have hcr_pos : 0 < c * r := Nat.mul_pos (by omega) (by omega)
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le hcr_pos).mpr (by
    rw [one_mul]
    omega)
  have hn_le_crk : n ≤ c * r * k := by
    have hlt := Nat.lt_div_mul_add (a := n + c * r - 1) (b := c * r) hcr_pos
    have hcomm : (n + c * r - 1) / (c * r) * (c * r) = c * r * k := Nat.mul_comm _ _
    omega
  have h4k_le : 4 * k ≤ n := by
    have hcr12 : 12 ≤ c * r := by nlinarith
    have hk_le : k ≤ (n + 11) / 12 := by
      refine Nat.le_of_lt_succ ?_
      rw [Nat.succ_eq_add_one]
      dsimp only [k]
      rw [Nat.div_lt_iff_lt_mul hcr_pos]
      have h12 : n ≤ 12 * ((n + 11) / 12) := by omega
      have hm12 : n ≤ ((n + 11) / 12) * (c * r) :=
        (h12.trans (Nat.mul_le_mul_right _ hcr12)).trans_eq (Nat.mul_comm _ _)
      rw [Nat.add_mul, one_mul]
      omega
    omega
  have hlt : (k - 1) * (c * r) < n := by
    have hmul : k * (c * r) ≤ n + c * r - 1 := Nat.div_mul_le_self _ _
    have hk_eq : k * (c * r) = (k - 1) * (c * r) + c * r := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1]
      rw [Nat.add_mul, one_mul]
    omega
  exact ⟨hk1, hn_le_crk, h4k_le, hlt⟩

private theorem pigeonhole_phase_card {α : Type*} [DecidableEq α] {r c k n : ℕ} {A : Finset α}
    {f : Fin r → Finset α} (hcov : A ⊆ Finset.univ.biUnion f) (hA : n ≤ c * A.card)
    (hlt : (k - 1) * (c * r) < n) : ∃ p : Fin r, k ≤ (f p).card := by
  by_contra hno
  push Not at hno
  have hle1 : A.card ≤ r * (k - 1) :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans <|
      (Finset.sum_le_sum fun p _ => Nat.le_sub_one_of_lt (hno p)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hcsum : c * A.card ≤ (k - 1) * (c * r) :=
    (Nat.mul_le_mul_left c hle1).trans_eq (by ring)
  omega

private theorem exists_phase_containing {r : ℕ} (offAt : ℕ → ℕ) (h0 : offAt 0 = 0)
    {target : ℕ} (hlt : target < offAt r) :
    ∃ p : Fin r, offAt p.val ≤ target ∧ target < offAt (p.val + 1) := by
  have : ∀ m : ℕ, m ≤ r → target < offAt m →
      ∃ p : Fin r, offAt p.val ≤ target ∧ target < offAt (p.val + 1) := by
    intro m
    induction m with
    | zero =>
      intro _ h
      rw [h0] at h
      exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm h
      by_cases hle : offAt m ≤ target
      · exact ⟨⟨m, by omega⟩, hle, h⟩
      · exact ih (by omega) (by omega)
  exact this r le_rfl hlt

private theorem dvd_add_mod_complement {b : ℕ} (hb1 : 1 ≤ b) (off : ℕ) :
    b ∣ off + (b - off % b) % b := by
  by_cases h0 : off % b = 0
  · simp [h0, Nat.dvd_iff_mod_eq_zero]
  · rw [Nat.mod_eq_of_lt (by omega)]
    have hdiv_eq : off + (b - off % b) = b * (off / b + 1) := by
      have hdm := Nat.div_add_mod off b
      have hmod : off % b < b := Nat.mod_lt _ hb1
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hdiv_eq]
    exact dvd_mul_right b _

private theorem beame_final_bound {n T r c k d S M : ℕ} (hn2 : 2 ≤ n) (hk_le_n : k ≤ n)
    (hn_le_4d : n ≤ 4 * d) (hnr : n * r ≤ 4 * T) (hn_le_crk : n ≤ c * r * k)
    (h1 : (goodInputs n).card * n ^ d ≤ S * (n ^ n * (n - k) ^ d)) (h7 : 7 * S ≤ 2 ^ M) :
    n ^ 2 ≤ 16 * c * T * M := by
  have hcount : n ^ n * n ^ d ≤ 7 * S * (n ^ n * (n - k) ^ d) := by
    calc n ^ n * n ^ d ≤ 7 * (goodInputs n).card * n ^ d :=
          Nat.mul_le_mul_right _ (pow_le_seven_mul_card_goodInputs hn2)
      _ = 7 * ((goodInputs n).card * n ^ d) := by ring
      _ ≤ 7 * (S * (n ^ n * (n - k) ^ d)) := Nat.mul_le_mul_left 7 h1
      _ = 7 * S * (n ^ n * (n - k) ^ d) := by ring
  have hnd : n ^ d ≤ 2 ^ M * (n - k) ^ d := by
    have hcancel : n ^ d ≤ 7 * S * (n - k) ^ d :=
      Nat.le_of_mul_le_mul_left (by linarith) (Nat.pow_pos (by omega) : 0 < n ^ n)
    exact hcancel.trans (Nat.mul_le_mul_right _ h7)
  have hkd : k * d ≤ n * M :=
    mul_le_mul_of_pow_le_two_pow_mul_sub_pow (by omega) hk_le_n hnd
  have hk_le : k ≤ 4 * M := Nat.le_of_mul_le_mul_left (by nlinarith) (by omega : 0 < n)
  calc n ^ 2 = n * n := by ring
    _ ≤ n * (c * r * k) := Nat.mul_le_mul_left n hn_le_crk
    _ = c * (n * r) * k := by ring
    _ ≤ c * (4 * T) * (4 * M) := Nat.mul_le_mul (Nat.mul_le_mul_left c hnr) hk_le
    _ = 16 * c * T * M := by ring

private theorem seven_mul_le_two_pow_clog_add_three (m : ℕ) :
    7 * m ≤ 2 ^ (Nat.clog 2 m + 3) := by
  have hm : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
  calc 7 * m ≤ 8 * m := Nat.mul_le_mul_right m (by omega)
    _ ≤ 8 * 2 ^ Nat.clog 2 m := Nat.mul_le_mul_left 8 hm
    _ = 2 ^ (Nat.clog 2 m + 3) := by
        rw [pow_add]
        ring

private theorem seven_mul_mul_le_two_pow (m a : ℕ) :
    7 * m * a ≤ 2 ^ (Nat.clog 2 m + Nat.clog 2 a + 3) := by
  have hm : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
  have ha : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog one_lt_two a
  calc 7 * m * a = 7 * (m * a) := by ring
    _ ≤ 8 * (m * a) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 8 * (2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 a) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul hm ha)
    _ = 2 ^ (Nat.clog 2 m + Nat.clog 2 a + 3) := by
        rw [pow_add, pow_add]
        ring

/-! ### Part 7: Headline branching-program lower bounds -/

private theorem isUniqueVal_id_embed {n R : ℕ} (hnR : n ≤ R) (i₀ : Fin n) :
    IsUniqueVal (fun i : Fin n => Fin.castLE hnR i) (Fin.castLE hnR i₀) := by
  rw [isUniqueVal_iff_existsUnique]
  exact ⟨i₀, rfl, fun j hj => Fin.ext (by
    simpa only [Fin.val_castLE] using congrArg Fin.val hj)⟩

private theorem not_isUniqueVal_update_castLE {n R : ℕ} (hnR : n ≤ R)
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁) :
    ¬ IsUniqueVal
        (Function.update (fun i : Fin n => Fin.castLE hnR i) i₀ (Fin.castLE hnR i₁))
        (Fin.castLE hnR i₀) := by
  intro h
  obtain ⟨j, hj, _⟩ := isUniqueVal_iff_existsUnique.mp h
  by_cases hji : j = i₀
  · subst hji
    simp only [Function.update_self] at hj
    exact hne (Fin.ext (by
      simpa only [Fin.val_castLE] using (congrArg Fin.val hj).symm))
  · simp only [Function.update_of_ne hji] at hj
    exact hji (Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val hj))

private theorem encodeValList_injective {R b : ℕ} (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b) :
    Function.Injective (encodeValList (R := R) b) := by
  intro L₀ L₁ hEeq
  have hlen : L₀.length = L₁.length := by
    have := congrArg List.length hEeq
    rw [length_encodeValList, length_encodeValList] at this
    exact Nat.eq_of_mul_eq_mul_right hb1 this
  refine List.ext_getElem hlen fun j hj0 hj1 => ?_
  have hsl := congrArg (fun l => (l.drop (j * b)).take b) hEeq
  rw [slice_encodeValList L₀ j hj0, slice_encodeValList L₁ j hj1] at hsl
  have hd := congrArg decodeBitsLE hsl
  rw [decodeBitsLE_ofFn_testBit _ b ((L₀[j]'hj0).isLt.trans_le hRb),
    decodeBitsLE_ofFn_testBit _ b ((L₁[j]'hj1).isLt.trans_le hRb)] at hd
  exact Fin.ext hd

private theorem runState_not_done_of_runEmit_ne_nil {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (st : Fin P.size × Bool) (q : ℕ)
    (hne : runEmit P x st q ≠ []) : st.2 = false := by
  cases hst2 : st.2 with
  | false => rfl
  | true =>
    exfalso
    exact hne (by rw [show st = (st.1, true) from Prod.ext rfl hst2, runEmit_done])

private theorem runEmit_phase_split {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (st : Fin P.size × Bool)
    (q r : ℕ) (p : Fin r) :
    runEmit P x st (r * q) =
      runEmit P x st (p.val * q) ++
        runEmit P x (runState P x st (p.val * q)) q ++
        runEmit P x (runState P x st (p.val * q + q)) ((r - 1 - p.val) * q) := by
  have hsplit : r * q = (p.val * q + q) + (r - 1 - p.val) * q := by
    have h1 : p.val + 1 ≤ r := p.isLt
    calc r * q = ((r - (p.val + 1)) + (p.val + 1)) * q := by rw [Nat.sub_add_cancel h1]
      _ = (p.val * q + q) + (r - 1 - p.val) * q := by
          rw [show r - (p.val + 1) = r - 1 - p.val by omega]
          ring
  rw [hsplit, runEmit_add, runEmit_add]

private theorem runEmit_phase_eq_drop_take {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (st : Fin P.size × Bool)
    (q r : ℕ) (p : Fin r) :
    runEmit P x (runState P x st (p.val * q)) q =
      ((runEmit P x st (r * q)).drop (runEmit P x st (p.val * q)).length).take
        (runEmit P x (runState P x st (p.val * q)) q).length := by
  rw [runEmit_phase_split P x st q r p, List.append_assoc, List.drop_left' rfl,
    List.take_left' rfl]

private theorem beame_phase4_timeSpace_lower_bound {n T S M : ℕ} (hn2 : 2 ≤ n) (hn_le_T : n ≤ T)
    (hM : 1 ≤ M) (h7 : 7 * S ≤ 2 ^ M)
    (hphase : ∀ (q r k d : ℕ), 4 ≤ n → q = n / 2 → T + 1 ≤ r * q → 1 ≤ k → 4 * k ≤ n →
      (k - 1) * (4 * r) < n → d = n - q - k →
      (goodInputs n).card * n ^ d ≤ S * (n ^ n * (n - k) ^ d)) :
    n ^ 2 ≤ 64 * T * M := by
  by_cases hn4 : 4 ≤ n
  · set q := n / 2
    set r := T / q + 1
    obtain ⟨_, hcover, hr3, hnr⟩ : 1 ≤ q ∧ T + 1 ≤ r * q ∧ 3 ≤ r ∧ n * r ≤ 4 * T :=
      phase_params_bound hn4 hn_le_T
    set k := (n + 4 * r - 1) / (4 * r)
    obtain ⟨hk1, hn_le_4rk, h4k_le, hlt_k⟩ :
        1 ≤ k ∧ n ≤ 4 * r * k ∧ 4 * k ≤ n ∧ (k - 1) * (4 * r) < n :=
      phase_k_bounds hn4 hr3 (le_refl 4)
    set d := n - q - k
    exact beame_final_bound hn2 (by omega) (by omega) hnr hn_le_4rk
      (hphase q r k d hn4 rfl hcover hk1 h4k_le hlt_k rfl) h7
  · have : n ≤ 3 := by omega
    nlinarith

private theorem beame_uniqueElements_goodInputs_subset {n R T q r k : ℕ}
    (hn0 : 0 < n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R))
    (hT : P.RunsInTime T)
    (hcorr : ∀ (x : Fin n → Fin R) (v : Fin R), v ∈ P.eval x ↔ IsUniqueVal x v)
    (hcover : T + 1 ≤ r * q) (hk1 : 1 ≤ k) (hlt_k : (k - 1) * (4 * r) < n) :
    let extVal (L : List (Fin R)) : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n => Fin.castLE hnR u ∈ L
    goodInputs n ⊆ Finset.univ.biUnion fun v : Fin P.size =>
      (cylinder (∅ : Finset (Fin n)) (fun _ => ⟨0, hn0⟩)).filter fun y =>
        k ≤ (extVal (runEmit P (embed hnR y) (v, false) q)).card ∧
        ∀ u ∈ extVal (runEmit P (embed hnR y) (v, false) q), IsUniqueVal y u := by
  classical
  intro extVal y hy
  have hy_u : n ≤ 4 * (uniqueVals y).card := by
    rw [card_uniqueVals_eq_card_uniqueIndices]
    exact (Finset.mem_filter.mp hy).2
  have hfull : runEmit P (embed hnR y) (P.start, false) (r * q) = P.eval (embed hnR y) :=
    runEmit_eq_eval_of_ge P (embed hnR y) (r * q) P.start
      (Nat.add_le_add_right (hT (embed hnR y)) 1 |>.trans hcover)
  have hflat := runEmit_mul_eq_flatMap P (embed hnR y) (P.start, false) q r
  have hcov_u : uniqueVals y ⊆ Finset.univ.biUnion fun p : Fin r =>
      extVal (runEmit P (embed hnR y)
        (runState P (embed hnR y) (P.start, false) (p.val * q)) q) := by
    intro u hu
    have hmem : Fin.castLE hnR u ∈ P.eval (embed hnR y) :=
      (hcorr _ _).mpr ((isUniqueVal_embed_iff hnR y u).mpr (mem_uniqueVals.mp hu))
    rw [← hfull, hflat, List.mem_flatMap] at hmem
    obtain ⟨p, _, hp⟩ := hmem
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩⟩
  obtain ⟨p, hp⟩ := pigeonhole_phase_card hcov_u hy_u hlt_k
  set st := runState P (embed hnR y) (P.start, false) (p.val * q)
  have hnot_done : st.2 = false :=
    runState_not_done_of_runEmit_ne_nil P (embed hnR y) st q fun hnil => by
      rw [hnil] at hp
      have : (extVal []).card = 0 := by simp [extVal]
      omega
  have hst_eq : (st.1, false) = st := Prod.ext rfl hnot_done.symm
  refine Finset.mem_biUnion.mpr ⟨st.1, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun _ h => absurd h (Finset.notMem_empty _)⟩,
      hst_eq.symm ▸ hp, fun u hu => ?_⟩⟩
  have hmem_p : Fin.castLE hnR u ∈ runEmit P (embed hnR y) st q := by
    have := (Finset.mem_filter.mp hu).2
    rwa [hst_eq] at this
  have hmem_all : Fin.castLE hnR u ∈ P.eval (embed hnR y) := by
    rw [← hfull, hflat, List.mem_flatMap]
    exact ⟨p, List.mem_finRange p, hmem_p⟩
  exact (isUniqueVal_embed_iff hnR y u).mp ((hcorr _ _).mp hmem_all)

/-- **Beame's `T · S = Ω(n²)` time–space lower bound for finding unique elements** on
arbitrary-order
`R`-way multi-output branching programs ([Beame1991]; [Beame1989]): every
`MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R)` (`2 ≤ n`, `n ≤ R`) running in time `T` that
emits exactly the set of unique values (`∀ x v, v ∈ P.eval x ↔ IsUniqueVal x v`, in any order and
with duplicate emissions permitted) satisfies `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3)`. -/
theorem beame_uniqueElements_timeSpace_lower_bound {n R T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) (Fin R))
    (hT : P.RunsInTime T)
    (hcorr : ∀ (x : Fin n → Fin R) (v : Fin R), v ∈ P.eval x ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3) := by
  classical
  have hn_le_T : n ≤ T :=
    le_time_of_distinguishes_id_update hn2 hnR P hT fun i₀ i₁ hne heq =>
      not_isUniqueVal_update_castLE hnR hne <|
        (hcorr _ _).mp (heq ▸ (hcorr _ _).mpr (isUniqueVal_id_embed hnR i₀))
  refine beame_phase4_timeSpace_lower_bound hn2 hn_le_T (by omega)
    (seven_mul_le_two_pow_clog_add_three P.size) fun q r k d hn4 hq hcover hk1 h4k hlt_k hd => ?_
  let extVal (L : List (Fin R)) : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n => Fin.castLE hnR u ∈ L
  have hgood_sub :=
    beame_uniqueElements_goodInputs_subset (by omega) hnR P hT hcorr hcover hk1 hlt_k
  simpa only [Fintype.card_fin] using card_biUnion_mul_le hgood_sub fun v => by
    have := card_cylinder_phase_vals_le (k := k) (d := d) hnR P extVal q (by omega) q ∅
      (fun _ => ⟨0, by omega⟩) (v, false) [] (by simp)
    simpa only [List.nil_append, Finset.card_empty, Nat.sub_zero] using this

/-- Specialization of `beame_uniqueElements_timeSpace_lower_bound` to the canonical quadratic range
`R = n ^ 2` (`2 ≤ n`). -/
theorem beame_uniqueElements_sq_range_timeSpace_lower_bound {n T : ℕ}
    (hn2 : 2 ≤ n)
    (P : MultiOutputBranchingProgram (Fin n) (Fin (n ^ 2)) (Fin (n ^ 2)))
    (hT : P.RunsInTime T)
    (hcorr : ∀ (x : Fin n → Fin (n ^ 2)) (v : Fin (n ^ 2)), v ∈ P.eval x ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + 3) :=
  beame_uniqueElements_timeSpace_lower_bound hn2 (by nlinarith) P hT hcorr

private theorem le_time_of_uniqueIndicator {n R T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, P.eval x = uniqueIndicator x) :
    n ≤ T := by
  refine le_time_of_distinguishes_id_update hn2 hnR P hT fun i₀ i₁ hne heq => ?_
  let x₀ : Fin n → Fin R := fun i => Fin.castLE hnR i
  let x₁ : Fin n → Fin R := Function.update x₀ i₀ (Fin.castLE hnR i₁)
  rw [hcorr x₀, hcorr x₁] at heq
  have hbit := congrArg (fun l : List Bool => l.getD i₀.val false) heq
  have hget0 : (uniqueIndicator x₀).getD i₀.val false = true := by
    rw [List.getD_eq_getElem _ _ ((length_uniqueIndicator x₀).symm ▸ i₀.isLt),
      getElem_uniqueIndicator _ _ i₀.isLt, decide_eq_true_eq]
    exact isUniqueVal_id_embed hnR i₀
  have hget1 : (uniqueIndicator x₁).getD i₀.val false = false := by
    rw [List.getD_eq_getElem _ _ ((length_uniqueIndicator x₁).symm ▸ i₀.isLt),
      getElem_uniqueIndicator _ _ i₀.isLt, decide_eq_false_iff_not, isUniqueVal_iff_existsUnique]
    rintro ⟨j, _, huniq⟩
    have h0 : x₁ i₀ = Fin.castLE hnR i₁ := Function.update_self i₀ _ x₀
    have h1 : x₁ i₁ = Fin.castLE hnR i₁ := Function.update_of_ne hne.symm _ x₀
    exact hne ((huniq i₀ rfl).trans (huniq i₁ (h1.trans h0.symm)).symm)
  rw [hget0, hget1] at hbit
  exact Bool.noConfusion hbit

private theorem uniqueIndicator_phase_slice_getElem {n R q r : ℕ} (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool) (y : Fin n → Fin n)
    (hfull : runEmit P (embed hnR y) (P.start, false) (r * q) = uniqueIndicator (embed hnR y))
    (p : Fin r) :
    let off := (runEmit P (embed hnR y) (P.start, false) (p.val * q)).length
    let slice := runEmit P (embed hnR y) (runState P (embed hnR y) (P.start, false) (p.val * q)) q
    off + slice.length ≤ n ∧
    ∀ j (hj : j < slice.length) (hlt : off + j < n),
      slice[j]'hj = (uniqueIndicator (embed hnR y))[off + j]'
        ((length_uniqueIndicator _).symm ▸ hlt) := by
  intro off slice
  have hcat := hfull.symm.trans (runEmit_phase_split P (embed hnR y) (P.start, false) q r p)
  have hlen : off + slice.length ≤ n := by
    have := congrArg List.length hcat
    rw [length_uniqueIndicator, List.length_append, List.length_append] at this
    dsimp only [off, slice]
    omega
  refine ⟨hlen, fun j hj hlt => ?_⟩
  have hlen_ab : off + j <
      (runEmit P (embed hnR y) (P.start, false) (p.val * q) ++ slice).length := by
    rw [List.length_append]
    exact Nat.add_lt_add_left hj _
  have hget : (uniqueIndicator (embed hnR y))[off + j]'((length_uniqueIndicator _).symm ▸ hlt) =
      (runEmit P (embed hnR y) (P.start, false) (p.val * q) ++ slice)[off + j]'hlen_ab := by
    simp only [hcat]
    exact List.getElem_append_left hlen_ab
  rw [hget, List.getElem_append_right (Nat.le_add_right off j)]
  simp [off]

private theorem uniqueIndicator_embed_getElem_eq_true_iff {n R : ℕ} (hnR : n ≤ R)
    (y : Fin n → Fin n) (i : Fin n) :
    (uniqueIndicator (embed hnR y))[i.val]'((length_uniqueIndicator _).symm ▸ i.isLt) = true ↔
      i ∈ uniqueIndices y := by
  rw [getElem_uniqueIndicator _ _ i.isLt, decide_eq_true_eq]
  simp only [Fin.eta]
  change IsUniqueVal (embed hnR y) (Fin.castLE hnR (y i)) ↔ i ∈ uniqueIndices y
  rw [isUniqueVal_embed_iff, isUniqueVal_iff_existsUnique, mem_uniqueIndices]
  exact ⟨fun ⟨_, _, huniq⟩ j' hj' => (huniq j' hj').trans (huniq i rfl).symm,
    fun h => ⟨i, rfl, h⟩⟩

private theorem beame_uniqueIndicator_goodInputs_subset {n R T q r k : ℕ}
    (hn0 : 0 < n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, P.eval x = uniqueIndicator x)
    (hcover : T + 1 ≤ r * q) (hk1 : 1 ≤ k) (hlt_k : (k - 1) * (4 * r) < n) :
    goodInputs n ⊆
      (Finset.univ : Finset (Fin P.size × Fin (n + 1))).biUnion fun vo =>
        (cylinder (∅ : Finset (Fin n)) (fun _ => ⟨0, hn0⟩)).filter fun y =>
          k ≤ (trueIndicesAt n vo.2.val (runEmit P (embed hnR y) (vo.1, false) q)).card ∧
          ∀ i ∈ trueIndicesAt n vo.2.val (runEmit P (embed hnR y) (vo.1, false) q),
            i ∈ uniqueIndices y := by
  classical
  intro y hy
  have hy_u : n ≤ 4 * (uniqueIndices y).card := (Finset.mem_filter.mp hy).2
  have hfull : runEmit P (embed hnR y) (P.start, false) (r * q) = uniqueIndicator (embed hnR y) :=
    (runEmit_eq_eval_of_ge P (embed hnR y) (r * q) P.start
      (Nat.add_le_add_right (hT _) 1 |>.trans hcover)).trans (hcorr _)
  let offAt (p : ℕ) : ℕ := (runEmit P (embed hnR y) (P.start, false) (p * q)).length
  let sliceAt (p : Fin r) : List Bool :=
    runEmit P (embed hnR y) (runState P (embed hnR y) (P.start, false) (p.val * q)) q
  have hslice_eq : ∀ p : Fin r,
      offAt p.val + (sliceAt p).length ≤ n ∧
      ∀ j (hj : j < (sliceAt p).length) (hlt : offAt p.val + j < n),
        (sliceAt p)[j]'hj = (uniqueIndicator (embed hnR y))[offAt p.val + j]'
          ((length_uniqueIndicator _).symm ▸ hlt) :=
    fun p => uniqueIndicator_phase_slice_getElem hnR P y hfull p
  have hcov_i : uniqueIndices y ⊆
      Finset.univ.biUnion fun p : Fin r => trueIndicesAt n (offAt p.val) (sliceAt p) := by
    intro i hi
    have hmono : ∀ p : Fin r, offAt (p.val + 1) = offAt p.val + (sliceAt p).length := fun p => by
      dsimp only [offAt, sliceAt]
      rw [show (p.val + 1) * q = p.val * q + q by ring, runEmit_add, List.length_append]
    have hr_eq : offAt r = n := by
      dsimp only [offAt]
      rw [hfull, length_uniqueIndicator]
    obtain ⟨p, hlo, hhi⟩ := exists_phase_containing offAt (by simp [offAt, runEmit]) (by
      rw [hr_eq]
      exact i.isLt)
    rw [hmono p] at hhi
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨hlo, by omega⟩, ?_⟩⟩
    have hlen_p := (hslice_eq p).1
    rw [(hslice_eq p).2 (i.val - offAt p.val) (by omega) (by omega)]
    have heq_idx : offAt p.val + (i.val - offAt p.val) = i.val := by omega
    simp only [heq_idx]
    exact (uniqueIndicator_embed_getElem_eq_true_iff hnR y i).mpr hi
  obtain ⟨p, hp⟩ := pigeonhole_phase_card hcov_i hy_u hlt_k
  set st := runState P (embed hnR y) (P.start, false) (p.val * q)
  have hnot_done : st.2 = false :=
    runState_not_done_of_runEmit_ne_nil P (embed hnR y) st q fun hnil => by
      change k ≤ (trueIndicesAt n (offAt p.val) (runEmit P (embed hnR y) st q)).card at hp
      rw [hnil] at hp
      have : (trueIndicesAt n (offAt p.val) []).card = 0 := by simp [trueIndicesAt]
      omega
  have hst_eq : (st.1, false) = st := Prod.ext rfl hnot_done.symm
  have hoff_lt : offAt p.val < n + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _)
    (hslice_eq p).1)
  refine Finset.mem_biUnion.mpr ⟨(st.1, ⟨offAt p.val, hoff_lt⟩), Finset.mem_univ _,
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun _ h => absurd h (Finset.notMem_empty _)⟩,
        by simpa only [hst_eq] using hp, fun i hi => ?_⟩⟩
  simp only [trueIndicesAt, Finset.mem_filter, Finset.mem_univ, true_and, hst_eq] at hi
  obtain ⟨⟨hlo, hlt⟩, htrue⟩ := hi
  have hlen_p := (hslice_eq p).1
  rw [(hslice_eq p).2 (i.val - offAt p.val) hlt (by omega)] at htrue
  have heq_idx : offAt p.val + (i.val - offAt p.val) = i.val := by omega
  simp only [heq_idx] at htrue
  exact (uniqueIndicator_embed_getElem_eq_true_iff hnR y i).mp htrue

/-- **Ordered `n`-bit uniqueness indicator lower bound** on `R`-way multi-output branching programs
(after [Beame1991]): emitting `uniqueIndicator x : List Bool` in time `T` (`2 ≤ n`, `n ≤ R`)
requires `n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + Nat.clog 2 (n + 1) + 3)`. -/
theorem beame_uniqueIndicator_timeSpace_lower_bound {n R T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, P.eval x = uniqueIndicator x) :
    n ^ 2 ≤ 64 * T * (Nat.clog 2 P.size + Nat.clog 2 (n + 1) + 3) := by
  classical
  have hn_le_T : n ≤ T := le_time_of_uniqueIndicator hn2 hnR P hT hcorr
  refine beame_phase4_timeSpace_lower_bound hn2 hn_le_T (by omega)
    ((Nat.mul_assoc 7 P.size (n + 1)).symm ▸ seven_mul_mul_le_two_pow P.size (n + 1))
    fun q r k d hn4 hq hcover hk1 h4k hlt_k hd => ?_
  have hgood_sub :=
    beame_uniqueIndicator_goodInputs_subset (by omega) hnR P hT hcorr hcover hk1 hlt_k
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    card_biUnion_mul_le hgood_sub fun vo => by
      have := card_cylinder_phase_indices_le (k := k) (d := d) hnR P vo.2.val q (by omega) q ∅
        (fun _ => ⟨0, by omega⟩) (vo.1, false) [] (by simp)
      simpa only [List.nil_append, Finset.card_empty, Nat.sub_zero] using this

private theorem alignedChunks_sound {R b : ℕ} (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b) (L : List (Fin R)) :
    ∀ (bits : List Bool) (base : ℕ),
      bits = ((encodeValList b L).drop (base * b)).take bits.length →
      ∀ w ∈ alignedChunks b hb1 bits,
        ∃ j : ℕ, ∃ hj : j < L.length, (L[j]'hj).val = w := by
  intro bits
  induction hlen_b : bits.length using Nat.strong_induction_on generalizing bits with
  | _ len ih =>
    intro base hbits w hw
    unfold alignedChunks at hw
    split_ifs at hw with hblen
    · rcases List.mem_cons.mp hw with rfl | htail
      · have hbase_lt : base < L.length := by
          have hlt_enc : (base + 1) * b ≤ (encodeValList b L).length := by
            have := congrArg List.length hbits
            rw [List.length_take, List.length_drop] at this
            rw [Nat.add_mul, one_mul]
            omega
          rw [length_encodeValList] at hlt_enc
          exact Nat.lt_of_mul_lt_mul_right (by linarith : base * b < L.length * b)
        refine ⟨base, hbase_lt, ?_⟩
        have htk : bits.take b = ((encodeValList b L).drop (base * b)).take b := by
          rw [hlen_b] at hblen
          rw [hbits, List.take_take, Nat.min_eq_left hblen]
        rw [htk, slice_encodeValList L base hbase_lt,
          decodeBitsLE_ofFn_testBit _ b ((L[base]'hbase_lt).isLt.trans_le hRb)]
      · refine ih (bits.drop b).length (by
            rw [List.length_drop]
            omega)
          (bits.drop b) rfl (base + 1) ?_ w htail
        rw [List.length_drop, hlen_b]
        conv_lhs =>
          rw [hbits, List.drop_take, List.drop_drop,
            show base * b + b = (base + 1) * b by ring]
    · exact absurd hw List.not_mem_nil

private theorem alignedWords_sound {n R b : ℕ} (hnR : n ≤ R) (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (L : List (Fin R)) (off : ℕ) (slice : List Bool)
    (hslice : slice = ((encodeValList b L).drop off).take slice.length)
    {u : Fin n} (hu : u.val ∈ alignedWords b hb1 ⟨off % b, Nat.mod_lt _ hb1⟩ slice) :
    Fin.castLE hnR u ∈ L := by
  set skip := (b - off % b) % b
  obtain ⟨base, hbase⟩ := dvd_add_mod_complement hb1 off
  have hbase' : off + skip = base * b := by
    dsimp only [skip]
    linarith
  have hdrop_eq : slice.drop skip =
      ((encodeValList b L).drop (base * b)).take (slice.drop skip).length := by
    conv_lhs => rw [hslice]
    rw [List.drop_take, List.drop_drop, hbase', List.length_drop]
  obtain ⟨j, hj, hjeq⟩ := alignedChunks_sound hb1 hRb L (slice.drop skip) base hdrop_eq u.val hu
  have hcast : L[j]'hj = Fin.castLE hnR u := Fin.ext hjeq
  exact hcast ▸ List.getElem_mem hj

private theorem mem_alignedWords_of_word_in_phase {R b : ℕ} (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (L : List (Fin R)) (off : ℕ) (slice : List Bool)
    (hslice : slice = ((encodeValList b L).drop off).take slice.length)
    {j : ℕ} (hjL : j < L.length) (hlo : off ≤ j * b) (hhi : (j + 1) * b ≤ off + slice.length) :
    (L[j]'hjL).val ∈ alignedWords b hb1 ⟨off % b, Nat.mod_lt _ hb1⟩ slice := by
  set skip := (b - off % b) % b
  have hdvd_start : b ∣ off + skip := dvd_add_mod_complement hb1 off
  have hstart_le : off + skip ≤ j * b := by
    dsimp only [skip]
    by_cases h0 : off % b = 0
    · simp [h0, hlo]
    · rw [Nat.mod_eq_of_lt (by omega)]
      have hdm : off / b * b + off % b = off := by linarith [Nat.div_add_mod off b]
      have hdiv_lt : off / b < j := by
        by_contra hge
        have : j * b ≤ off / b * b := Nat.mul_le_mul_right b (by omega)
        omega
      have : (off / b + 1) * b ≤ j * b := Nat.mul_le_mul_right b hdiv_lt
      rw [Nat.add_mul, one_mul] at this
      omega
  set m := (j * b - (off + skip)) / b
  have hm_eq : off + skip + m * b = j * b := by
    obtain ⟨q₀, hq₀⟩ := hdvd_start
    have hsub_dvd : b ∣ j * b - (off + skip) := by
      rw [hq₀, mul_comm b q₀, ← Nat.sub_mul]
      exact dvd_mul_left b _
    rw [Nat.div_mul_cancel hsub_dvd]
    omega
  have hm_len : (m + 1) * b ≤ (slice.drop skip).length := by
    rw [List.length_drop]
    rw [Nat.add_mul, one_mul] at hhi ⊢
    omega
  have hmem_w := mem_alignedChunks_of_slice hb1 (slice.drop skip) m hm_len
  have hbits_eq : ((slice.drop skip).drop (m * b)).take b =
      ((encodeValList b L).drop (j * b)).take b := by
    rw [List.drop_drop, hslice, List.drop_take, List.take_take,
      Nat.min_eq_left (by
        rw [Nat.add_mul, one_mul] at hhi
        omega),
      List.drop_drop, ← Nat.add_assoc, hm_eq]
  rw [hbits_eq, slice_encodeValList L j hjL,
    decodeBitsLE_ofFn_testBit _ b ((L[j]'hjL).isLt.trans_le hRb)] at hmem_w
  exact hmem_w

private theorem bitStream_unstraddled_cover {n R b q r : ℕ} (hnR : n ≤ R)
    (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (y : Fin n → Fin n) (L : List (Fin R))
    (hfull : runEmit P (embed hnR y) (P.start, false) (r * q) = encodeValList b L)
    (hML : ∀ v : Fin R, v ∈ L ↔ IsUniqueVal (embed hnR y) v) :
    let offAt (p : ℕ) : ℕ := (runEmit P (embed hnR y) (P.start, false) (p * q)).length
    let sliceAt (p : Fin r) : List Bool :=
      runEmit P (embed hnR y) (runState P (embed hnR y) (P.start, false) (p.val * q)) q
    let straddle : Finset (Fin n) :=
      (Finset.range (r - 1)).biUnion fun t =>
        let idx := offAt (t + 1) / b
        if hidx : idx < L.length then
          if hlt : (L[idx]'hidx).val < n then {⟨(L[idx]'hidx).val, hlt⟩} else ∅
        else ∅
    straddle.card ≤ r - 1 ∧
    uniqueVals y \ straddle ⊆ Finset.univ.biUnion fun p : Fin r =>
      Finset.univ.filter fun u : Fin n =>
        u.val ∈ alignedWords b hb1 ⟨offAt p.val % b, Nat.mod_lt _ hb1⟩ (sliceAt p) := by
  intro offAt sliceAt straddle
  have hmono : ∀ p : Fin r, offAt (p.val + 1) = offAt p.val + (sliceAt p).length := fun p => by
    dsimp only [offAt, sliceAt]
    rw [show (p.val + 1) * q = p.val * q + q by ring, runEmit_add, List.length_append]
  have hstrad_card : straddle.card ≤ r - 1 := by
    calc straddle.card
        ≤ ∑ t ∈ Finset.range (r - 1),
            (if hidx : offAt (t + 1) / b < L.length then
              if hlt : (L[offAt (t + 1) / b]'hidx).val < n then
                ({⟨(L[offAt (t + 1) / b]'hidx).val, hlt⟩} : Finset (Fin n))
              else ∅
            else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.range (r - 1), 1 := Finset.sum_le_sum fun t _ => by split_ifs <;> simp
      _ = r - 1 := by simp
  refine ⟨hstrad_card, fun u hu => ?_⟩
  obtain ⟨huU, huNS⟩ := Finset.mem_sdiff.mp hu
  have hmemL : Fin.castLE hnR u ∈ L :=
    (hML _).mpr ((isUniqueVal_embed_iff hnR y u).mpr (mem_uniqueVals.mp huU))
  obtain ⟨j, hjL, hjEq⟩ := List.mem_iff_getElem.mp hmemL
  have hjb_lt : j * b < offAt r := by
    dsimp only [offAt]
    rw [hfull, length_encodeValList]
    exact Nat.mul_lt_mul_of_pos_right hjL hb1
  obtain ⟨p, hlo, hhi⟩ := exists_phase_containing offAt (by simp [offAt, runEmit]) hjb_lt
  have hhi_full : (j + 1) * b ≤ offAt (p.val + 1) := by
    by_contra hcut
    have hp_int : p.val < r - 1 := by
      by_contra hlast
      have hpr : p.val + 1 = r := by omega
      have hjb_r : (j + 1) * b ≤ offAt r := by
        dsimp only [offAt]
        rw [hfull, length_encodeValList]
        exact Nat.mul_le_mul_right b hjL
      rw [hpr] at hcut
      exact hcut hjb_r
    have hdiv_eq : offAt (p.val + 1) / b = j :=
      Nat.div_eq_of_lt_le (Nat.le_of_lt hhi) (Nat.lt_of_not_ge hcut)
    apply huNS
    refine Finset.mem_biUnion.mpr ⟨p.val, Finset.mem_range.mpr hp_int, ?_⟩
    simp only [hdiv_eq, hjL, ↓reduceDIte, hjEq, Fin.val_castLE, u.isLt, Finset.mem_singleton,
      Fin.eta]
  have hslice_drop : sliceAt p =
      ((encodeValList b L).drop (offAt p.val)).take (sliceAt p).length :=
    hfull ▸ runEmit_phase_eq_drop_take P (embed hnR y) (P.start, false) q r p
  have hmem_w := mem_alignedWords_of_word_in_phase hb1 hRb L (offAt p.val) (sliceAt p) hslice_drop
    hjL hlo (hmono p ▸ hhi_full)
  rw [hjEq, Fin.val_castLE] at hmem_w
  exact Finset.mem_biUnion.mpr
    ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem_w⟩⟩

private theorem beame_bitStream_goodInputs_subset {n R b T q r k : ℕ}
    (hn0 : 0 < n) (hnR : n ≤ R) (hb1 : 1 ≤ b) (hRb : R ≤ 2 ^ b)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, ∃ L : List (Fin R),
      P.eval x = encodeValList b L ∧ ∀ v : Fin R, v ∈ L ↔ IsUniqueVal x v)
    (hcover : T + 1 ≤ r * q) (hsmall : 8 * (r - 1) < n) (hk1 : 1 ≤ k)
    (hlt_k : (k - 1) * (8 * r) < n) :
    let extBits (offMod : Fin b) (bits : List Bool) : Finset (Fin n) :=
      Finset.univ.filter fun u : Fin n => u.val ∈ alignedWords b hb1 offMod bits
    goodInputs n ⊆
      (Finset.univ : Finset (Fin P.size × Fin b)).biUnion fun vm =>
        (cylinder (∅ : Finset (Fin n)) (fun _ => ⟨0, hn0⟩)).filter fun y =>
          k ≤ (extBits vm.2 (runEmit P (embed hnR y) (vm.1, false) q)).card ∧
          ∀ u ∈ extBits vm.2 (runEmit P (embed hnR y) (vm.1, false) q), IsUniqueVal y u := by
  classical
  intro extBits y hy
  obtain ⟨L, hEL, hML⟩ := hcorr (embed hnR y)
  have hfull : runEmit P (embed hnR y) (P.start, false) (r * q) = encodeValList b L :=
    (runEmit_eq_eval_of_ge P (embed hnR y) (r * q) P.start
      (Nat.add_le_add_right (hT _) 1 |>.trans hcover)).trans hEL
  let offAt (p : ℕ) : ℕ := (runEmit P (embed hnR y) (P.start, false) (p * q)).length
  let sliceAt (p : Fin r) : List Bool :=
    runEmit P (embed hnR y) (runState P (embed hnR y) (P.start, false) (p.val * q)) q
  let modAt (p : Fin r) : Fin b := ⟨offAt p.val % b, Nat.mod_lt _ hb1⟩
  let straddle : Finset (Fin n) :=
    (Finset.range (r - 1)).biUnion fun t =>
      let idx := offAt (t + 1) / b
      if hidx : idx < L.length then
        if hlt : (L[idx]'hidx).val < n then {⟨(L[idx]'hidx).val, hlt⟩} else ∅
      else ∅
  obtain ⟨hstrad_card, hcov⟩ : straddle.card ≤ r - 1 ∧
      uniqueVals y \ straddle ⊆ Finset.univ.biUnion fun p : Fin r =>
        extBits (modAt p) (sliceAt p) :=
    bitStream_unstraddled_cover hnR hb1 hRb P y L hfull hML
  have hrem_ge : n ≤ 8 * (uniqueVals y \ straddle).card := by
    have hy_u : n ≤ 4 * (uniqueVals y).card := by
      rw [card_uniqueVals_eq_card_uniqueIndices]
      exact (Finset.mem_filter.mp hy).2
    have hsdiff := Finset.le_card_sdiff straddle (uniqueVals y)
    omega
  obtain ⟨p, hp⟩ := pigeonhole_phase_card hcov hrem_ge hlt_k
  set st := runState P (embed hnR y) (P.start, false) (p.val * q)
  have hnot_done : st.2 = false :=
    runState_not_done_of_runEmit_ne_nil P (embed hnR y) st q fun hnil => by
      have hempty : alignedWords b hb1 (modAt p) [] = [] := by
        dsimp only [alignedWords]
        rw [List.drop_nil]
        unfold alignedChunks
        exact dite_eq_right (by
          simp only [List.length_nil]
          omega)
      change k ≤ (extBits (modAt p) (runEmit P (embed hnR y) st q)).card at hp
      rw [hnil] at hp
      have : (extBits (modAt p) []).card = 0 := by simp [extBits, hempty]
      omega
  have hst_eq : (st.1, false) = st := Prod.ext rfl hnot_done.symm
  refine Finset.mem_biUnion.mpr ⟨(st.1, modAt p), Finset.mem_univ _,
    Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun _ h => absurd h (Finset.notMem_empty _)⟩,
        by simpa only [hst_eq] using hp, fun u hu => ?_⟩⟩
  rw [hst_eq] at hu
  have hslice_drop : sliceAt p =
      ((encodeValList b L).drop (offAt p.val)).take (sliceAt p).length :=
    hfull ▸ runEmit_phase_eq_drop_take P (embed hnR y) (P.start, false) q r p
  exact (isUniqueVal_embed_iff hnR y u).mp
    ((hML _).mp (alignedWords_sound hnR hb1 hRb L (offAt p.val) (sliceAt p) hslice_drop
      (Finset.mem_filter.mp hu).2))

/-- **Arbitrary-order `b`-bit aligned value-stream lower bound** on `R`-way multi-output branching
programs (after [Beame1991]): if `P` outputs `encodeValList b (L x)` where
`∀ v, v ∈ L x ↔ IsUniqueVal x v` (`2 ≤ n`, `n ≤ R`, `R ≤ 2 ^ b`), then
`n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 3)`. -/
theorem beame_bitStream_uniqueElements_timeSpace_lower_bound {n R b T : ℕ}
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (hRb : R ≤ 2 ^ b)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Bool)
    (hT : P.RunsInTime T)
    (hcorr : ∀ x : Fin n → Fin R, ∃ L : List (Fin R),
      P.eval x = encodeValList b L ∧ ∀ v : Fin R, v ∈ L ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 3) := by
  classical
  have hb1 : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst hb0
    norm_num at hRb
    omega
  have hn_le_T : n ≤ T :=
    le_time_of_distinguishes_id_update hn2 hnR P hT fun i₀ i₁ hne heq => by
      obtain ⟨L₀, hE₀, hM₀⟩ := hcorr (fun i => Fin.castLE hnR i)
      obtain ⟨L₁, hE₁, hM₁⟩ := hcorr
        (Function.update (fun i => Fin.castLE hnR i) i₀ (Fin.castLE hnR i₁))
      have hLeq : L₀ = L₁ := encodeValList_injective hb1 hRb (hE₀.symm.trans (heq.trans hE₁))
      exact not_isUniqueVal_update_castLE hnR hne <|
        (hM₁ _).mp (hLeq ▸ (hM₀ _).mpr (isUniqueVal_id_embed hnR i₀))
  by_cases hn4 : 4 ≤ n
  · set q := n / 2
    set r := T / q + 1
    obtain ⟨hq1, hcover, hr3, hnr⟩ : 1 ≤ q ∧ T + 1 ≤ r * q ∧ 3 ≤ r ∧ n * r ≤ 4 * T :=
      phase_params_bound hn4 hn_le_T
    by_cases hbig : n ≤ 8 * (r - 1)
    · -- Many phases: `2 * n * (r - 1) ≤ 5 * q * (r - 1) ≤ 5 * T`, giving `n ^ 2 ≤ 20 * T`.
      have h2n5q : 2 * n ≤ 5 * q := by omega
      have hr1q : (r - 1) * q ≤ T := by
        dsimp only [r]
        rw [Nat.add_sub_cancel]
        exact Nat.div_mul_le_self T q
      have h20 : n ^ 2 ≤ 20 * T := by
        have h1 : 2 * (n * (r - 1)) ≤ 5 * T := by nlinarith
        nlinarith
      nlinarith
    · -- Few interior boundaries (`8 * (r - 1) < n`): at least `⌈n/4⌉ - (r - 1) ≥ n/8` unique
      -- values sit completely aligned inside single phases.
      set k := (n + 8 * r - 1) / (8 * r)
      obtain ⟨hk1, hn_le_8rk, h4k_le, hlt_k⟩ :
          1 ≤ k ∧ n ≤ 8 * r * k ∧ 4 * k ≤ n ∧ (k - 1) * (8 * r) < n :=
        phase_k_bounds hn4 hr3 (by omega : 4 ≤ 8)
      set d := n - q - k
      let extBits (offMod : Fin b) (bits : List Bool) : Finset (Fin n) :=
        Finset.univ.filter fun u : Fin n => u.val ∈ alignedWords b hb1 offMod bits
      have hgood_sub := beame_bitStream_goodInputs_subset (by omega) hnR hb1 hRb P hT hcorr hcover
        (by omega) hk1 hlt_k
      have h1 : (goodInputs n).card * n ^ d ≤ (P.size * b) * (n ^ n * (n - k) ^ d) := by
        simpa only [Fintype.card_prod, Fintype.card_fin] using
          card_biUnion_mul_le hgood_sub fun vm => by
            have := card_cylinder_phase_vals_le (k := k) (d := d) hnR P (extBits vm.2) q (by omega)
              q ∅ (fun _ => ⟨0, by omega⟩) (vm.1, false) [] (by simp)
            simpa only [List.nil_append, Finset.card_empty, Nat.sub_zero] using this
      exact beame_final_bound hn2 (by omega) (by omega) hnr hn_le_8rk h1
        ((Nat.mul_assoc 7 P.size b).symm ▸ seven_mul_mul_le_two_pow P.size b)
  · have : n ≤ 3 := by omega
    nlinarith

end Cslib.BranchingPrograms

/-! ### Part 8: Native `Turing.MultiTapeTM` Unique-Elements time–space lower bounds -/

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

/-- **Native `Turing.MultiTapeTM` lower bound for `uniqueIndicator`** (after [Beame1991]):
every `k`-tape `State`-state machine outputting `uniqueIndicator x` on `encodeWordVec b x` within
`T` steps and visited work-tape space `s` (`2 ≤ n`, `n ≤ R`) satisfies
`n ^ 2 ≤ 64 * T * (Nat.clog 2 ((T + 1) * (n * b + 2) * |BoundedStorage| * 3) +
Nat.clog 2 (n + 1) + 3)`. -/
theorem beame_uniqueIndicator_timeSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = uniqueIndicator x) :
    n ^ 2 ≤ 64 * T *
      (Nat.clog 2 ((T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) +
        Nat.clog 2 (n + 1) + 3) := by
  have hb1 : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst hb0
    let x₀ : Fin n → Fin R := fun i => Fin.castLE hnR i
    let x₁ : Fin n → Fin R := fun _ => ⟨0, by omega⟩
    have henc0 : ∀ y : Fin n → Fin R, encodeWordVec 0 y = [] := fun y => by
      simp [encodeWordVec, List.flatMap_eq_nil_iff]
    have heq : uniqueIndicator x₀ = uniqueIndicator x₁ := by
      rw [← hcorr x₀, ← hcorr x₁, henc0 x₀, henc0 x₁]
    have hbit := congrArg (fun l : List Bool => l.getD 0 false) heq
    rw [List.getD_eq_getElem _ _ ((length_uniqueIndicator x₀).symm ▸ (by omega)),
      List.getD_eq_getElem _ _ ((length_uniqueIndicator x₁).symm ▸ (by omega)),
      getElem_uniqueIndicator _ _ (by omega), getElem_uniqueIndicator _ _ (by omega)] at hbit
    have h0 : IsUniqueVal x₀ (x₀ ⟨0, by omega⟩) := isUniqueVal_id_embed hnR ⟨0, by omega⟩
    have h1 : ¬ IsUniqueVal x₁ (x₁ ⟨0, by omega⟩) := by
      rw [isUniqueVal_iff_existsUnique]
      rintro ⟨j, _, huniq⟩
      have heq01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
        (huniq ⟨0, by omega⟩ rfl).trans (huniq ⟨1, by omega⟩ rfl).symm
      have hval := congrArg Fin.val heq01
      dsimp only at hval
      omega
    simp only [h0, decide_true, h1, decide_false] at hbit
    exact Bool.noConfusion hbit
  obtain ⟨P, hsize, hT, heval⟩ :=
    tm.exists_multiOutputBranchingProgram_runsInTime (R := R) (by omega : 0 < n) hb1 s T
  rw [← hsize]
  exact Cslib.BranchingPrograms.beame_uniqueIndicator_timeSpace_lower_bound hn2 hnR P hT
    fun x => (heval x (hspace x)).trans (hcorr x)

/-- Linear-space-parameter form of `beame_uniqueIndicator_timeSpace_lower_bound`. -/
theorem beame_uniqueIndicator_linearSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R,
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = uniqueIndicator x) :
    n ^ 2 ≤ 64 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + Nat.clog 2 (n + 1) + 5) :=
  (beame_uniqueIndicator_timeSpace_lower_bound tm hn2 hnR hspace hcorr).trans
    (Nat.mul_le_mul_left _ (by
      have := clog_boundedStorage_config_card_le (k := k) (m := n * b) (s := s) (T := T)
        (State := State)
      omega))

/-- **Native `Turing.MultiTapeTM` lower bound for arbitrary-order Unique Elements** ([Beame1991]):
every `k`-tape machine emitting `encodeValList b (L x)` where `∀ v, v ∈ L x ↔ IsUniqueVal x v`
within `T` steps and visited work-tape space `s` (`2 ≤ n`, `n ≤ R`, `R ≤ 2 ^ b`) satisfies
`n ^ 2 ≤ 128 * T * (Nat.clog 2 ((T + 1) * (n * b + 2) * |BoundedStorage| * 3) +
Nat.clog 2 b + 3)`. -/
theorem beame_uniqueElements_timeSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R, ∃ L : List (Fin R),
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeValList b L ∧
      ∀ v : Fin R, v ∈ L ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 128 * T *
      (Nat.clog 2 ((T + 1) * (n * b + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) +
        Nat.clog 2 b + 3) := by
  have hb1 : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst hb0
    norm_num at hRb
    omega
  obtain ⟨P, hsize, hT, heval⟩ :=
    tm.exists_multiOutputBranchingProgram_runsInTime (R := R) (by omega : 0 < n) hb1 s T
  rw [← hsize]
  exact beame_bitStream_uniqueElements_timeSpace_lower_bound hn2 hnR hRb P hT fun x => by
    obtain ⟨L, hout, hmem⟩ := hcorr x
    exact ⟨L, (heval x (hspace x)).trans hout, hmem⟩

/-- Linear-space-parameter form of `beame_uniqueElements_timeSpace_lower_bound`. -/
theorem beame_uniqueElements_linearSpace_lower_bound {k n R b s T : ℕ} {State : Type*}
    [Fintype State] (tm : MultiTapeTM k Bool State)
    (hn2 : 2 ≤ n) (hnR : n ≤ R) (hRb : R ≤ 2 ^ b)
    (hspace : ∀ x : Fin n → Fin R, tm.RunsInSpace (encodeWordVec b x) s)
    (hcorr : ∀ x : Fin n → Fin R, ∃ L : List (Fin R),
      (tm.runFrom (tm.initCfg (encodeWordVec b x)) T).output = encodeValList b L ∧
      ∀ v : Fin R, v ∈ L ↔ IsUniqueVal x v) :
    n ^ 2 ≤ 128 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (n * b + 2) + Nat.clog 2 b + 5) :=
  (beame_uniqueElements_timeSpace_lower_bound tm hn2 hnR hRb hspace hcorr).trans
    (Nat.mul_le_mul_left _ (by
      have := clog_boundedStorage_config_card_le (k := k) (m := n * b) (s := s) (T := T)
        (State := State)
      omega))

end Turing.MultiTapeTM
