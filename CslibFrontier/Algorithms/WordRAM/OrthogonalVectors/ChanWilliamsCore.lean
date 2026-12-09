/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.KrawtchoukAggregation
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Data.Int.ModEq
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Algebraic parity lift, cyclotomic AGHP space, and OV/PartialMatch core
Domain encodings and canonical bridges to `SplitZetaPartialMatch`, sharp degree-`k` binomial parity
lift reusing `KrawtchoukAggregation`, and cyclotomic `GF(2^(2·3^t))` + AGHP small-bias space
[AlonGoldreichHastadPeralta1992] reusing `Cslib.trinomial` for [ChanWilliams2016; Williams2005]. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.BitString Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.OrthogonalVectors Finset
public section
private theorem sq_lt_two_pow_of_logWidth {M w : ℕ} (hw : Cslib.WordRAM.logWidth 200 M ≤ w) :
    M ^ 2 < 2 ^ w := by
  have hlog : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hsq : M ^ 2 < 2 ^ (2 * (Nat.log 2 M + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hlog (by decide : 2 ≠ 0)
  have hpow : 2 * (Nat.log 2 M + 1) ≤ w := by
    have : 2 * (Nat.log 2 M + 1) ≤ Cslib.WordRAM.logWidth 200 M := by
      unfold logWidth
      omega
    omega
  exact lt_of_lt_of_le hsq (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpow)
private theorem sum_ite_eq_countP_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (∑ j : Fin n, if p (f j) then 1 else 0) = (List.ofFn f).countP p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.countP_cons, ih]
    cases p (f 0) <;> simp [Nat.add_comm]
/-- Two `d`-bit vectors are orthogonal when no coordinate is `true` in both. -/
@[expose] def isOrthogonal {d : ℕ} (a b : Cslib.BitString d) : Bool := decide (∀ j : Fin d, !(a j &&
  b j))
/-- Characterization of `isOrthogonal` in terms of coordinate disjunction. -/
theorem isOrthogonal_eq_true_iff {d : ℕ} (a b : Cslib.BitString d) : isOrthogonal a b = true ↔ ∀ j :
  Fin d, a j = false ∨ b j = false :=
  (by simp only [isOrthogonal, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff])
/-- Equivalence between `isOrthogonal` and `Cslib.Complexity.OV.Orthogonal` on `List.ofFn`. -/
theorem isOrthogonal_iff_complexityOV {d : ℕ} (a b : Cslib.BitString d) : isOrthogonal a b = true ↔
  Cslib.Complexity.OV.Orthogonal (List.ofFn a) (List.ofFn b) := by
  rw [isOrthogonal_eq_true_iff, Cslib.Complexity.OV.orthogonal_iff_forall_lt]
  simp only
   [List.length_ofFn, List.getD_eq_getElem?_getD]
  constructor
  · intro h i hi
    simp only [List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    exact h ⟨i, hi⟩
  · intro h j
    have hj := h j.val j.isLt
    simpa only [List.getElem?_ofFn, j.isLt, ↓reduceDIte,
     Option.getD_some] using hj
/-- Orthogonal Vectors instance of `n` query vectors `left` and `n` database vectors `right`. -/
structure ChanOVInstance where
  /-- Number of vectors in each set (`|A| = |B| = n`). -/
  n : ℕ
  /-- Common ambient dimension `d`. -/
  d : ℕ
  /-- Query vector list `A` of length `n`. -/
  left : Vector (Cslib.BitString d) n
  /-- Database vector list `B` of length `n`. -/
  right : Vector (Cslib.BitString d) n
namespace ChanOVInstance
/-- Exact per-query `#OV` counts: entry `i` is `#{j < n | left[i] ⊥ right[j]}`. -/
@[expose] def perQueryCounts (I : ChanOVInstance) : List ℕ := List.ofFn fun i : Fin I.n => ∑ j : Fin
  I.n, if isOrthogonal I.left[i.val] I.right[j.val] then 1 else 0
/-- Decision predicate: whether there exists an orthogonal pair `(left[i], right[j])`. -/
@[expose] def hasOrthogonalPair (I : ChanOVInstance) : Prop := ∃ i j : Fin I.n, isOrthogonal
  I.left[i.val] I.right[j.val] = true
/-- Canonical embedding into the general `Cslib.Complexity.OV` instance carrier. -/
@[expose] def toComplexityOV (I : ChanOVInstance) : List (List Bool) × List (List Bool) :=
  (List.ofFn fun i : Fin I.n => List.ofFn I.left[i.val], List.ofFn fun j : Fin I.n => List.ofFn
  I.right[j.val])
/-- `I.hasOrthogonalPair` matches membership of `I.toComplexityOV` in `Cslib.Complexity.OV`. -/
theorem hasOrthogonalPair_iff_mem_OV (I : ChanOVInstance) : I.hasOrthogonalPair ↔ I.toComplexityOV ∈
  Cslib.Complexity.OV := by
  simp only [hasOrthogonalPair, toComplexityOV, Cslib.Complexity.OV, Set.mem_ofPred_eq,
   List.mem_ofFn]
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (isOrthogonal_iff_complexityOV _ _).mp hij⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩
    exact ⟨i, j, (isOrthogonal_iff_complexityOV _ _).mpr
     hij⟩
/-- `I.perQueryCounts` equals canonical `sharpOV` on `(I.toComplexityOV.2, I.toComplexityOV.1)`. -/
theorem perQueryCounts_eq_sharpOV (I : ChanOVInstance) :
    I.perQueryCounts = sharpOV (I.toComplexityOV.2, I.toComplexityOV.1) := by
  simp only [perQueryCounts, sharpOV, toComplexityOV, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < I.n := by simpa using hi
  simp only [List.getElem_ofFn, Function.comp_apply]
  rw [← sum_ite_eq_countP_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : isOrthogonal I.left[i] I.right[j.val] =
      decide (Cslib.Complexity.OV.Orthogonal (List.ofFn I.right[j.val])
        (List.ofFn I.left[i])) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, isOrthogonal_iff_complexityOV]
    simp only [Cslib.Complexity.OV.orthogonal_iff_forall_lt, List.length_ofFn]
    exact ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  rw [hiff]
/-- Flat unsigned word-RAM encoding `[n, d] ++ left_bits ++ right_bits` (`0`/`1` row-major). -/
@[expose] def encode (I : ChanOVInstance) : List ℕ := I.n :: I.d :: ((List.ofFn fun i : Fin I.n =>
  List.ofFn fun j : Fin I.d => (I.left[i.val] j).toNat).flatten ++ (List.ofFn fun i : Fin I.n =>
  List.ofFn fun j : Fin I.d => (I.right[i.val] j).toNat).flatten)
/-- Canonical logarithmic word-width floor admitting `I` and all internal envelopes. -/
@[expose] def admittedWidth (I : ChanOVInstance) : ℕ := Cslib.WordRAM.logWidth 200 (I.n + I.d + 2)
/-- Length of the flat encoding is `2 + 2 * n * d`. -/
theorem length_encode (I : ChanOVInstance) : I.encode.length = 2 + 2 * I.n * I.d := by
  simp only [encode, List.length_cons, List.length_append, List.length_flatten, List.map_ofFn,
   List.sum_ofFn, Function.comp_apply, List.length_ofFn, Finset.sum_const, Finset.card_univ,
   Fintype.card_fin, smul_eq_mul]
  ring
private theorem inputFits_of_two_blocks {w m n d : ℕ} {enc : List ℕ}
    (hlen : enc.length = 2 + 2 * n * d) (hsq : (n + m + 2) ^ 2 < 2 ^ w) (hmd : d ≤ m)
    (hmem : ∀ x ∈ enc, x = n ∨ x = d ∨ x ≤ 2) : InputFits w enc := by
  have hlin : n + m + 2 ≤ (n + m + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  refine ⟨by rw [Fits, hlen]; exact lt_of_le_of_lt (by rw [sq]; nlinarith) hsq, fun x hx => ?_⟩
  rcases hmem x hx with rfl | rfl | hx2 <;> exact lt_of_le_of_lt (by omega) hsq
private theorem mem_two_matrix_encode {n d : ℕ} {f g : Fin n → Fin d → ℕ}
    (hf : ∀ i j, f i j ≤ 2) (hg : ∀ i j, g i j ≤ 2) {x : ℕ}
    (hx : x ∈ n :: d :: ((List.ofFn fun i => List.ofFn (f i)).flatten ++
      (List.ofFn fun i => List.ofFn (g i)).flatten)) : x = n ∨ x = d ∨ x ≤ 2 := by
  simp only [List.mem_cons, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
  rcases hx with rfl | rfl | ⟨_, ⟨i, rfl⟩, hx⟩ | ⟨_, ⟨i, rfl⟩, hx⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact Or.inr (Or.inr (hf i j))
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact Or.inr (Or.inr (hg i j))
/-- Every width `w ≥ I.admittedWidth` satisfies `InputFits w I.encode`. -/
theorem inputFits (I : ChanOVInstance) {w : ℕ} (hw : I.admittedWidth ≤ w) : InputFits w I.encode :=
  inputFits_of_two_blocks I.length_encode (sq_lt_two_pow_of_logWidth hw) le_rfl fun _ hx =>
    mem_two_matrix_encode (fun i j => by cases I.left[i.val] j <;> decide)
      (fun i j => by cases I.right[i.val] j <;> decide) hx
end ChanOVInstance
/-- Whether a partial-match query `q : Fin d → Option Bool` (`none` = wildcard `*`, `some b` =
literal bit `b`) matches a binary string `x : Cslib.BitString d`. -/
@[expose] def partialMatchPred {d : ℕ} (q : Fin d → Option Bool) (x : Cslib.BitString d) : Bool :=
  decide (∀ j : Fin d, (match q j with | none => true | some b => x j == b) = true)
/-- Trit code for partial-match query symbols: `none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`. -/
@[expose] def querySymCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2
/-- An All-Queries Batch Partial Match instance of `n` database strings over `{0, 1}^d` and `n`
queries over `{0, 1, *}^d`. -/
structure BatchPartialMatchInstance where
  /-- Number of database strings and number of queries. -/
  n : ℕ
  /-- String length `d`. -/
  d : ℕ
  /-- Database strings `D ⊆ {0, 1}^d`. -/
  db : Vector (Cslib.BitString d) n
  /-- Partial-match queries `Q ⊆ {0, 1, *}^d`. -/
  queries : Vector (Fin d → Option Bool) n
namespace BatchPartialMatchInstance
/-- Exact per-query match counts: entry `i` is `#{j < n | queries[i] matches db[j]}`. -/
@[expose] def perQueryCounts (P : BatchPartialMatchInstance) : List ℕ := List.ofFn fun i : Fin P.n
  => ∑ j : Fin P.n, if partialMatchPred P.queries[i.val] P.db[j.val] then 1 else 0
/-- Exact `2d`-bit reduction from Batch Partial Match to `ChanOVInstance`: database `0 ↦ (0, 1)`,
`1 ↦ (1, 0)`; query `0 ↦ (1, 0)`, `1 ↦ (0, 1)`, `* ↦ (0, 0)`. -/
@[expose] def toOV (P : BatchPartialMatchInstance) : ChanOVInstance where
  n := P.n
  d := 2 * P.d
  left := Vector.ofFn fun i : Fin P.n => fun k : Fin (2 * P.d) =>
    let q := P.queries[i.val] ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then q == some false else q == some true
  right := Vector.ofFn fun j : Fin P.n => fun k : Fin (2 * P.d) =>
    let b := P.db[j.val] ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then b else !b
/-- The `2d`-bit reduction preserves exact per-query match counts. -/
theorem toOV_perQueryCounts (P : BatchPartialMatchInstance) : P.toOV.perQueryCounts =
  P.perQueryCounts := by
  simp only [ChanOVInstance.perQueryCounts, perQueryCounts, toOV]
  refine List.ext_getElem (by simp)
   fun i hi _ => ?_
  have hi' : i < P.n := (by simpa using hi)
  simp only [List.getElem_ofFn,
   Vector.getElem_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : isOrthogonal (fun k : Fin (2 * P.d) =>
        let q := P.queries[i] ⟨k.val / 2, (by omega)⟩
        if k.val % 2 = 0 then q == some false else q == some true)
      (fun k : Fin (2 * P.d) =>
        let b := P.db[j.val] ⟨k.val / 2, (by omega)⟩
        if k.val % 2 = 0 then b else !b) =
      partialMatchPred P.queries[i] P.db[j.val] := by
    rw [Bool.eq_iff_iff, isOrthogonal_eq_true_iff]
    simp only [partialMatchPred, decide_eq_true_eq]
    constructor
    · intro h coord
      have h0 := h ⟨2 * coord.val, (by omega)⟩
      have h1 := h ⟨2 * coord.val + 1,
       (by omega)⟩
      have hd0 : (2 * coord.val) / 2 = coord.val := (by omega)
      have hd1 : (2 *
       coord.val + 1) / 2 = coord.val := (by omega)
      have hm0 : (2 * coord.val) % 2 = 0 :=
       (by omega)
      have hm1 : (2 * coord.val + 1) % 2 = 1 := (by omega)
      simp only [hd0, hm0,
       ↓reduceIte, Fin.eta] at h0
      simp only [hd1, hm1, one_ne_zero, ↓reduceIte, Fin.eta] at h1
      cases hq : P.queries[i] coord with
      | none => trivial
      | some b =>
        cases b <;> cases hb : P.db[j.val] coord <;> simp [hq, hb] at h0 h1 ⊢
    · intro h k
      have hk := h ⟨k.val / 2, (by omega)⟩
      split_ifs with hmod <;>
        cases hq : P.queries[i] ⟨k.val / 2, by omega⟩ with
        | none => simp
        | some b =>
          rw [hq] at hk
          cases b <;> cases hb : P.db[j.val] ⟨k.val / 2, by omega⟩ <;> simp [hb] at hk ⊢
  rw [hiff]
/-- Flat unsigned word-RAM encoding `[n, d] ++ db_bits ++ query_trits` via `querySymCode`. -/
@[expose] def encode (P : BatchPartialMatchInstance) : List ℕ := P.n :: P.d :: ((List.ofFn fun j :
  Fin P.n => List.ofFn fun k : Fin P.d => (P.db[j.val] k).toNat).flatten ++ (List.ofFn fun i : Fin
  P.n => List.ofFn fun k : Fin P.d => querySymCode (P.queries[i.val] k)).flatten)
/-- Canonical logarithmic word-width floor admitting `P` and its `2d`-bit `#OV` reduction. -/
@[expose] def admittedWidth (P : BatchPartialMatchInstance) : ℕ := Cslib.WordRAM.logWidth 200 (P.n +
  2 * P.d + 2)
/-- Length of `P.encode` is `2 + 2 * n * d`. -/
theorem length_encode (P : BatchPartialMatchInstance) : P.encode.length = 2 + 2 * P.n * P.d := by
  simp only [encode, List.length_cons, List.length_append, List.length_flatten, List.map_ofFn,
   List.sum_ofFn, Function.comp_apply, List.length_ofFn, Finset.sum_const, Finset.card_univ,
   Fintype.card_fin, smul_eq_mul]
  ring
/-- Canonical embedding of `BatchPartialMatchInstance` into `SplitZetaPartialMatch`'s
`PartialMatchInstance`. -/
@[expose] def toPartialMatchInstance (P : BatchPartialMatchInstance) : PartialMatchInstance where
  dim := P.d
  db := List.ofFn fun j : Fin P.n => List.ofFn P.db[j.val]
  queries := List.ofFn fun i : Fin P.n => List.ofFn fun k : Fin P.d =>
    match P.queries[i.val] k with
    | none => WildcardSym.star
    | some false => WildcardSym.zero
    | some true => WildcardSym.one
/-- `P.perQueryCounts` matches canonical `sharpPartialMatch P.toPartialMatchInstance`. -/
theorem perQueryCounts_eq_sharpPartialMatch (P : BatchPartialMatchInstance) :
    P.perQueryCounts = sharpPartialMatch P.toPartialMatchInstance := by
  simp only [perQueryCounts, sharpPartialMatch, toPartialMatchInstance, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < P.n := by simpa using hi
  simp only [List.getElem_ofFn, Function.comp_apply]
  rw [← sum_ite_eq_countP_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : partialMatchPred P.queries[i] P.db[j.val] =
      decide (MatchesWildcard (List.ofFn P.db[j.val])
        (List.ofFn fun k : Fin P.d => match P.queries[i] k with
          | none => WildcardSym.star
          | some false => WildcardSym.zero
          | some true => WildcardSym.one)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [partialMatchPred, MatchesWildcard, decide_eq_true_eq, List.length_ofFn,
      List.getD_eq_getElem?_getD]
    constructor
    · intro h k hk
      have hk' := h ⟨k, hk⟩
      simp only [List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]
      cases hq : P.queries[i] ⟨k, hk⟩ with
      | none => trivial
      | some b =>
        rw [hq] at hk'
        cases b <;> cases hb : P.db[j.val] ⟨k, hk⟩ <;> simp [hb] at hk' ⊢
    · intro h k
      have hk' := h k.val k.isLt
      simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.getD_some] at hk'
      cases hq : P.queries[i] k with
      | none => rfl
      | some b =>
        rw [hq] at hk'
        cases b <;> cases hb : P.db[j.val] k <;> simp [hb] at hk' ⊢
  rw [hiff]
/-- Every width `w ≥ P.admittedWidth` satisfies `InputFits w P.encode`. -/
theorem inputFits (P : BatchPartialMatchInstance) {w : ℕ} (hw : P.admittedWidth ≤ w) : InputFits w
    P.encode :=
  ChanOVInstance.inputFits_of_two_blocks P.length_encode (sq_lt_two_pow_of_logWidth hw) (by omega)
    fun _ hx => ChanOVInstance.mem_two_matrix_encode
      (fun j k => by cases P.db[j.val] k <;> decide)
      (fun i k => by cases P.queries[i.val] k with | none => decide | some b => cases b <;> decide)
      hx
end BatchPartialMatchInstance
/-- Degree-`k` binomial-basis parity lift `F_k(w) = ∑_{q=0}^k krawtchoukWeight q · C(w, q)`. -/
@[expose] def binomParityLift (k w : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (k + 1), krawtchoukWeight q * (w.choose q : ℤ)
/-- Exact identity for `w ≤ k`: `F_k(w) = 1[2 ∣ w]` holds over `ℤ` (reusing
`sum_krawtchoukWeight_mul_choose`). -/
theorem binomParityLift_eq_of_le {k w : ℕ} (hw : w ≤ k) : binomParityLift k w = if Even w then 1
  else 0 := by
  unfold binomParityLift
  have hsub : Finset.range (w + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_mono (Nat.add_le_add_right hw 1)
  have heq : ∑ q ∈ Finset.range (k + 1), krawtchoukWeight q * (w.choose q : ℤ) =
      ∑ q ∈ Finset.range (w + 1), krawtchoukWeight q * (w.choose q : ℤ) := by
    symm
    refine Finset.sum_subset hsub fun q _ hnot => ?_
    have hgt : w < q := by simp only [Finset.mem_range] at hnot; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [heq, sum_krawtchoukWeight_mul_choose]
/-- Sharp degree-`k` binomial parity lift: `binomParityLift k w ≡ 1[Even w] (mod 2^k)`. -/
theorem binomParityLift_modEq_two_pow {k : ℕ} (hk : 1 ≤ k) (w : ℕ) : binomParityLift k w ≡ (if Even
  w then 1 else 0) [ZMOD ((2 : ℤ) ^ k)] := by
  by_cases hwk : w ≤ k
  · rw [binomParityLift_eq_of_le hwk]
  · rw [← binomParityLift_eq_of_le (le_refl w), Int.modEq_iff_dvd]
    unfold binomParityLift
    have hsub : Finset.range (k + 1) ⊆ Finset.range (w + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_sdiff_eq_sub hsub]
    refine Finset.dvd_sum fun q hq => ?_
    have hqk : k < q := by
      have hnot := (Finset.mem_sdiff.mp hq).2
      rw [Finset.mem_range] at hnot
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) (by omega)) _) _
/-- Degree sharpness: truncating `binomParityLift` at `k - 1` fails at `w = k` by `±2^(k-1)`. -/
theorem binomParityLift_degree_sharp {k : ℕ} (hk : 1 ≤ k) : binomParityLift (k - 1) k - (if Even k
  then 1 else 0) ≡ (-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k - 1) [ZMOD ((2 : ℤ) ^ k)] ∧ ¬(binomParityLift
  (k - 1) k ≡ (if Even k then 1 else 0) [ZMOD ((2 : ℤ) ^ k)]) := by
  have hexact : binomParityLift k k = if Even k then 1 else 0 := binomParityLift_eq_of_le le_rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hdiff : binomParityLift m (m + 1) - (if Even (m + 1) then 1 else 0) =
      (-1 : ℤ) ^ (m + 2) * (2 : ℤ) ^ m := by
    rw [← hexact]
    unfold binomParityLift
    conv_lhs => rhs; rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
    change _ - (_ + (-1 : ℤ) ^ (m + 1) * (2 : ℤ) ^ m) = _
    rw [pow_succ]
    ring
  refine ⟨by simpa using hdiff ▸ Int.ModEq.refl _, fun hmod => ?_⟩
  rw [Int.modEq_iff_dvd] at hmod
  have hdvd : (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ m := by
    have h1 : (2 : ℤ) ^ (m + 1) ∣ -(binomParityLift m (m + 1) - (if Even (m + 1) then 1 else 0)) :=
      by simpa [sub_eq_add_neg, add_comm] using hmod
    rw [hdiff] at h1
    have h2 : (2 : ℤ) ^ (m + 1) ∣ (-1 : ℤ) ^ (m + 2) * (2 : ℤ) ^ m := dvd_neg.mp h1
    have hmul := dvd_mul_of_dvd_right h2 ((-1 : ℤ) ^ (m + 2))
    have hsq : (-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ (m + 2) = 1 := by rw [← mul_pow]; norm_num
    rwa [← mul_assoc, hsq, one_mul] at hmul
  have hle := Int.le_of_dvd (by positivity) hdvd
  have hlt : (2 : ℤ) ^ m < (2 : ℤ) ^ (m + 1) :=
    pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) (by omega)
  linarith
/-- Executable word multiplication in `GF(2)[X] / (X^m + X^(m/2) + 1)` on `m`-bit words. -/
@[expose] def gfMulWord (m a b : ℕ) : ℕ :=
  let modPoly := 2 ^ m + 2 ^ (m / 2) + 1
  (List.range m).foldl
    (fun st i =>
      let acc := if (b >>> i) % 2 = 1 then st.1 ^^^ st.2 else st.1; let doubled := st.2 * 2
      let cur := if doubled ≥ 2 ^ m then doubled ^^^ modPoly else doubled
      (acc, cur))
    (0, a) |>.1
/-- Executable word-level inner product modulo 2 of the lowest `m` bits of `u` and `v`. -/
@[expose] def gfDotBit (m u v : ℕ) : ℕ :=
  let prod := (u &&& v)
  ((List.range m).foldl (fun acc i =>
    acc ^^^ ((prod >>> i) % 2)) 0) % 2
private theorem sum_two_pow_range (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
private theorem testBit_two_mul (a k : ℕ) : (a * 2).testBit k = if k = 0 then false else a.testBit
  (k - 1) := by
  rw [Nat.mul_comm]
  cases k with | zero => simp [Nat.testBit_zero] | succ k => simp [Nat.testBit_succ]
private theorem testBit_add_two_pow_lt {r m i : ℕ} (hr : r < 2 ^ m) : (2 ^ m + r).testBit i =
  (decide (i = m) || r.testBit i) := by
  have h1 : 2 ^ m + r = 2 ^ m * 1 + r := (by ring)
  rw [h1, Nat.testBit_two_pow_mul_add _ hr]
  by_cases him : i < m
  · have hne : i ≠ m := (by omega)
    simp [him, hne]
  · have hrt : r.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr
     (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hrt, Bool.or_false]
    by_cases heq : i = m
    · subst heq
      simp [Nat.testBit_zero]
    · have hpos : 1 ≤ i - m := (by omega)
      have h1lt : 1 < 2 ^ (i - m) := (calc
        1 < 2 ^ 1 := (by decide)
        _ ≤ 2 ^ (i - m) := Nat.pow_le_pow_right (by decide) hpos)
      simp [him, heq,
       Nat.testBit_lt_two_pow h1lt]
private theorem xor_add_two_pow {r s m : ℕ} (hr : r < 2 ^ m) (hs : s < 2 ^ m) : (2 ^ m + r) ^^^ (2 ^
  m + s) = r ^^^ s := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_xor,
   testBit_add_two_pow_lt hr, testBit_add_two_pow_lt hs]
  exact if him : (i = m) then
   (by subst him; simp [Nat.testBit_lt_two_pow hr, Nat.testBit_lt_two_pow hs]) else (by simp [him])
private theorem half_pow_add_one_lt {m : ℕ} (hm : 2 ≤ m) : 2 ^ (m / 2) + 1 < 2 ^ m := by
  have h1 : 2 ^ (m / 2) + 2 ^ (m / 2) ≤ 2 ^ m :=
   (by rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 1
   < 2 ^ (m / 2) := (calc
    1 < 2 ^ 1 := (by decide)
    _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by decide) (by omega))
  omega
private theorem gfMulStep_lt {m a : ℕ} (hm : 2 ≤ m) (ha : a < 2 ^ m) :
    let modPoly := 2 ^ m + 2 ^ (m / 2) + 1
    (if a * 2 ≥ 2 ^ m then (a * 2) ^^^ modPoly else a * 2) < 2 ^ m := by
  dsimp only
  split_ifs with hge
  · have hr : a * 2 - 2 ^ m < 2 ^ m := (by omega)
    have hs : 2 ^ (m / 2) + 1 < 2 ^ m :=
     half_pow_add_one_lt hm
    have heq : a * 2 = 2 ^ m + (a * 2 - 2 ^ m) := (by omega)
    rw [heq,
     Nat.add_assoc, xor_add_two_pow hr hs]
    exact Nat.xor_lt_two_pow hr hs
  · omega
private theorem testBit_top_iff {m a : ℕ} (hm : 1 ≤ m) (ha : a < 2 ^ m) : (2 ^ m ≤ a * 2) ↔
  a.testBit (m - 1) = true := by
  have hm1 : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hlt : a % 2 ^ (m - 1) < 2 ^ (m - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hdiv : a / 2 ^
   (m - 1) < 2 := (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hm1]; exact ha)
  have hdm : a = 2 ^ (m - 1) * (a / 2 ^ (m - 1)) + a % 2 ^ (m - 1) := (Nat.div_add_mod _ _).symm
  have htb : a.testBit (m - 1) = (a / 2 ^ (m - 1)).testBit 0 := by
    conv_lhs => rw [hdm, Nat.testBit_two_pow_mul_add _ hlt]
    simp
  rw [htb, Nat.testBit_zero]
  match hq : a / 2 ^ (m - 1) with
  | 0 =>
    rw [hq, mul_zero, zero_add] at hdm
    simp only [Nat.zero_mod, zero_ne_one, decide_false,
     Bool.false_eq_true, iff_false, not_le]
    omega
  | 1 =>
      rw [hq, mul_one] at hdm
      simp only [Nat.one_mod, decide_true, iff_true]
      omega
  | _ + 2 => omega
private theorem gfMulStep_testBit {m a i : ℕ} (hm : 2 ≤ m) (ha : a < 2 ^ m) (hi : i < m) :
    let modPoly := 2 ^ m + 2 ^ (m / 2) + 1
    (if a * 2 ≥ 2 ^ m then (a * 2) ^^^ modPoly else a * 2).testBit i =
      xor (if i = 0 then false else a.testBit (i - 1))
        (a.testBit (m - 1) && (decide (i = m / 2) || decide (i = 0))) := by
  dsimp only
  have htop := testBit_top_iff (by omega : 1 ≤ m) ha
  have hmod_bit : (2 ^ m + 2 ^ (m / 2) + 1).testBit i = (decide (i = m / 2) || decide (i = 0)) := by
    rw [Nat.add_assoc, testBit_add_two_pow_lt (half_pow_add_one_lt hm)]
    have hne : i ≠ m :=
     (by omega)
    have h1lt : 1 < 2 ^ (m / 2) := (calc
      1 < 2 ^ 1 := (by decide)
      _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by decide) (by omega))
    rw [decide_eq_false hne,
     Bool.false_or, testBit_add_two_pow_lt h1lt]
    by_cases hi0 : i = 0
    · subst hi0
      simp [Nat.testBit_zero]
    · have hlt1 : 1 < 2 ^ i := (calc
        1 < 2 ^ 1 := (by decide)
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega))
      simp [hi0, Nat.testBit_lt_two_pow
       hlt1]
  by_cases hge : a * 2 ≥ 2 ^ m
  · rw [ite_eq_left hge, Nat.testBit_xor, testBit_two_mul, hmod_bit, htop.mp hge, Bool.true_and]
  · have hf : a.testBit (m - 1) = false := by
      cases h : a.testBit (m - 1)
      · rfl
      · exact absurd (htop.mpr h) hge
    rw [ite_eq_right hge, testBit_two_mul, hf, Bool.false_and, Bool.xor_false]
private theorem gfMulWord_lt {m a b : ℕ} (hm : 2 ≤ m) (ha : a < 2 ^ m) : gfMulWord m a b < 2 ^ m :=
  by
  unfold gfMulWord
  suffices ∀ l : List ℕ, ∀ acc cur, acc < 2 ^ m → cur < 2 ^ m → (l.foldl (fun st i =>
        let acc' := if (b >>> i) % 2 = 1 then st.1 ^^^ st.2 else st.1; let doubled := st.2 * 2
        let cur' := if doubled ≥ 2 ^ m then doubled ^^^ (2 ^ m + 2 ^ (m / 2) + 1) else doubled
        (acc', cur')) (acc, cur)).1 < 2 ^ m by
    exact this (List.range m) 0 a (Nat.two_pow_pos m) ha
  intro l
  induction l with
  | nil => intro acc cur hacc _; exact hacc
  | cons i rest ih =>
    intro acc cur hacc hcur
    simp only [List.foldl_cons]
    refine ih _ _ ?_ (gfMulStep_lt hm hcur)
    split_ifs
    · exact Nat.xor_lt_two_pow hacc hcur
    · exact hacc
private theorem shiftRight_mod_two_eq_testBit (n k : ℕ) : (n >>> k) % 2 = (n.testBit k).toNat := by
  rw [Nat.shiftRight_eq_div_pow]
  have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have htb : n.testBit k = (n / 2 ^ k).testBit 0 := by
    conv_lhs => rw [← Nat.div_add_mod n (2 ^ k), Nat.testBit_two_pow_mul_add _ hlt]
    simp
  rw [htb, Nat.testBit_zero]
  have hmod2 : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  exact if
   h1 : (n / 2 ^ k % 2 = 1) then (by simp [h1]) else
   (by have h0 : n / 2 ^ k % 2 = 0 := (by omega); simp [h0])
private theorem gfDotBit_eq_mod_two (m u v : ℕ) : gfDotBit m u v = (∑ i : Fin m, if (u.testBit i.val
  && v.testBit i.val) then 1 else 0) % 2 := by
  unfold gfDotBit
  suffices ∀ k : ℕ, ∀ acc : ℕ,
      ((List.range k).foldl (fun a i => a ^^^ (((u &&& v) >>> i) % 2)) acc) % 2 =
        (acc % 2 + ∑ i ∈ Finset.range k, if (u.testBit i && v.testBit i) then 1 else 0) % 2 by
    have h0 := this m 0
    rw [Fin.sum_univ_eq_sum_range (fun i => if (u.testBit i && v.testBit i)
     then 1 else 0)]
    simpa only [Nat.zero_mod, zero_add] using h0
  intro k
  induction k with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
     Finset.sum_range_succ]
    have hbit : ((u &&& v) >>> k) % 2 = if (u.testBit k && v.testBit k) then 1 else 0 := by
      rw [shiftRight_mod_two_eq_testBit, Nat.testBit_and]
      cases (u.testBit k && v.testBit k) <;> rfl
    have hxor_mod : ∀ x y : ℕ, (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
      intro x y
      have h1 := shiftRight_mod_two_eq_testBit (x ^^^ y) 0
      have h2 :=
       shiftRight_mod_two_eq_testBit x 0
      have h3 := shiftRight_mod_two_eq_testBit y 0
      simp only
       [Nat.shiftRight_zero] at h1 h2 h3
      rw [h1, h2, h3, Nat.testBit_xor]
      cases x.testBit 0 <;> cases y.testBit 0 <;> decide
    rw [hxor_mod, ih acc, hbit]
    cases (u.testBit k && v.testBit k) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
private theorem bool_dotProduct_eq_decide_gfDotBit {m : ℕ} (u v : ℕ) : ((fun i : Fin m => u.testBit
  i.val) ⬝ᵥ (fun i : Fin m => v.testBit i.val)) = (gfDotBit m u v == 1) := by
  rw [gfDotBit_eq_mod_two]
  have hdot : ∀ (s : Finset (Fin m)), (∑ i ∈ s, (u.testBit i.val * v.testBit i.val)) =
        decide ((∑ i ∈ s, if (u.testBit i.val && v.testBit i.val) then 1 else 0) % 2 = 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, Nat.zero_mod, zero_ne_one, decide_false]
        rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      change xor (u.testBit a.val && v.testBit
       a.val) _ = _
      set S := ∑ i ∈ s, if (u.testBit i.val && v.testBit i.val) then 1 else 0
      have
       hmod2 : S % 2 < 2 := Nat.mod_lt _ (by decide)
      cases (u.testBit a.val && v.testBit a.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Bool.false_xor]
      · simp only [↓reduceIte, Bool.true_xor]
        by_cases h1 : S % 2 = 1
        · have h0 : (1 + S) % 2 = 0 := (by omega)
          simp [h1, h0]
        · have h0 : S % 2 = 0 := (by omega)
          have h1' : (1 + S) % 2 = 1 := (by omega)
          simp [h0,
           h1']
  have hfin := hdot Finset.univ
  simpa only [dotProduct, BEq.beq, decide_eq_true_eq] using hfin
/-- Unsigned wrap-free block count recovery `(2 * Y + S / 2) / S - bsz = cOrth`. -/
theorem exact_block_count_recovery {S s1 bsz cOrth err Y : ℕ} (hS_even : 2 ∣ S) (hS_pos : 0 < S)
  (hbsz : bsz ≤ s1) (hc : cOrth ≤ bsz) (hbias : 2 * s1 * err < S) (hY : |(2 * (Y : ℤ)) - (((bsz +
  cOrth) * S : ℕ) : ℤ)| ≤ (((bsz - cOrth) * err : ℕ) : ℤ)) : bsz * S ≤ 2 * Y + S / 2 ∧ (2 * Y + S /
  2) / S - bsz = cOrth := by
  obtain ⟨halfS, rfl⟩ := hS_even
  have hhalf_pos : 0 < halfS := (by omega)
  have herr_lt : (bsz -
   cOrth) * err < halfS :=
   (by have h1 : (bsz - cOrth) * err ≤ s1 * err := Nat.mul_le_mul_right err (by omega); nlinarith)
  rw [abs_le] at hY
  have hlo : (bsz + cOrth) * (2 * halfS) ≤ 2 * Y + halfS := by
    have h1 := hY.1
    push_cast at h1
    have h2 : ((bsz - cOrth : ℕ) : ℤ) * (err : ℤ) < (halfS : ℤ) := by exact_mod_cast herr_lt
    have : ((bsz : ℤ) + (cOrth : ℤ)) * (2 * (halfS : ℤ)) ≤ 2 * (Y : ℤ) + (halfS : ℤ) := by
      linarith
    exact_mod_cast this
  have hhi : 2 * Y + halfS < (bsz + cOrth + 1) * (2 * halfS) := by
    have h1 := hY.2
    push_cast at h1
    have h2 : ((bsz - cOrth : ℕ) : ℤ) * (err : ℤ) < (halfS : ℤ) := by exact_mod_cast herr_lt
    have : 2 * (Y : ℤ) + (halfS : ℤ) < ((bsz : ℤ) + (cOrth : ℤ) + 1) * (2 * (halfS : ℤ)) := by
      linarith
    exact_mod_cast this
  have hdiv2 : 2 * halfS / 2 = halfS :=
   (by omega)
  rw [hdiv2]
  have hdiv_eq : (2 * Y + halfS) / (2 * halfS) = bsz + cOrth := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · simpa [Nat.mul_comm] using hlo
    · simpa [Nat.mul_comm] using hhi
  refine ⟨?_, ?_⟩
  · calc bsz * (2 * halfS) ≤ (bsz + cOrth) * (2 * halfS) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ ≤ 2 * Y + halfS := hlo
  · rw [hdiv_eq]
    omega
private def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
private theorem boolToZ2_xor (b1 b2 : Bool) :
    boolToZ2 (xor b1 b2) = boolToZ2 b1 + boolToZ2 b2 := by
  cases b1 <;> cases b2 <;> simp only [boolToZ2, Bool.xor_false, Bool.false_xor, Bool.xor_self,
    Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  exact (rfl : (0 : ZMod 2) = 1 + 1)
private theorem sum_testBit_two_pow_eq (k : ℕ) :
    ∀ n < 2 ^ k, ∑ i ∈ Finset.range k, (if n.testBit i then 2 ^ i else 0) = n := by
  induction k with
  | zero =>
      intro n hn
      simp only [Finset.range_zero, Finset.sum_empty]
      omega
  | succ k ih =>
    intro n hn
    rw [Finset.sum_range_succ]
    have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hsum : ∑ i ∈ Finset.range k, (if n.testBit i then 2 ^ i else 0) = n % 2 ^ k := by
      rw [← ih (n % 2 ^ k) hlt]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [Nat.testBit_mod_two_pow, decide_eq_true hik, Bool.true_and]
    rw [hsum]
    have hdiv_lt : n / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, ← pow_succ]
      exact hn
    have hdm : 2 ^ k * (n / 2 ^ k) + n % 2 ^ k = n := Nat.div_add_mod n (2 ^ k)
    have htb : n.testBit k = (n / 2 ^ k).testBit 0 := by
      conv_lhs => rw [← hdm, Nat.testBit_two_pow_mul_add _ hlt]
      simp
    rw [htb, Nat.testBit_zero]
    match hq : n / 2 ^ k with
    | 0 =>
        rw [hq] at hdm
        simp
        omega
    | 1 =>
        rw [hq] at hdm
        simp
        omega
    | _ + 2 => omega
private theorem testBit_sum_bool_two_pow (k : ℕ) :
    ∀ (v : Fin k → Bool) (r : Fin k),
      (∑ j : Fin k, if v j then 2 ^ j.val else 0).testBit r.val = v r := by
  induction k with
  | zero => intro _ r; exact r.elim0
  | succ k ih =>
    intro v r
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt : ∑ j : Fin k, (if v j.castSucc then 2 ^ j.val else 0) < 2 ^ k := by
      have hle : ∑ j : Fin k, (if v j.castSucc then 2 ^ j.val else 0) ≤
          ∑ j ∈ Finset.range k, 2 ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => 2 ^ j)]
        exact Finset.sum_le_sum fun j _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      have hsum := sum_two_pow_range k
      omega
    by_cases hrl : r.val < k
    · let r' : Fin k := ⟨r.val, hrl⟩
      have hcast : r = r'.castSucc := Fin.ext rfl
      rw [hcast, Fin.val_castSucc]
      by_cases hlast : v (Fin.last k) = true
      · rw [ite_eq_left hlast, add_comm, testBit_add_two_pow_lt hlt]
        rw [decide_eq_false (by omega : r'.val ≠ k), Bool.false_or]
        exact ih (fun j => v j.castSucc) r'
      · rw [ite_eq_right hlast, add_zero]
        exact ih (fun j => v j.castSucc) r'
    · have hreq : r = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hreq, Fin.val_last]
      by_cases hlast : v (Fin.last k) = true
      · rw [ite_eq_left hlast, add_comm, testBit_add_two_pow_lt hlt]
        simp [hlast]
      · rw [ite_eq_right hlast, add_zero, Nat.testBit_lt_two_pow hlt]
        exact (Bool.eq_false_iff.mpr hlast).symm
private noncomputable def trinomialBitsEquiv (t : ℕ) :
    Cslib.TrinomialField t ≃+ Cslib.BitString (2 * 3 ^ t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hirr : Irreducible (Cslib.trinomial t) := Cslib.irreducible_trinomial t
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have hdim : pb.dim = 2 * 3 ^ t := by rw [AdjoinRoot.powerBasis_dim, Cslib.natDegree_trinomial]
  let B : Module.Basis (Fin (2 * 3 ^ t)) (ZMod 2) (Cslib.TrinomialField t) :=
    pb.basis.reindex (finCongr hdim)
  exact
    { toFun := fun x i => decide (B.repr x i = 1)
      invFun := fun v => ∑ i : Fin (2 * 3 ^ t), boolToZ2 (v i) • B i
      left_inv := fun x => by
        dsimp only; conv_rhs => rw [← B.sum_repr x]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∀ c : ZMod 2, boolToZ2 (decide (c = 1)) = c := fun c => by fin_cases c <;> rfl
        rw [this]
      right_inv := fun v => by
        funext i
        dsimp only
        have hrepr : ∀ (s : Finset (Fin (2 * 3 ^ t))),
            (B.repr (∑ x ∈ s, boolToZ2 (v x) • B x)) i = if i ∈ s then boolToZ2 (v i) else 0 := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
              Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, ih]
            by_cases hia : a = i
            · subst hia
              simp [ha]
            · simp [hia, Ne.symm hia]
        rw [hrepr Finset.univ, ite_eq_left (Finset.mem_univ i)]
        cases v i <;> rfl
      map_add' := fun x y => by
        funext i
        change decide (B.repr (x + y) i = 1) = xor (decide (B.repr x i = 1))
          (decide (B.repr y i = 1))
        rw [map_add, Finsupp.add_apply]
        generalize B.repr x i = cx
        generalize B.repr y i = cy
        fin_cases cx <;> fin_cases cy <;> rfl }
private noncomputable def trinomialOfWord (t : ℕ) (u : ℕ) : Cslib.TrinomialField t :=
  (trinomialBitsEquiv t).symm (fun i : Fin (2 * 3 ^ t) => u.testBit i.val)
private theorem trinomialOfWord_eq (t u : ℕ) :
    trinomialOfWord t u =
      ∑ i : Fin (2 * 3 ^ t), boolToZ2 (u.testBit i.val) •
        (AdjoinRoot.root (Cslib.trinomial t)) ^ i.val := by
  have hirr : Irreducible (Cslib.trinomial t) := Cslib.irreducible_trinomial t
  have hdim : (AdjoinRoot.powerBasis hirr.ne_zero).dim = 2 * 3 ^ t := by
    rw [AdjoinRoot.powerBasis_dim, Cslib.natDegree_trinomial]
  change ∑ i : Fin (2 * 3 ^ t), boolToZ2 (u.testBit i.val) •
      ((AdjoinRoot.powerBasis hirr.ne_zero).basis.reindex (finCongr hdim)) i = _
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen, Fin.val_cast]
private theorem trinomialOfWord_step (t a : ℕ) (ha : a < 2 ^ (2 * 3 ^ t)) :
    let m := 2 * 3 ^ t
    trinomialOfWord t (if a * 2 ≥ 2 ^ m then (a * 2) ^^^ (2 ^ m + 2 ^ (m / 2) + 1) else a * 2) =
      AdjoinRoot.root (Cslib.trinomial t) * trinomialOfWord t a := by
  intro m
  have hm2 : 2 ≤ m := by have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide); omega
  let α : Cslib.TrinomialField t := AdjoinRoot.root (Cslib.trinomial t)
  have hα_rel : α ^ m = α ^ (m / 2) + 1 := by
    have h0 : Polynomial.aeval α (Cslib.trinomial t) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hsum : α ^ m + α ^ (m / 2) + 1 = 0 := by
      have hm_half : m / 2 = 3 ^ t := by omega
      simpa only [Cslib.trinomial, map_add, map_pow, map_one, Polynomial.aeval_X, hm_half] using h0
    have hchar : ∀ x : Cslib.TrinomialField t, x + x = 0 := fun x => by
      have h2 : ((1 : ZMod 2) + 1) • x = 0 := by
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        rw [h11, zero_smul]
      simpa [add_smul] using h2
    calc α ^ m = (α ^ m + α ^ (m / 2) + 1) + (α ^ (m / 2) + 1) := by
          have := hchar (α ^ (m / 2) + 1)
          linear_combination -this
      _ = α ^ (m / 2) + 1 := by rw [hsum, zero_add]
  rw [trinomialOfWord_eq, trinomialOfWord_eq, Finset.mul_sum]
  have hterm : ∀ i : Fin m, boolToZ2 ((if a * 2 ≥ 2 ^ m then (a * 2) ^^^ (2 ^ m + 2 ^ (m / 2) + 1)
      else a * 2).testBit i.val) • α ^ i.val =
      boolToZ2 (if i.val = 0 then false else a.testBit (i.val - 1)) • α ^ i.val +
      boolToZ2 (a.testBit (m - 1) && (decide (i.val = m / 2) || decide (i.val = 0))) • α ^ i.val :=
    fun i => by rw [gfMulStep_testBit hm2 ha i.isLt, boolToZ2_xor, add_smul]
  trans ∑ i : Fin m, (boolToZ2 (if i.val = 0 then false else a.testBit (i.val - 1)) • α ^ i.val +
      boolToZ2 (a.testBit (m - 1) && (decide (i.val = m / 2) || decide (i.val = 0))) • α ^ i.val)
  · exact Finset.sum_congr rfl fun i _ => hterm i
  rw [Finset.sum_add_distrib]
  have hshift : ∑ i : Fin m, boolToZ2 (if i.val = 0 then false else a.testBit (i.val - 1)) •
      α ^ i.val = ∑ j : Fin (m - 1), boolToZ2 (a.testBit j.val) • α ^ (j.val + 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [← Equiv.sum_comp (finCongr hm_eq.symm), Fin.sum_univ_succ]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, boolToZ2, Fin.val_succ,
      Nat.succ_ne_zero, Nat.add_sub_cancel, Bool.false_eq_true, zero_smul, zero_add]
  have htop_sum : ∑ i : Fin m, boolToZ2 (a.testBit (m - 1) &&
      (decide (i.val = m / 2) || decide (i.val = 0))) • α ^ i.val =
      boolToZ2 (a.testBit (m - 1)) • α ^ m := by
    let idxHalf : Fin m := ⟨m / 2, by omega⟩
    let idxZero : Fin m := ⟨0, by omega⟩
    have hne_idx : idxHalf ≠ idxZero := fun h => by
      have := congrArg Fin.val h
      dsimp only [idxHalf, idxZero] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxHalf), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ idxZero⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase idxHalf).erase idxZero,
        boolToZ2 (a.testBit (m - 1) && (decide (x.val = m / 2) || decide (x.val = 0))) •
          α ^ x.val = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hv1 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hv2 : x.val ≠ m / 2 :=
        fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
      simp only [hv1, hv2, decide_false, Bool.or_self, Bool.and_false, boolToZ2,
        Bool.false_eq_true, ↓reduceIte, zero_smul]
    rw [hrest, add_zero, hα_rel, smul_add]
    simp only [idxHalf, idxZero, decide_true, Bool.true_or, Bool.or_true, Bool.and_true, pow_zero]
  rw [hshift, htop_sum]
  have hm_eq : m = (m - 1) + 1 := by omega
  rw [← Equiv.sum_comp (finCongr hm_eq.symm), Fin.sum_univ_castSucc]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_last,
    Algebra.mul_smul_comm, ← pow_succ']
  congr 1
  rw [show m - 1 + 1 = m by omega]
private theorem trinomialOfWord_mul (t a b : ℕ) (ha : a < 2 ^ (2 * 3 ^ t)) :
    trinomialOfWord t (gfMulWord (2 * 3 ^ t) a b) = trinomialOfWord t a * trinomialOfWord t b := by
  let m := 2 * 3 ^ t
  let α : Cslib.TrinomialField t := AdjoinRoot.root (Cslib.trinomial t)
  have hm2 : 2 ≤ m := by have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide); omega
  have hofWord_xor : ∀ u v, trinomialOfWord t (u ^^^ v) =
      trinomialOfWord t u + trinomialOfWord t v := fun u v => by
    rw [trinomialOfWord_eq, trinomialOfWord_eq, trinomialOfWord_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [Nat.testBit_xor, boolToZ2_xor, add_smul]
  unfold gfMulWord
  have hfold : ∀ k ≤ m,
      let st := (List.range k).foldl
        (fun st i =>
          let acc := if (b >>> i) % 2 = 1 then st.1 ^^^ st.2 else st.1; let doubled := st.2 * 2
          let cur := if doubled ≥ 2 ^ m then doubled ^^^ (2 ^ m + 2 ^ (m / 2) + 1) else doubled
          (acc, cur)) (0, a)
      st.2 < 2 ^ m ∧ trinomialOfWord t st.2 = α ^ k * trinomialOfWord t a ∧
      trinomialOfWord t st.1 =
        (∑ i ∈ Finset.range k, boolToZ2 (b.testBit i) • α ^ i) * trinomialOfWord t a := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, one_mul, Finset.range_zero,
        Finset.sum_empty, zero_mul]
      exact ⟨ha, trivial, by rw [trinomialOfWord_eq]; simp [boolToZ2]⟩
    | succ k ih =>
      obtain ⟨hcur_lt, hcur_eq, hacc_eq⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only at hcur_lt hcur_eq hacc_eq ⊢
      refine ⟨gfMulStep_lt hm2 hcur_lt, by rw [trinomialOfWord_step t _ hcur_lt, hcur_eq,
        pow_succ', mul_assoc], ?_⟩
      have hbit_eq : ((b >>> k) % 2 = 1) ↔ b.testBit k = true := by
        rw [shiftRight_mod_two_eq_testBit]
        cases b.testBit k <;> decide
      rw [Finset.sum_range_succ, add_mul]
      split_ifs with hb1
      · rw [hofWord_xor, hacc_eq, hcur_eq, hbit_eq.mp hb1]
        simp only [boolToZ2, ↓reduceIte, one_smul]
      · have hbf : b.testBit k = false := by
          cases h : b.testBit k
          · rfl
          · exact absurd (hbit_eq.mpr h) hb1
        rw [hacc_eq, hbf]
        simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_smul,
          zero_mul, add_zero]
  obtain ⟨_, _, hfinal⟩ := hfold m le_rfl
  rw [hfinal, mul_comm, trinomialOfWord_eq t b,
    Fin.sum_univ_eq_sum_range (fun i => boolToZ2 (b.testBit i) • α ^ i)]
private theorem trinomialOfWord_iter (t x : ℕ) (_hx : x < 2 ^ (2 * 3 ^ t)) (j : ℕ) :
    Nat.iterate (gfMulWord (2 * 3 ^ t) · x) j 1 < 2 ^ (2 * 3 ^ t) ∧
      trinomialOfWord t (Nat.iterate (gfMulWord (2 * 3 ^ t) · x) j 1) =
        (trinomialOfWord t x) ^ j := by
  have hm2 : 2 ≤ 2 * 3 ^ t := by have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide); omega
  have hone : trinomialOfWord t 1 = 1 := by
    rw [trinomialOfWord_eq, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * 3 ^ t))]
    · simp [boolToZ2, Nat.testBit_zero]
    · intro i _ hi
      have hne0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hlt : 1 < 2 ^ i.val := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [boolToZ2, Nat.testBit_lt_two_pow hlt]
    · intro h
      exact absurd (Finset.mem_univ _) h
  induction j with
  | zero =>
    exact ⟨lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)),
      by simp [hone]⟩
  | succ j ih =>
    obtain ⟨hlt, heq⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨gfMulWord_lt hm2 hlt, by rw [trinomialOfWord_mul t _ _ hlt, heq, pow_succ]⟩
private noncomputable def trinomialWordEquiv (t : ℕ) :
    Fin (2 ^ (2 * 3 ^ t)) ≃ Cslib.TrinomialField t where
  toFun := fun u => trinomialOfWord t u.val
  invFun := fun x =>
    ⟨∑ i : Fin (2 * 3 ^ t), if trinomialBitsEquiv t x i then 2 ^ i.val else 0, by
      have hle : ∑ i : Fin (2 * 3 ^ t), (if trinomialBitsEquiv t x i then 2 ^ i.val else 0) ≤
          ∑ i ∈ Finset.range (2 * 3 ^ t), 2 ^ i := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
        exact Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      have hsum := sum_two_pow_range (2 * 3 ^ t)
      omega⟩
  left_inv := fun u => by
    apply Fin.ext
    dsimp only
    have hbits : ∀ i : Fin (2 * 3 ^ t),
        trinomialBitsEquiv t (trinomialOfWord t u.val) i = u.val.testBit i.val := fun i => by
      change (trinomialBitsEquiv t) ((trinomialBitsEquiv t).symm _) i = _
      rw [(trinomialBitsEquiv t).apply_symm_apply]
    simp_rw [hbits, Fin.sum_univ_eq_sum_range (fun i => if u.val.testBit i then 2 ^ i else 0)]
    exact sum_testBit_two_pow_eq (2 * 3 ^ t) u.val u.isLt
  right_inv := fun x => by
    dsimp only
    change (trinomialBitsEquiv t).symm _ = x
    conv_rhs => rw [← (trinomialBitsEquiv t).symm_apply_apply x]
    congr 1
    funext i
    exact testBit_sum_bool_two_pow (2 * 3 ^ t) (trinomialBitsEquiv t x) i
private theorem parityOn_eq_false_iff_even_card {d : ℕ} (T : Finset (Fin d))
    (r : Cslib.BitString d) :
    parityOn T r = false ↔ Even (T.filter fun j => r j = true).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [parityOn]
  | insert a T ha ih =>
    rw [parityOn_insert ha, Finset.filter_insert]
    cases hr : r a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      exact ih
    · simp only [↓reduceIte]
      have hnot : a ∉ T.filter (fun j => r j = true) := fun h => ha (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hnot, Nat.even_add_one, ← ih]
      cases parityOn T r <;> decide
private theorem aghp_evenCount_sum_chi (t d : ℕ) (z : Cslib.BitString d) :
    let m := 2 * 3 ^ t
    let evenCnt : ℕ := ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ m),
      let w := (Finset.univ.filter fun j : Fin d => z j && (gfDotBit m (Nat.iterate (gfMulWord m ·
        x) j.val 1) y == 1)).card
      if Even w then 1 else 0
    let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d => z j = true
    (2 * (evenCnt : ℝ) - (2 ^ (2 * m) : ℝ)) =
      ∑ p : Cslib.TrinomialField t × Cslib.TrinomialField t,
        chi ℝ S (powering (trinomialBitsEquiv t) d p) := by
  intro m evenCnt S
  have hpow2m : (2 ^ (2 * m) : ℝ) = (2 ^ m : ℝ) * (2 ^ m : ℝ) := by rw [two_mul, pow_add]
  have hcard_range : (∑ _x ∈ Finset.range (2 ^ m), ∑ _y ∈ Finset.range (2 ^ m), (1 : ℝ)) =
      (2 ^ (2 * m) : ℝ) := by simp [hpow2m]
  have h2even : 2 * (evenCnt : ℝ) - (2 ^ (2 * m) : ℝ) = ∑ x ∈ Finset.range (2 ^ m),
      ∑ y ∈ Finset.range (2 ^ m), if Even (Finset.univ.filter fun j : Fin d =>
        z j && (gfDotBit m (Nat.iterate (gfMulWord m · x) j.val 1) y == 1)).card
      then (1 : ℝ) else (-1 : ℝ) := by
    dsimp only [evenCnt]
    push_cast
    rw [← hcard_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> norm_num
  rw [h2even, ← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.sum_prod_type, ← (trinomialWordEquiv t).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (trinomialWordEquiv t).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpow_eq : ∀ j : Fin d, powering (trinomialBitsEquiv t) d
      (trinomialWordEquiv t x, trinomialWordEquiv t y) j =
      (gfDotBit m (Nat.iterate (gfMulWord m · x.val) j.val 1) y.val == 1) := fun j => by
    change (trinomialBitsEquiv t) (trinomialOfWord t x.val ^ j.val) ⬝ᵥ
      (trinomialBitsEquiv t) (trinomialOfWord t y.val) = _
    rw [← (trinomialOfWord_iter t x.val x.isLt j.val).2]
    change (trinomialBitsEquiv t) ((trinomialBitsEquiv t).symm _) ⬝ᵥ
      (trinomialBitsEquiv t) ((trinomialBitsEquiv t).symm _) = _
    rw [(trinomialBitsEquiv t).apply_symm_apply, (trinomialBitsEquiv t).apply_symm_apply,
      bool_dotProduct_eq_decide_gfDotBit]
  rw [chi_eq_signVal_parityOn]
  have hpar_iff : parityOn S (powering (trinomialBitsEquiv t) d
      (trinomialWordEquiv t x, trinomialWordEquiv t y)) = false ↔
      Even (Finset.univ.filter fun j : Fin d =>
        z j && (gfDotBit m (Nat.iterate (gfMulWord m · x.val) j.val 1) y.val == 1)).card := by
    have hfilt : (Finset.univ.filter fun j : Fin d => z j && (gfDotBit m (Nat.iterate (gfMulWord m
        · x.val) j.val 1) y.val == 1)) = S.filter (fun j => powering (trinomialBitsEquiv t) d
        (trinomialWordEquiv t x, trinomialWordEquiv t y) j = true) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hpow_eq, Bool.and_eq_true]
    rw [hfilt]
    exact parityOn_eq_false_iff_even_card S _
  by_cases he : Even (Finset.univ.filter fun j : Fin d =>
      z j && (gfDotBit m (Nat.iterate (gfMulWord m · x.val) j.val 1) y.val == 1)).card
  · rw [ite_eq_left he, hpar_iff.mpr he]
    rfl
  · rw [ite_eq_right he]
    have htrue : parityOn S (powering (trinomialBitsEquiv t) d
        (trinomialWordEquiv t x, trinomialWordEquiv t y)) = true := by
      cases h : parityOn S (powering (trinomialBitsEquiv t) d
          (trinomialWordEquiv t x, trinomialWordEquiv t y))
      · exact absurd (hpar_iff.mp h) he
      · rfl
    rw [htrue]
    rfl
/-- AGHP powering space over `GF(2^(2·3^t))`: exact count `2^(2m)` and bias `≤ (d-1)·2^(m-1)`. -/
theorem aghp_evenCount_exact_and_biased (t d : ℕ) (z : Cslib.BitString d) :
    let m := 2 * 3 ^ t
    let evenCnt := ∑ x ∈ Finset.range (2 ^ m), ∑ y ∈ Finset.range (2 ^ m),
      let w := (Finset.univ.filter fun j : Fin d => z j && (gfDotBit m (Nat.iterate (gfMulWord m ·
       x) j.val 1) y == 1)).card
      if Even w then 1 else 0
    ((∀ j : Fin d, z j = false) → evenCnt = 2 ^ (2 * m)) ∧
    ((∃ j : Fin d, z j = true) → 2 ^ (2 * m - 1) ≤ evenCnt ∧
      evenCnt ≤ 2 ^ (2 * m - 1) + (d - 1) * 2 ^ (m - 1)) := by
  intro m evenCnt
  have hm2 : 2 ≤ m := by have : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide); omega
  let F := Cslib.TrinomialField t
  have hcard_F : Fintype.card F = 2 ^ m := Cslib.TrinomialField.card t
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d => z j = true
  have hbias := Cslib.BitString.bias_powering (trinomialBitsEquiv t) (n := d) S
  rw [bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card] at hbias
  have hcard_prod : (Fintype.card (F × F) : ℝ) = (2 ^ (2 * m) : ℝ) := by
    rw [Fintype.card_prod, hcard_F]
    push_cast
    rw [two_mul, pow_add]
  have hbias_num : 2 * (evenCnt : ℝ) - (2 ^ (2 * m) : ℝ) =
      (2 ^ m : ℝ) * (#{x : F | ∑ i ∈ S, x ^ i.val = 0} : ℝ) := by
    have hchi := aghp_evenCount_sum_chi t d z
    dsimp only at hchi
    rw [show 2 * (evenCnt : ℝ) - (2 ^ (2 * m) : ℝ) =
      ∑ p : F × F, chi ℝ S (powering (trinomialBitsEquiv t) d p) from hchi]
    have hpos2m : (0 : ℝ) < (2 ^ (2 * m) : ℝ) := by positivity
    have h1 : (∑ p : F × F, chi ℝ S (powering (trinomialBitsEquiv t) d p)) =
        (2 ^ (2 * m) : ℝ) * (dens {x : F | ∑ i ∈ S, x ^ i.val = 0} : ℝ) := by
      have hmul := congrArg (fun v => (2 ^ (2 * m) : ℝ) * v) hbias
      rw [hcard_prod] at hmul
      field_simp [hpos2m.ne'] at hmul
      linarith
    rw [h1, dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard_F]
    push_cast
    rw [two_mul, pow_add]
    have hposm : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    field_simp [hposm.ne']
  have hnat_eq : 2 * evenCnt = 2 ^ (2 * m) + 2 ^ m * #{x : F | ∑ i ∈ S, x ^ i.val = 0} := by
    have hreal : (2 * evenCnt : ℝ) =
        ((2 ^ (2 * m) + 2 ^ m * #{x : F | ∑ i ∈ S, x ^ i.val = 0} : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  constructor
  · intro hz
    have hS_empty : S = ∅ := by ext j; simp [S, hz j]
    have hroots_all : #{x : F | ∑ i ∈ S, x ^ i.val = 0} = 2 ^ m := by
      rw [hS_empty]
      simp [hcard_F]
    rw [hroots_all, ← pow_add, ← two_mul] at hnat_eq
    omega
  · rintro ⟨j₀, hj₀⟩
    have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hroots_le : #{x : F | ∑ i ∈ S, x ^ i.val = 0} ≤ d - 1 :=
      Cslib.BitString.card_filter_sum_pow_eq_zero_le (F := F) hS_ne
    have h2m_split : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
    have hm_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have heven_eq :
        evenCnt = 2 ^ (2 * m - 1) + 2 ^ (m - 1) * #{x : F | ∑ i ∈ S, x ^ i.val = 0} := by
      rw [h2m_split, hm_split] at hnat_eq
      linarith
    have hmul_le : 2 ^ (m - 1) * #{x : F | ∑ i ∈ S, x ^ i.val = 0} ≤ (d - 1) * 2 ^ (m - 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ hroots_le
    omega
/-- Pascal-triangle evaluation of all degree-`q` multilinear monomials on `x : Fin d → Bool`. -/
@[expose] def monomialLayer : (d : ℕ) → (Fin d → Bool) → ℕ → List ℕ
  | 0, _, 0 => [1]
  | 0, _, _ + 1 => []
  | _ + 1, _, 0 => [1]
  | d + 1, x, q + 1 =>
    monomialLayer d (fun j => x j.castSucc) (q + 1) ++
      (monomialLayer d (fun j => x j.castSucc) q).map (fun v => (x (Fin.last d)).toNat * v)
/-- Length of `monomialLayer d x q` is `d.choose q`. -/
theorem length_monomialLayer (d : ℕ) (x : Fin d → Bool) (q : ℕ) : (monomialLayer d x q).length =
  d.choose q := by
  induction d generalizing q with
  | zero => cases q <;> simp [monomialLayer]
  | succ d ih =>
    cases q with
    | zero => simp [monomialLayer]
    | succ q =>
      simp only [monomialLayer, List.length_append, List.length_map, ih, Nat.choose_succ_succ]
      exact Nat.add_comm _ _
/-- Every entry of `monomialLayer d x q` is `0` or `1`. -/
theorem mem_monomialLayer_le_one (d : ℕ) (x : Fin d → Bool) (q : ℕ) {v : ℕ} (hv : v ∈ monomialLayer
  d x q) : v ≤ 1 := by
  induction d generalizing q v with
  | zero =>
    cases q with
    | zero => simp only [monomialLayer, List.mem_singleton] at hv; omega
    | succ q => simp only [monomialLayer, List.not_mem_nil] at hv
  | succ d ih =>
    cases q with
    | zero => simp only [monomialLayer, List.mem_singleton] at hv; omega
    | succ q =>
      simp only [monomialLayer, List.mem_append, List.mem_map] at hv
      rcases hv with h1 | ⟨u, hu, rfl⟩
      · exact ih _ (q + 1) h1
      · have hu1 := ih _ q hu
        have hb : (x (Fin.last d)).toNat ≤ 1 :=
         (by cases x (Fin.last d) <;> decide)
        nlinarith
private def dotWeight {d : ℕ} (r a b : Fin d → Bool) : ℕ := (Finset.univ.filter fun j : Fin d => r j
  && a j && b j).card
private theorem sum_triple_monomialLayer (d q : ℕ) (r a b : Fin d → Bool) : ∑ idx : Fin (d.choose
  q), (monomialLayer d r q)[idx.val]'(by rw [length_monomialLayer]; exact idx.isLt) * (monomialLayer
  d a q)[idx.val]'(by rw [length_monomialLayer]; exact idx.isLt) * (monomialLayer d b
  q)[idx.val]'(by rw [length_monomialLayer]; exact idx.isLt) = (dotWeight r a b).choose q := by
  induction d generalizing q with
  | zero =>
    cases q with
    | zero => simp [monomialLayer, dotWeight]
    | succ q => simp [monomialLayer, dotWeight]
  | succ d ih =>
    cases q with
    | zero => simp [monomialLayer]
    | succ q =>
      let r' : Fin d → Bool := fun j => r j.castSucc
      let a' : Fin d → Bool := fun j => a j.castSucc
      let b' : Fin d → Bool := fun j => b j.castSucc
      have hsplit : (d + 1).choose (q + 1) =
       d.choose (q + 1) + d.choose q := (by rw [Nat.choose_succ_succ, Nat.add_comm])
      rw [←
       Equiv.sum_comp (finCongr hsplit.symm), Fin.sum_univ_add]
      have hleft : ∑ i : Fin (d.choose (q + 1)),
            (monomialLayer (d + 1) r (q + 1))[(finCongr hsplit.symm (Fin.castAdd _ i)).val]'(by
              rw [length_monomialLayer]; exact (finCongr hsplit.symm _).isLt) *
            (monomialLayer (d + 1) a (q + 1))[(finCongr hsplit.symm (Fin.castAdd _ i)).val]'(by
              rw [length_monomialLayer]; exact (finCongr hsplit.symm _).isLt) *
            (monomialLayer (d + 1) b (q + 1))[(finCongr hsplit.symm (Fin.castAdd _ i)).val]'(by
              rw [length_monomialLayer]; exact (finCongr hsplit.symm _).isLt) =
            (dotWeight r' a' b').choose (q + 1) := by
        rw [← ih (q + 1) r' a' b']
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi_lt : i.val < (monomialLayer d r' (q + 1)).length := by
          rw [length_monomialLayer]; exact i.isLt
        have ha_lt : i.val < (monomialLayer d a' (q + 1)).length := by
          rw [length_monomialLayer]; exact i.isLt
        have hb_lt : i.val < (monomialLayer d b' (q + 1)).length := by
          rw [length_monomialLayer]; exact i.isLt
        simp only [monomialLayer, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        rw [List.getElem_append_left hi_lt, List.getElem_append_left ha_lt,
          List.getElem_append_left hb_lt]
      have hright : ∑ i : Fin (d.choose q),
            (monomialLayer (d + 1) r (q + 1))[(finCongr hsplit.symm (Fin.natAdd _ i)).val]'(by
              rw [length_monomialLayer]; exact (finCongr hsplit.symm _).isLt) *
            (monomialLayer (d + 1) a (q + 1))[(finCongr hsplit.symm (Fin.natAdd _ i)).val]'(by
              rw [length_monomialLayer]; exact (finCongr hsplit.symm _).isLt) *
            (monomialLayer (d + 1) b (q + 1))[(finCongr hsplit.symm (Fin.natAdd _ i)).val]'(by
              rw [length_monomialLayer]; exact (finCongr hsplit.symm _).isLt) =
            ((r (Fin.last d) && a (Fin.last d) && b (Fin.last d)).toNat) *
              (dotWeight r' a' b').choose q := by
        rw [← ih q r' a' b', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hr_len
         : (monomialLayer d r' (q + 1)).length = d.choose (q + 1) := length_monomialLayer d r' (q +
         1)
        have ha_len : (monomialLayer d a' (q + 1)).length = d.choose (q + 1) :=
         length_monomialLayer d a' (q + 1)
        have hb_len : (monomialLayer d b' (q + 1)).length =
         d.choose (q + 1) := length_monomialLayer d b' (q + 1)
        have hr_ge : (monomialLayer d r' (q
         + 1)).length ≤ d.choose (q + 1) + i.val := (by omega)
        have ha_ge : (monomialLayer d a' (q
         + 1)).length ≤ d.choose (q + 1) + i.val := (by omega)
        have hb_ge : (monomialLayer d b' (q
         + 1)).length ≤ d.choose (q + 1) + i.val := (by omega)
        simp only [monomialLayer,
         finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        rw [List.getElem_append_right hr_ge,
         List.getElem_append_right ha_ge, List.getElem_append_right hb_ge]
        simp only [hr_len,
         ha_len, hb_len, Nat.add_sub_cancel_left, List.getElem_map]
        have hprod : (r (Fin.last d)).toNat * (a (Fin.last d)).toNat * (b (Fin.last d)).toNat =
            (r (Fin.last d) && a (Fin.last d) && b (Fin.last d)).toNat := by
          cases r (Fin.last d) <;> cases a (Fin.last d) <;> cases b (Fin.last d) <;> decide
        calc ((r (Fin.last d)).toNat * (monomialLayer d r' q)[i.val]'(by
              rw [length_monomialLayer]; exact i.isLt)) *
            ((a (Fin.last d)).toNat * (monomialLayer d a' q)[i.val]'(by
              rw [length_monomialLayer]; exact i.isLt)) *
            ((b (Fin.last d)).toNat * (monomialLayer d b' q)[i.val]'(by
              rw [length_monomialLayer]; exact i.isLt))
            = ((r (Fin.last d)).toNat * (a (Fin.last d)).toNat * (b (Fin.last d)).toNat) *
              ((monomialLayer d r' q)[i.val]'(by rw [length_monomialLayer]; exact i.isLt) *
               (monomialLayer d a' q)[i.val]'(by rw [length_monomialLayer]; exact i.isLt) *
               (monomialLayer d b' q)[i.val]'(by rw [length_monomialLayer]; exact i.isLt)) := by
                ring
          _ = _ := by rw [hprod]
      have hwt : dotWeight r a b =
          dotWeight r' a' b' + (r (Fin.last d) && a (Fin.last d) && b (Fin.last d)).toNat := by
        unfold dotWeight
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        congr
         1
        cases (r (Fin.last d) && a (Fin.last d) && b (Fin.last d)) <;> decide
      rw [hleft, hright, hwt]
      cases (r (Fin.last d) && a (Fin.last d) && b (Fin.last d))
      · simp
      · simp only [Bool.toNat_true, one_mul]
        rw [Nat.choose_succ_succ]
        exact Nat.add_comm _ _
/-- Total number of multilinear monomials of degree at most `k` on `d` variables. -/
@[expose] def monomialCount (d k : ℕ) : ℕ := ∑ q ∈ Finset.range (k + 1), d.choose q
/-- Unsigned canonical residue of `(-1)^q * 2^(q - 1)` modulo `2 ^ k` (with `1` at `q = 0`). -/
@[expose] def layerModCoeff (k q : ℕ) : ℕ := if q = 0 then 1 % 2 ^ k else if q % 2 = 0 then 2 ^ (q -
  1) % 2 ^ k else (2 ^ k - 2 ^ (q - 1) % 2 ^ k) % 2 ^ k
/-- Every modular layer coefficient is strictly below `2 ^ k`. -/
theorem layerModCoeff_lt (k q : ℕ) : layerModCoeff k q < 2 ^ k :=
  (by unfold layerModCoeff; split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos k))
private theorem layerModCoeff_modEq (k q : ℕ) : ((layerModCoeff k q : ℕ) : ℤ) ≡ (if q = 0 then (1 :
  ℤ) else (-1 : ℤ) ^ q * (2 : ℤ) ^ (q - 1)) [ZMOD ((2 : ℤ) ^ k)] := by
  unfold layerModCoeff
  by_cases hq0 : q = 0
  · subst hq0
    simp only [↓reduceIte, Int.ModEq, Int.natCast_emod, Nat.cast_one, Nat.cast_pow,
     Nat.cast_ofNat]
    exact Int.emod_emod _ _
  · simp only [hq0, ↓reduceIte]
    by_cases he : q % 2 = 0
    · simp only [he, ↓reduceIte]
      have hev : Even q := Nat.even_iff.mpr he
      rw [Even.neg_one_pow
       hev, one_mul]
      simp only [Int.ModEq, Int.natCast_emod, Nat.cast_pow, Nat.cast_ofNat]
      exact
       Int.emod_emod _ _
    · simp only [he, ↓reduceIte]
      have hodd : Odd q := Nat.odd_iff.mpr (by omega)
      rw
       [Odd.neg_one_pow hodd, neg_one_mul, Int.modEq_iff_dvd]
      have hmod_le : 2 ^ (q - 1) % 2 ^ k ≤
       2 ^ k := (Nat.mod_lt _ (Nat.two_pow_pos k)).le
      have hdm : 2 ^ k * (2 ^ (q - 1) / 2 ^ k) + 2
       ^ (q - 1) % 2 ^ k = 2 ^ (q - 1) := Nat.div_add_mod _ _
      by_cases hrem : 2 ^ (q - 1) % 2 ^ k = 0
      · rw [hrem, Nat.sub_zero, Nat.mod_self, Nat.cast_zero, sub_zero]
        refine ⟨-((2 ^ (q - 1) / 2 ^
         k : ℕ) : ℤ), ?_⟩
        have hdmz : ((2 : ℤ) ^ k) * ((2 ^ (q - 1) / 2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^
         (q - 1) := (by exact_mod_cast (by omega : 2 ^ k * (2 ^ (q - 1) / 2 ^ k) = 2 ^ (q - 1)))
        linarith
      · have hlt : 2 ^ k - 2 ^ (q - 1) % 2 ^ k < 2 ^ k := (by omega)
        rw [Nat.mod_eq_of_lt hlt,
         Nat.cast_sub hmod_le, Nat.cast_pow, Nat.cast_ofNat]
        refine ⟨-1 - ((2 ^ (q - 1) / 2 ^ k :
         ℕ) : ℤ), ?_⟩
        have hdmz : ((2 : ℤ) ^ k) * ((2 ^ (q - 1) / 2 ^ k : ℕ) : ℤ) + ((2 ^ (q - 1) %
         2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ (q - 1) := (by exact_mod_cast hdm)
        linarith
/-- Flattened evaluation of all multilinear monomials of degree `≤ k` on `x : Fin d → Bool`. -/
@[expose] def monomialVec (d k : ℕ) (x : Fin d → Bool) : List ℕ := ((List.range (k + 1)).map
  (monomialLayer d x)).flatten
private theorem sum_range_map_eq (M : ℕ) (g : ℕ → ℕ) : ((List.range M).map g).sum = ∑ q ∈
  Finset.range M, g q := by
  induction M with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
     Finset.sum_range_succ, ihm]
private theorem length_flatten_range_map (d M : ℕ) (f : ℕ → List ℕ) (hf : ∀ q, (f q).length =
  d.choose q) : ((List.range M).map f).flatten.length = ∑ q ∈ Finset.range M, d.choose q := by
  rw [List.length_flatten, List.map_map]
  have hmap : (List.range M).map (List.length ∘ f) =
   (List.range M).map (fun q => d.choose q) := List.map_congr_left fun q _ => hf q
  rw [hmap]
  exact
   sum_range_map_eq M (fun q => d.choose q)
/-- Length of `monomialVec d k x` equals `monomialCount d k`. -/
theorem length_monomialVec (d k : ℕ) (x : Fin d → Bool) :
    (monomialVec d k x).length = monomialCount d k :=
  length_flatten_range_map d (k + 1) (monomialLayer d x) (length_monomialLayer d x)
/-- Explicit `d`-bit AGHP powering vector associated to seed `(x, y)` over `GF(2^(2·3^t))`. -/
@[expose] def aghpVec (t d x y : ℕ) : Fin d → Bool := fun j => gfDotBit (2 * 3 ^ t) (Nat.iterate
  (gfMulWord (2 * 3 ^ t) · x) j.val 1) y == 1
/-- Count of AGHP seeds `(x, y)` on which `z` has even inner product with `aghpVec t d x y`. -/
@[expose] def aghpEvenCount (t d : ℕ) (z : Fin d → Bool) : ℕ := ∑ x ∈ Finset.range (2 ^ (2 * 3 ^
  t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)), if Even (Finset.univ.filter fun j : Fin d => z j &&
  aghpVec t d x y j).card then 1 else 0
/-- Aggregated degree-`q` modular polynomial coefficients modulo `2 ^ k` over all AGHP seeds. -/
@[expose] def muLayer (t d k q : ℕ) : List ℕ :=
  List.ofFn fun idx : Fin (d.choose q) =>
    (layerModCoeff k q * ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        (monomialLayer d (aghpVec t d x y) q)[idx.val]'(by
          rw [length_monomialLayer]; exact idx.isLt)) % 2 ^ k
/-- Length of `muLayer t d k q` is `d.choose q`. -/
theorem length_muLayer (t d k q : ℕ) : (muLayer t d k q).length = d.choose q := by simp [muLayer]
/-- Flattened modular coefficient vector across degrees `0 ≤ q ≤ k`. -/
@[expose] def muCoeff (t d k : ℕ) : List ℕ := ((List.range (k + 1)).map (muLayer t d k)).flatten
/-- Length of `muCoeff t d k` equals `monomialCount d k`. -/
theorem length_muCoeff (t d k : ℕ) : (muCoeff t d k).length = monomialCount d k :=
  length_flatten_range_map d (k + 1) (muLayer t d k) (length_muLayer t d k)
private theorem sum_flatten_muLayer_triple (t d k M : ℕ) (a b : Fin d → Bool) :
    (∑ idx : Fin (∑ q ∈ Finset.range M, d.choose q),
      (((List.range M).map (muLayer t d k)).flatten)[idx.val]'(by
        rw [length_flatten_range_map d M _ (length_muLayer t d k)]; exact idx.isLt) *
      (((List.range M).map (monomialLayer d a)).flatten)[idx.val]'(by
        rw [length_flatten_range_map d M _ (length_monomialLayer d a)]; exact idx.isLt) *
      (((List.range M).map (monomialLayer d b)).flatten)[idx.val]'(by
        rw [length_flatten_range_map d M _ (length_monomialLayer d b)]; exact idx.isLt)) =
    ∑ q ∈ Finset.range M, ∑ j : Fin (d.choose q), ((layerModCoeff k q *
        ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          (monomialLayer d (aghpVec t d x y) q)[j.val]'(by
            rw [length_monomialLayer]; exact j.isLt)) % 2 ^ k) *
      (monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) *
      (monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) := by
  induction M with
  | zero => simp
  | succ M ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [← Equiv.sum_comp (finCongr (Finset.sum_range_succ _ M).symm), Fin.sum_univ_add]
    congr 1
    · rw [← ih]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [List.getElem_append_left
        (by rw [length_flatten_range_map d M _ (length_muLayer t d k)]; exact i.isLt),
        List.getElem_append_left
        (by rw [length_flatten_range_map d M _ (length_monomialLayer d a)]; exact i.isLt),
        List.getElem_append_left
        (by rw [length_flatten_range_map d M _ (length_monomialLayer d b)]; exact i.isLt)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      rw [List.getElem_append_right
        (by rw [length_flatten_range_map d M _ (length_muLayer t d k)]; omega),
        List.getElem_append_right
        (by rw [length_flatten_range_map d M _ (length_monomialLayer d a)]; omega),
        List.getElem_append_right
        (by rw [length_flatten_range_map d M _ (length_monomialLayer d b)]; omega)]
      simp only [length_flatten_range_map d M _ (length_muLayer t d k),
        length_flatten_range_map d M _ (length_monomialLayer d a),
        length_flatten_range_map d M _ (length_monomialLayer d b),
        Nat.add_sub_cancel_left, muLayer, List.getElem_ofFn]
private theorem sum_muLayer_inner_modEq (t d k q : ℕ) (a b : Fin d → Bool) :
    (∑ j : Fin (d.choose q), ((((layerModCoeff k q *
        ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          (monomialLayer d (aghpVec t d x y) q)[j.val]'(by
            rw [length_monomialLayer]; exact j.isLt)) % 2 ^ k : ℕ) : ℤ) *
      ((monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) *
      ((monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ))) ≡
    krawtchoukWeight q * ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)),
      ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        ((dotWeight (aghpVec t d x y) a b).choose q : ℤ) [ZMOD ((2 : ℤ) ^ k)] := by
  have hk_eq : (if q = 0 then (1 : ℤ) else (-1 : ℤ) ^ q * (2 : ℤ) ^ (q - 1)) =
      krawtchoukWeight q := by cases q <;> simp [krawtchoukWeight]
  have hmod : (∑ j : Fin (d.choose q), ((((layerModCoeff k q *
        ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          (monomialLayer d (aghpVec t d x y) q)[j.val]'(by
            rw [length_monomialLayer]; exact j.isLt)) % 2 ^ k : ℕ) : ℤ) *
      ((monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) *
      ((monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ))) ≡
      ∑ j : Fin (d.choose q), (krawtchoukWeight q *
        (∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          ((monomialLayer d (aghpVec t d x y) q)[j.val]'(by
            rw [length_monomialLayer]; exact j.isLt) : ℤ)) *
        ((monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) *
        ((monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ))
      [ZMOD ((2 : ℤ) ^ k)] := by
    refine Int.ModEq.sum fun j _ => ?_
    have h1 : (((layerModCoeff k q * ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)), (monomialLayer d (aghpVec t d x y) q)[j.val]'(by
          rw [length_monomialLayer]; exact j.isLt)) % 2 ^ k : ℕ) : ℤ) ≡
        ((layerModCoeff k q : ℕ) : ℤ) * ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)), ((monomialLayer d (aghpVec t d x y) q)[j.val]'(by
          rw [length_monomialLayer]; exact j.isLt) : ℤ) [ZMOD ((2 : ℤ) ^ k)] := by
      rw [Int.ModEq, Int.natCast_emod, Nat.cast_pow, Nat.cast_ofNat]
      push_cast
      exact Int.emod_emod _ _
    have h2 := h1.trans (((hk_eq ▸ layerModCoeff_modEq k q)).mul_right _)
    exact (h2.mul_right _).mul_right _
  have hrearr : (∑ j : Fin (d.choose q), (krawtchoukWeight q *
      (∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        ((monomialLayer d (aghpVec t d x y) q)[j.val]'(by
          rw [length_monomialLayer]; exact j.isLt) : ℤ)) *
      ((monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) *
      ((monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ))) =
      krawtchoukWeight q * ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          ((dotWeight (aghpVec t d x y) a b).choose q : ℤ) := by
    have h1 : ∑ j : Fin (d.choose q), (krawtchoukWeight q *
        (∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          ((monomialLayer d (aghpVec t d x y) q)[j.val]'(by
            rw [length_monomialLayer]; exact j.isLt) : ℤ)) *
        ((monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) *
        ((monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ)) =
        krawtchoukWeight q * ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ j : Fin (d.choose q),
            ((monomialLayer d (aghpVec t d x y) q)[j.val]'(by
              rw [length_monomialLayer]; exact j.isLt) : ℤ) *
            ((monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) *
            ((monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact_mod_cast sum_triple_monomialLayer d q (aghpVec t d x y) a b
  rwa [hrearr] at hmod
/-- Modular AGHP identity: `∑ muCoeff * monomialVec a * monomialVec b ≡ aghpEvenCount (mod 2^k)`. -/
theorem sum_muCoeff_mul_monomialVec_modEq {t d k : ℕ} (hk : 1 ≤ k) (a b : Fin d → Bool) : (∑ idx :
  Fin (monomialCount d k), (muCoeff t d k)[idx.val]'(by rw [length_muCoeff]; exact idx.isLt) *
  (monomialVec d k a)[idx.val]'(by rw [length_monomialVec]; exact idx.isLt) * (monomialVec d k
  b)[idx.val]'(by rw [length_monomialVec]; exact idx.isLt)) ≡ aghpEvenCount t d (fun j => a j && b
  j) [MOD 2 ^ k] := by
  rw [← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_ofNat]
  have hcast : ((∑ idx : Fin (monomialCount d k), (muCoeff t d k)[idx.val]'(by
      rw [length_muCoeff]; exact idx.isLt) * (monomialVec d k a)[idx.val]'(by
      rw [length_monomialVec]; exact idx.isLt) * (monomialVec d k b)[idx.val]'(by
      rw [length_monomialVec]; exact idx.isLt) : ℕ) : ℤ) =
      ∑ q ∈ Finset.range (k + 1), ∑ j : Fin (d.choose q), ((((layerModCoeff k q *
        ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
          (monomialLayer d (aghpVec t d x y) q)[j.val]'(by
            rw [length_monomialLayer]; exact j.isLt)) % 2 ^ k : ℕ) : ℤ) *
        ((monomialLayer d a q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ) *
        ((monomialLayer d b q)[j.val]'(by rw [length_monomialLayer]; exact j.isLt) : ℤ)) := by
    exact_mod_cast sum_flatten_muLayer_triple t d k (k + 1) a b
  rw [hcast]
  refine (Int.ModEq.sum fun q _ => sum_muLayer_inner_modEq t d k q a b).trans ?_
  have hswap : (∑ q ∈ Finset.range (k + 1), krawtchoukWeight q *
      ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        ((dotWeight (aghpVec t d x y) a b).choose q : ℤ)) =
      ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ t)), ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ t)),
        binomParityLift k (dotWeight (aghpVec t d x y) a b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => rfl
  rw [hswap]
  unfold aghpEvenCount
  push_cast
  refine Int.ModEq.sum fun x _ => Int.ModEq.sum fun y _ => ?_
  have hwt_eq : dotWeight (aghpVec t d x y) a b =
      (Finset.univ.filter fun j : Fin d => (a j && b j) && aghpVec t d x y j).card := by
    unfold dotWeight
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases aghpVec t d x y j <;> cases a j <;> cases b j <;> decide
  rw [hwt_eq]
  simpa using binomParityLift_modEq_two_pow hk
    (Finset.univ.filter fun j : Fin d => (a j && b j) && aghpVec t d x y j).card
private theorem ten_pow_le_choose_mul_nine_pow (k : ℕ) : 10 ^ (10 * k) ≤ (10 * k + 1) * (10 *
  k).choose k * 9 ^ (9 * k) := by
  let a : ℕ → ℕ := fun j => (10 * k).choose j * 9 ^ (10 * k - j)
  have hsum : 10 ^ (10 * k) = ∑ j ∈
   Finset.range (10 * k + 1), a j := (by
   have hb := add_pow (1 : ℕ) 9 (10 * k); simp only
    [one_pow, one_mul, show (1 : ℕ) + 9 = 10 by decide, Nat.cast_id] at hb; exact hb.trans
    (Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _))
  have hstep : ∀ j < 10 * k, (j + 1) * 9 * a (j + 1) = (10 * k - j) * a j := by
    intro j hj
    have hch := Nat.choose_succ_right_eq (10 * k) j
    have hpow : 9 ^ (10 * k - j) = 9 *
     9 ^ (10 * k - (j + 1)) :=
     (by have : 10 * k - j = (10 * k - (j + 1)) + 1 := (by omega); rw [this, pow_succ'])
    dsimp only
     [a]
    rw [hpow]
    calc (j + 1) * 9 * ((10 * k).choose (j + 1) * 9 ^ (10 * k - (j + 1)))
        = ((10 * k).choose (j + 1) * (j + 1)) * (9 * 9 ^ (10 * k - (j + 1))) := (by ring)
      _ = ((10 * k).choose j * (10 * k - j)) * (9 * 9 ^ (10 * k - (j + 1))) := by rw [hch]
      _ = (10 * k - j) * ((10 * k).choose j * (9 * 9 ^ (10 * k - (j + 1)))) := by ring
  have hml : ∀ j ≤ k, a j ≤ a k := by
    intro j hj
    induction hdiff : k - j generalizing j with
    | zero => rw [show j = k by omega]
    | succ d ih =>
      have hs := hstep j (by omega)
      have hmul : (j + 1) * 9 * a j ≤ (j + 1) * 9 * a (j + 1) :=
       (by rw [hs]; exact Nat.mul_le_mul_right _ (by omega))
      exact (Nat.le_of_mul_le_mul_left hmul
       (by omega)).trans (ih (j + 1) (by omega) (by omega))
  have hmr : ∀ j, k ≤ j → j ≤ 10 * k → a j ≤ a k := by
    intro j hkj hjle
    induction hdiff : j - k generalizing j with
    | zero => rw [show j = k by omega]
    | succ d ih =>
      have hs := hstep (j - 1) (by omega)
      have hmul : (j - 1 + 1) * 9 * a (j - 1 + 1) ≤ (j - 1 + 1)
       * 9 * a (j - 1) := (by rw [hs]; exact Nat.mul_le_mul_right _ (by omega))
      rw
       [show j - 1 + 1 = j by omega] at hmul
      exact (Nat.le_of_mul_le_mul_left hmul
       (by omega)).trans (ih (j - 1) (by omega) (by omega) (by omega))
  rw [hsum]
  calc ∑ j ∈ Finset.range (10 * k + 1), a j
      ≤ ∑ _ ∈ Finset.range (10 * k + 1), a k := Finset.sum_le_sum fun j hj => by
        have hjle : j ≤ 10 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases le_or_gt j k with h | h
        · exact hml j h
        · exact hmr j h.le hjle
    _ = (10 * k + 1) * (10 * k).choose k * 9 ^ (9 * k) := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, a,
          show 10 * k - k = 9 * k by omega]
        ring
private theorem bandSize_ten_bounds (k : ℕ) : 2 ^ (14 * k) ≤ bandSize (10 * k) k ∧ 10 ^ (10 * k) ≤ 4
  * (10 * k + 1) * bandSize (10 * k) k ^ 2 ∧ bandSize (10 * k) k ^ 2 ≤ 10 ^ (10 * k) ∧ (1 ≤ k →
  bandSize (10 * k) k < (4 ^ k) ^ 9) := by
  have h9 : 9 ^ (9 * k) = N0 (10 * k) k ^ 2 := (by
   dsimp only [N0]; rw
    [show 10 * k - k = 9 * k by omega, show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr
    1; ring)
  have hge : 2 ^ (14 * k) ≤ bandSize (10 * k) k := by
    have hK : 1 ≤ K0 (10 * k) k := K0_pos (by omega)
    have hN : 2 ^ (14 * k) ≤ N0 (10 * k) k := (by
     dsimp only [N0]; rw [show 10 * k - k = 9 * k by omega, pow_mul, pow_mul]; exact
      Nat.pow_le_pow_left (by decide : 2 ^ 14 ≤ 3 ^ 9) k)
    calc 2 ^ (14 * k) = 1 * 2 ^ (14 * k) := (Nat.one_mul _).symm
      _ ≤ K0 (10 * k) k * N0 (10 * k) k := Nat.mul_le_mul hK hN
  have hup : 10 ^ (10 * k) ≤ 4 * (10 * k + 1) * bandSize (10 * k) k ^ 2 := by
    calc 10 ^ (10 * k)
        ≤ (10 * k + 1) * (10 * k).choose k * 9 ^ (9 * k) := ten_pow_le_choose_mul_nine_pow k
      _ ≤ (10 * k + 1) * (4 * K0 (10 * k) k ^ 2) * N0 (10 * k) k ^ 2 := by
          rw [h9]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (K_le_four_mul_K0_sq _ _))
      _ = 4 * (10 * k + 1) * bandSize (10 * k) k ^ 2 := by dsimp only [bandSize]; ring
  have hsq : bandSize (10 * k) k ^ 2 ≤ 10 ^ (10 * k) := by
    have hterm : (10 * k).choose k * 9 ^ (9 * k) ≤ 10 ^ (10 * k) := by
      have hb := add_pow (1 : ℕ) 9 (10 * k)
      calc (10 * k).choose k * 9 ^ (9 * k) = 1 ^ k * 9 ^ (10 * k - k) * (10 * k).choose k := by
              rw [one_pow, one_mul, show 10 * k - k = 9 * k by omega, Nat.mul_comm]
        _ ≤ ∑ j ∈ Finset.range (10 * k + 1), 1 ^ j * 9 ^ (10 * k - j) * (10 * k).choose j :=
              Finset.single_le_sum (f := fun j => 1 ^ j * 9 ^ (10 * k - j) * (10 * k).choose j)
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 10 ^ (10 * k) := hb.symm
    calc bandSize (10 * k) k ^ 2 = K0 (10 * k) k ^ 2 * N0 (10 * k) k ^ 2 := by
            dsimp only [bandSize]
            ring
      _ ≤ (10 * k).choose k * 9 ^ (9 * k) := by
          rw [h9]
          exact Nat.mul_le_mul_right _ (K0_sq_le_K _ _)
      _ ≤ 10 ^ (10 * k) := hterm
  refine ⟨hge, hup, hsq, fun hk => ?_⟩
  have hsq2 : bandSize (10 * k) k ^ 2 ≤ (10 ^ (5 * k)) ^ 2 :=
   (calc
    bandSize (10 * k) k ^ 2 ≤ 10 ^ (10 * k) := hsq
    _ = (10 ^ (5 * k)) ^ 2 := (by rw [← pow_mul, show 5 * k * 2 = 10 * k by ring]))
  have hle :
   bandSize (10 * k) k ≤ (10 ^ 5) ^ k :=
   (by rw [← pow_mul]; exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq2)
  calc bandSize (10 * k) k ≤ (10 ^ 5) ^ k := hle
    _ < (4 ^ 9) ^ k := Nat.pow_lt_pow_left (by decide : 10 ^ 5 < 4 ^ 9) (by omega)
    _ = (4 ^ k) ^ 9 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
/-- Smallest positive `j` whose single-band outer capacity `bandSize (10 * j) j` covers `N`. -/
@[expose] def chooseBlockLevel (N : ℕ) : ℕ := ((List.range (Nat.log 2 N + 2)).find? fun j => decide
  (N ≤ bandSize (10 * j) j)).getD 1
/-- Guarantees for `chooseBlockLevel N`: `10*k ≤ 10+log₂ N`, `N ≤ bandSize`, and `N^(1/9) < D k`. -/
theorem chooseBlockLevel_spec {N : ℕ} (hN : 2 ≤ N) : let k := chooseBlockLevel N
    1 ≤ k ∧ 10 * k ≤ 10 + Nat.log 2 N ∧ N ≤ bandSize (10 * k) k ∧ Nat.nthRoot 9 N + 1 ≤ D k ∧
      10 ^ (10 * k) ≤ 4 * 10 ^ 10 * (10 * k + 1) * N ^ 2 := by
  have hex : ∃ j ∈ List.range (Nat.log 2 N + 2), decide (N ≤ bandSize (10 * j) j) = true := by
    refine ⟨Nat.log 2 N + 1, List.mem_range.mpr (by omega), decide_eq_true ?_⟩
    have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hpow : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (14 * (Nat.log 2 N + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (hlt.le.trans hpow).trans (bandSize_ten_bounds _).1
  obtain ⟨k, hk_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hk_eq : chooseBlockLevel N = k := by simp [chooseBlockLevel, hk_find]
  rw [hk_eq]
  have hk_sat : N ≤ bandSize (10 * k) k :=
    of_decide_eq_true (by simpa using List.find?_some hk_find)
  have hk_min : ∀ j < k, bandSize (10 * j) j < N := by
    intro j hj
    have hnot : decide (N ≤ bandSize (10 * j) j) = false := by
      obtain ⟨_, idx, _, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hk_find
      have hk_idx : idx = k := by simpa [List.getElem_range] using hidx_eq
      subst hk_idx
      simpa [List.getElem_range] using hprev j hj
    have := of_decide_eq_false hnot
    omega
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.mul_zero] at hk_sat
    have hb0 : bandSize 0 0 = 1 := by decide
    omega
  have h10k : 10 * k ≤ 10 + Nat.log 2 N := by
    rcases eq_or_lt_of_le hk_pos with rfl | hgt
    · omega
    · have hprev : bandSize (10 * (k - 1)) (k - 1) < N := hk_min (k - 1) (by omega)
      have h2p : 2 ^
       (14 * (k - 1)) < N := lt_of_le_of_lt (bandSize_ten_bounds _).1 hprev
      have hlog : 14 * (k -
       1) ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2p.le
      omega
  have hD : Nat.nthRoot 9 N + 1 ≤ D k := by
    have hlt4 : N < (4 ^ k) ^ 9 := hk_sat.trans_lt ((bandSize_ten_bounds k).2.2.2 hk_pos)
    have hnr : Nat.nthRoot 9 N < 4 ^ k := by
      by_contra hge
      have h1 : (4 ^ k) ^ 9 ≤ Nat.nthRoot 9 N ^ 9 := Nat.pow_le_pow_left (by omega) 9
      have h2 := Nat.pow_nthRoot_le (Or.inl (by decide : 9 ≠ 0)) (a := N)
      omega
    dsimp only [D]
    omega
  have h10 : 10 ^ (10 * k) ≤ 4 * 10 ^ 10 * (10 * k + 1) * N ^ 2 := by
    rcases eq_or_lt_of_le hk_pos with rfl | hgt
    · calc 10 ^ (10 * 1) = 10 ^ 10 := by decide
        _ ≤ 4 * 10 ^ 10 * (10 * 1 + 1) * N ^ 2 := by nlinarith
    · have hprev : bandSize (10 * (k - 1)) (k - 1) < N := hk_min (k - 1) (by omega)
      calc 10 ^ (10 * k) = 10 ^ 10 * 10 ^ (10 * (k - 1)) := by
            rw [← pow_add, show 10 + 10 * (k - 1) = 10 * k by omega]
        _ ≤ 10 ^ 10 * (4 * (10 * (k - 1) + 1) * bandSize (10 * (k - 1)) (k - 1) ^ 2) :=
            Nat.mul_le_mul_left _ (bandSize_ten_bounds (k - 1)).2.1
        _ ≤ 4 * 10 ^ 10 * (10 * k + 1) * N ^ 2 := by
            have hsq := Nat.pow_le_pow_left hprev.le 2
            have hm : 10 * (k - 1) + 1 ≤ 10 * k + 1 :=
             (by omega)
            calc 10 ^ 10 * (4 * (10 * (k - 1) + 1) * bandSize (10 * (k - 1)) (k - 1) ^ 2)
                = 4 * 10 ^ 10 * ((10 * (k - 1) + 1) * bandSize (10 * (k - 1)) (k - 1) ^ 2) := by
                  ring
              _ ≤ 4 * 10 ^ 10 * ((10 * k + 1) * N ^ 2) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hsq)
              _ = 4 * 10 ^ 10 * (10 * k + 1) * N ^ 2 := by ring
  exact ⟨hk_pos, h10k, hk_sat, hD, h10⟩

/-- Minimality of `chooseBlockLevel N`: every smaller level `j` has `bandSize (10 * j) j < N`. -/
theorem chooseBlockLevel_minimal {N : ℕ} (hN : 2 ≤ N) {j : ℕ} (hj : j < chooseBlockLevel N) :
    bandSize (10 * j) j < N := by
  have hk_lt_lim : chooseBlockLevel N < Nat.log 2 N + 2 := by
    have := (chooseBlockLevel_spec hN).2.1
    omega
  by_contra hge
  have hsat_j : decide (N ≤ bandSize (10 * j) j) = true := decide_eq_true (not_lt.mp hge)
  have hmem_j : j ∈ List.range (Nat.log 2 N + 2) := List.mem_range.mpr (lt_trans hj hk_lt_lim)
  obtain ⟨m, hm_find⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun j => decide (N ≤ bandSize (10 * j) j))).mpr ⟨j, hmem_j, hsat_j⟩)
  have hm_eq : chooseBlockLevel N = m := by simp [chooseBlockLevel, hm_find]
  obtain ⟨_, idx, _, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hm_find
  have hm_idx : idx = m := by simpa [List.getElem_range] using hidx_eq
  subst hm_idx
  have hnot := hprev j (by omega)
  simp [List.getElem_range, hsat_j] at hnot

/-- Helper equating a memory-stored output array to `I.perQueryCounts`. -/
theorem outputList_eq_perQueryCounts (I : ChanOVInstance) (mem : ℕ → ℕ) (outHeader : ℕ)
    (hhdr : mem outHeader = I.n)
    (hvals : ∀ i : Fin I.n, mem (outHeader + 1 + i.val) =
      ∑ j : Fin I.n, if isOrthogonal I.left[i.val] I.right[j.val] then 1 else 0) :
    outputList mem outHeader = I.perQueryCounts := by
  rw [outputList_eq_iff]
  refine ⟨by simp [ChanOVInstance.perQueryCounts, hhdr], fun i => ?_⟩
  let i' : Fin I.n := ⟨i.val, by simpa [ChanOVInstance.perQueryCounts] using i.isLt⟩
  change mem (outHeader + 1 + i'.val) = I.perQueryCounts[i.val]
  rw [hvals i']
  simp only [ChanOVInstance.perQueryCounts, List.getElem_ofFn, i']
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
