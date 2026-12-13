/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.Data.BitString.ParityTestBounds
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Parameter schedule, streaming search combinators, and local check-matrix search

Core combinatorics for deterministic sequential initial-test search
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1, Lemma 6.1):

1. **Integer parameter schedule**: `dG`, `ellG`, `qG`, `cG`, `hDist`, `biasDen` and their bounds.
2. **Tuple `IndexFold` combinators**: `allPosIdxTuple` and `searchMatrixTuple` for streaming
   exhaustive verification and matrix search.
3. **Local check-matrix checker and searcher**: `checkLocalCodeDistance` and `findLocalCheckMatrix`
   together with their distance soundness specifications.

## Main definitions

* `Cslib.Complexity.InitialTestsSearch.dG`, `Cslib.Complexity.InitialTestsSearch.ellG`,
  `Cslib.Complexity.InitialTestsSearch.qG`, `Cslib.Complexity.InitialTestsSearch.cG`,
  `Cslib.Complexity.InitialTestsSearch.hDist`, `Cslib.Complexity.InitialTestsSearch.biasDen`:
  Lemma 6.1 integer parameter schedule.
* `Cslib.Complexity.InitialTestsSearch.checkLocalCodeDistance`,
  `Cslib.Complexity.InitialTestsSearch.findLocalCheckMatrix`: streaming local check-matrix
  checker and sequential searcher.

## Main results

* `Cslib.Complexity.InitialTestsSearch.two_mul_qG_mul_cG_le_three_mul`:
  `2 * qG m B * cG m B ≤ 3 * n`.
* `Cslib.Complexity.InitialTestsSearch.checkLocalCodeDistance_eq_true_iff`,
  `Cslib.Complexity.InitialTestsSearch.weight_le_of_findLocalCheckMatrix`: exact correctness of the
  local check-matrix checker and searcher.
-/

@[expose] public section

namespace Cslib.Complexity.InitialTestsSearch
open Finset Cslib.BitString Cslib.GenericRAM

/-! ### Lemma 6.1 integer parameter schedule -/

/-- Logarithmic parameter `μ(m) = ⌊log₂ m⌋ + 1` in Lemma 6.1 of [OpenAI2026ETH]. -/
abbrev mu (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Cayley degree `d_G = min(m, D₀)` (`D₀ = initialRowWeightBound B m`) of [OpenAI2026ETH],
Lemma 6.1. -/
def dG (m B : ℕ) : ℕ := min m (initialRowWeightBound B m)

/-- Cube dimension `ℓ_G = ⌈log₂ ⌈m / d_G⌉⌉` of [OpenAI2026ETH], Lemma 6.1 (`0` if `d_G = 0`). -/
def ellG (m B : ℕ) : ℕ := Nat.clog 2 ((m + dG m B - 1) / dG m B)

/-- Vertex-side size `q_G = 2 ^ ℓ_G` of the double cover in [OpenAI2026ETH], Lemma 6.1. -/
def qG (m B : ℕ) : ℕ := 2 ^ ellG m B

/-- Local parity-check row count `c_G = ⌈d_G / (8 B)⌉` of [OpenAI2026ETH], Lemma 6.1
(`0` if `B = 0`). -/
def cG (m B : ℕ) : ℕ := (dG m B + 8 * B - 1) / (8 * B)

/-- Maximum rejected weight `h = ⌈d_G / (100 B μ)⌉ - 1` for the local code of Lemma 6.1
(`0` if `d_G = 0` or `B = 0`). -/
def hDist (m B : ℕ) : ℕ :=
  (dG m B + 100 * B * (Nat.log 2 m + 1) - 1) / (100 * B * (Nat.log 2 m + 1)) - 1

/-- Reciprocal bias denominator `200 B μ` (`ε = 1 / biasDen m B`) in [OpenAI2026ETH], (6.2). -/
def biasDen (m B : ℕ) : ℕ := 200 * B * (Nat.log 2 m + 1)

/-- Positivity of `dG m B` when `1 ≤ m` and `1 ≤ B`. -/
theorem dG_pos {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : 0 < dG m B := by
  unfold dG initialRowWeightBound; exact Nat.lt_min.2 ⟨hm, by positivity⟩

/-- Covering inequality `m ≤ qG m B * dG m B` for `1 ≤ m` and `1 ≤ B`. -/
theorem le_qG_mul_dG {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : m ≤ qG m B * dG m B :=
  (Nat.le_ceilDiv_mul (dG_pos hm hB)).trans <| by
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- Upper bound `qG m B * dG m B < 2 * m` for `1 ≤ m` and `1 ≤ B`. -/
theorem qG_mul_dG_lt_two_mul {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : qG m B * dG m B < 2 * m := by
  have hd := dG_pos hm hB; set k := (m + dG m B - 1) / dG m B
  rcases le_or_gt k 1 with hk | hk
  · have h0 : ellG m B = 0 := Nat.clog_of_right_le_one hk 2
    have : dG m B ≤ m := Nat.min_le_left _ _; simp only [qG, h0, pow_zero, one_mul]; omega
  · have hell : 0 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by decide)).2 hk
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := (Nat.lt_clog_iff_pow_lt (by decide)).1 (by omega)
    have hle := (Nat.mul_le_mul_left _ hlt).trans (Nat.mul_div_le (m + dG m B - 1) (dG m B))
    have hq : qG m B * dG m B = 2 * (dG m B * 2 ^ (Nat.clog 2 k - 1)) := by
      change 2 ^ Nat.clog 2 k * dG m B = _
      conv_lhs => rw [← Nat.sub_add_cancel hell, Nat.pow_succ]
      ring
    rw [Nat.succ_eq_add_one, Nat.mul_add, mul_one] at hle; omega

/-- Strict upper bound `qG m B < 2 * m` for `1 ≤ m` and `1 ≤ B`. -/
theorem qG_lt_two_mul {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) : qG m B < 2 * m :=
  (Nat.le_mul_of_pos_right _ (dG_pos hm hB)).trans_lt (qG_mul_dG_lt_two_mul hm hB)

/-- Unconditional upper bound `qG m B ≤ 2 * m + 1`. -/
theorem qG_le_two_mul_add_one (m B : ℕ) : qG m B ≤ 2 * m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp only [qG, ellG, dG, Nat.zero_min]; decide
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp only [qG, ellG, dG, initialRowWeightBound, sq, mul_zero, zero_mul, Nat.min_zero,
      Nat.div_zero]; change 1 ≤ 2 * m + 1; omega
  have := qG_lt_two_mul hm hB; omega

/-- When `0 < ellG m B`, `dG m B` attains `initialRowWeightBound B m`. -/
theorem dG_eq_of_ellG_pos {m B : ℕ} (hpos : 0 < ellG m B) :
    dG m B = initialRowWeightBound B m := by
  by_contra hne; have hd : dG m B = m := Nat.min_eq_left (by unfold dG at hne; omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm; · rw [ellG, hd] at hpos; exact absurd hpos (by decide)
  have hdiv : (m + m - 1) / m ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 (by omega))
  have h0 : ellG m B = 0 := by unfold ellG; rw [hd]; exact Nat.clog_of_right_le_one hdiv 2
  omega

/-- Cube dimension bound `ellG m B ≤ mu m`. -/
theorem ellG_le_mu (m B : ℕ) : ellG m B ≤ mu m := by
  rw [ellG, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [dG, Nat.zero_min, add_zero, Nat.zero_sub, Nat.div_zero, Nat.zero_le]
  rcases Nat.eq_zero_or_pos (dG m B) with hd | hd; · simp only [hd, Nat.div_zero, Nat.zero_le]
  refine ((Nat.div_le_iff_le_mul_add_pred hd).2 ?_).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have := Nat.le_mul_of_pos_left m hd; omega

/-- Local parity-check row count bound `cG m B ≤ dG m B + 1`. -/
theorem cG_le_dG_add_one (m B : ℕ) : cG m B ≤ dG m B + 1 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB; · simp only [cG, mul_zero, Nat.div_zero, Nat.zero_le]
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < 8 * B)).2
    ((Nat.sub_le _ _).trans_lt ?_))
  have := Nat.le_mul_of_pos_right (dG m B) (by omega : 0 < 8 * B)
  have : (dG m B + 1 + 1) * (8 * B) = dG m B * (8 * B) + 16 * B := by ring
  change dG m B + 8 * B < (dG m B + 1 + 1) * (8 * B); omega

/-- Row-count budget `2 * qG m B * cG m B ≤ 3 * n` under `m ≤ B * n`. -/
theorem two_mul_qG_mul_cG_le_three_mul {n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hmn : m ≤ B * n) : 2 * qG m B * cG m B ≤ 3 * n := by
  have hmul : 8 * B * cG m B ≤ dG m B + 8 * B - 1 := Nat.mul_div_le _ (8 * B)
  have hBn : B ≤ B * n := Nat.le_mul_of_pos_right B hn
  rcases Nat.eq_zero_or_pos (ellG m B) with h0 | hpos
  · have hq : qG m B = 1 := by simp only [qG, h0, pow_zero]
    have h1 := le_qG_mul_dG hm hB; have h2 : dG m B ≤ m := Nat.min_le_left _ _
    have hd : dG m B = m := by rw [hq, one_mul] at h1; omega
    rw [hq, mul_one]; rw [hd] at hmul
    have : B * (8 * cG m B) = 8 * B * cG m B := by ring
    have : B * (12 * n) = 12 * (B * n) := by ring
    have := Nat.lt_of_mul_lt_mul_left (by omega : B * (8 * cG m B) < B * (12 * n)); omega
  · have h8_le_dG : 8 * B ≤ dG m B := by
      rw [dG_eq_of_ellG_pos hpos, initialRowWeightBound]
      have := Nat.mul_le_mul_left (320000 * B)
        (Nat.mul_pos hB (by positivity : 0 < (Nat.log 2 m + 1) ^ 3))
      have : 320000 * B * (B * (Nat.log 2 m + 1) ^ 3) =
        320000 * B ^ 2 * (Nat.log 2 m + 1) ^ 3 := by ring
      omega
    have : B * (4 * (2 * qG m B * cG m B)) = qG m B * (8 * B * cG m B) := by ring
    have := Nat.mul_le_mul_left (qG m B) (by omega : 8 * B * cG m B ≤ 2 * dG m B)
    have : qG m B * (2 * dG m B) = 2 * (qG m B * dG m B) := by ring
    have := qG_mul_dG_lt_two_mul hm hB; have : B * (4 * (3 * n)) = 12 * (B * n) := by ring
    have : B * (4 * (2 * qG m B * cG m B)) < B * (4 * (3 * n)) := by omega
    have := Nat.lt_of_mul_lt_mul_left this; omega

/-- Expression for `hDist m B + 1` as a ceiling division for `1 ≤ m` and `1 ≤ B`. -/
theorem hDist_succ_eq {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    hDist m B + 1 = (dG m B + 100 * B * mu m - 1) / (100 * B * mu m) := by
  have hd : 1 ≤ dG m B := dG_pos hm hB; have hM : 0 < 100 * B * mu m := by positivity
  have h1 : 1 * (100 * B * mu m) ≤ dG m B + 100 * B * mu m - 1 := by omega
  have := (Nat.le_div_iff_mul_le hM).2 h1; unfold hDist; dsimp only [mu] at *; omega

/-- Upper bound `dG m B ≤ (hDist m B + 1) * (100 * B * (Nat.log 2 m + 1))`. -/
theorem dG_le_hDist_succ_mul {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    dG m B ≤ (hDist m B + 1) * (100 * B * (Nat.log 2 m + 1)) := by
  change dG m B ≤ (hDist m B + 1) * (100 * B * mu m)
  rw [hDist_succ_eq hm hB, ← Nat.ceilDiv_eq_add_pred_div]; exact Nat.le_ceilDiv_mul (by positivity)

/-! ### List/bitstring utilities and tuple `IndexFold` combinators -/

private theorem equivFin_symm_eq_zero_iff {width : ℕ} (k : Fin (2 ^ width)) :
    (equivFin width).symm k = 0 ↔ k.val = 0 := by
  rw [Equiv.symm_apply_eq, Fin.ext_iff, show (0 : BitString width) = fun _ => false from rfl,
    val_equivFin_false]

/-- Reconstruct a rectangular boolean matrix `M` as `List.ofFn (fun i => List.ofFn (ofList c ...))`.
-/
theorem list_eq_ofFn_ofList {r c : ℕ} {M : List (List Bool)}
    (hlen : M.length = r) (hrows : ∀ row ∈ M, row.length = c) :
    M = List.ofFn fun i : Fin r => List.ofFn (ofList c (M.getD i.val [])) := by
  apply List.ext_getElem (by simp only [List.length_ofFn, hlen]); intro i hi _
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, ofFn_ofList (hrows _ (List.getElem_mem hi))]

/-- Row extraction inverse `ofList c ((List.ofFn fun k => List.ofFn (A k)).getD i.val []) = A i`.
-/
theorem ofList_getD_ofFn {r c : ℕ} (A : Fin r → BitString c) (i : Fin r) :
    ofList c ((List.ofFn fun k => List.ofFn (A k)).getD i.val []) = A i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some, ofList_ofFn]

/-- Tuple-based streaming check verifying `test ctx i = true` for all `0 < i < 2 ^ width`. -/
def allPosIdxTuple {γ : Type} (width : ℕ) (ctx : γ) (initOk : Bool)
    (test : γ → ℕ → Bool) : Bool :=
  let (_, _, ok) := IndexFold.run
    (fun (idx, c, ok) => (c, ok && (decide (idx = 0) || test c idx)))
    (2 ^ width) (ctx, initOk)
  ok

private theorem run_allPosIdxTuple_ctx {γ : Type} (ctx : γ) (initOk : Bool)
    (test : γ → ℕ → Bool) (k : ℕ) :
    (IndexFold.run (fun (idx, c, ok) => (c, ok && (decide (idx = 0) || test c idx)))
      k (ctx, initOk)).2.1 = ctx := by
  induction k with
  | zero => rfl
  | succ k ihk => simp only [IndexFold.run_succ, IndexFold.step, ihk]

private theorem allPosIdxTuple_eq_true_iff {γ : Type} (width : ℕ) (ctx : γ) (initOk : Bool)
    (test : γ → ℕ → Bool) :
    allPosIdxTuple width ctx initOk test = true ↔
      initOk = true ∧ ∀ i < 2 ^ width, i ≠ 0 → test ctx i = true := by
  suffices ∀ n,
      (IndexFold.run (fun (idx, c, ok) => (c, ok && (decide (idx = 0) || test c idx)))
        n (ctx, initOk)).2.2 = true ↔
      initOk = true ∧ ∀ i < n, i ≠ 0 → test ctx i = true from
    this (2 ^ width)
  intro n; induction n with
  | zero => simp only [IndexFold.run_zero, Nat.not_lt_zero, false_implies, implies_true, and_true]
  | succ n ih =>
    rw [IndexFold.run_succ]
    simp only [IndexFold.step, IndexFold.run_index, run_allPosIdxTuple_ctx, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, ih]
    refine ⟨fun ⟨⟨hinit, hprev⟩, hlast⟩ => ⟨hinit, fun i hi hne => ?_⟩,
      fun ⟨hinit, hall⟩ => ⟨⟨hinit, fun i hi hne => hall i (Nat.lt_succ_of_lt hi) hne⟩, ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl; · exact hprev i hlt hne
      exact hlast.resolve_left hne
    · exact if h0 : n = 0 then Or.inl h0 else Or.inr (hall n (Nat.lt_succ_self n) h0)

/-- Characterization of `allPosIdxTuple` evaluated on `lowBits (widthOf ctx) i` across all
nonzero `w : BitString (widthOf ctx)`. -/
theorem allPosIdxTuple_lowBits_eq_true_iff {γ : Type} (widthOf : γ → ℕ) (ctx : γ)
    (initOk : Bool) (test : γ → List Bool → Bool) :
    allPosIdxTuple (widthOf ctx) ctx initOk (fun c i => test c (lowBits (widthOf c) i)) =
      true ↔
      initOk = true ∧ ∀ w : BitString (widthOf ctx), w ≠ 0 → test ctx (List.ofFn w) = true := by
  rw [allPosIdxTuple_eq_true_iff]
  refine and_congr_right' ⟨fun hall w hw0 => ?_, fun hall idx hidx hne => ?_⟩
  · let k := equivFin (widthOf ctx) w
    have hk0 : k.val ≠ 0 := fun hk => hw0 <| by
      rw [← (equivFin (widthOf ctx)).symm_apply_apply w]
      exact (equivFin_symm_eq_zero_iff k).2 hk
    have htest := hall k.val k.isLt hk0
    rwa [lowBits_eq_ofFn_equivFin_symm _ k, Equiv.symm_apply_apply] at htest
  · let k : Fin (2 ^ widthOf ctx) := ⟨idx, hidx⟩
    have hw0 : (equivFin (widthOf ctx)).symm k ≠ 0 :=
      fun h0 => hne ((equivFin_symm_eq_zero_iff k).1 h0)
    rw [lowBits_eq_ofFn_equivFin_symm _ k]
    exact hall _ hw0

/-- Single `IndexFold` transition step for tuple-based exhaustive matrix search. -/
def searchMatrixTupleStep {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool)
    (p : ℕ × Q × Bool × List (List Bool)) : Q × Bool × List (List Bool) :=
  let (idx, q, found, best) := p
  (q, if found then (found, best) else
    let cand := listRows (rowsOf q) (colsOf q) (lowBits (rowsOf q * colsOf q) idx)
    if check q cand then (true, cand) else (found, best))

/-- Tuple-based exhaustive search over `0 .. 2 ^ (rowsOf q * colsOf q) - 1`, returning the first
passing `rowsOf q × colsOf q` matrix or the all-`false` fallback
`listRows (rowsOf q) (colsOf q) []`. -/
def searchMatrixTuple {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (q : Q) : List (List Bool) :=
  let (_, _, _, best) := IndexFold.run (searchMatrixTupleStep rowsOf colsOf check)
    (2 ^ (rowsOf q * colsOf q)) (q, false, listRows (rowsOf q) (colsOf q) [])
  best

/-- Loop invariant for `searchMatrixTupleStep` after `n` steps. -/
theorem run_searchMatrixTuple_inv {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (n : ℕ) (q : Q) :
    let (_, q', found, best) := IndexFold.run (searchMatrixTupleStep rowsOf colsOf check) n
      (q, false, listRows (rowsOf q) (colsOf q) [])
    q' = q ∧ (∃ w, best = listRows (rowsOf q) (colsOf q) w) ∧
      (found = true → check q best = true) ∧
      ((∃ i < n, check q (listRows (rowsOf q) (colsOf q)
        (lowBits (rowsOf q * colsOf q) i)) = true) → found = true) := by
  induction n with
  | zero =>
    exact ⟨rfl, ⟨[], rfl⟩, fun h => Bool.noConfusion h,
      fun ⟨_, hi, _⟩ => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    rcases hrun : IndexFold.run (searchMatrixTupleStep rowsOf colsOf check) n
        (q, false, listRows (rowsOf q) (colsOf q) []) with ⟨k, q', found, best⟩
    rw [hrun] at ih
    obtain ⟨hq, ⟨w, hw⟩, hsound, hcomp⟩ := ih
    dsimp only; rw [IndexFold.run_succ, hrun]
    have hk : k = n := by
      have := IndexFold.run_index (searchMatrixTupleStep rowsOf colsOf check) n
        (q, false, listRows (rowsOf q) (colsOf q) [])
      rw [hrun] at this; exact this
    rw [hk, hq]
    dsimp only [IndexFold.step, searchMatrixTupleStep]
    cases found
    · rw [ite_eq_right Bool.false_ne_true]
      set cand := listRows (rowsOf q) (colsOf q) (lowBits (rowsOf q * colsOf q) n)
      cases hcand : check q cand
      · rw [ite_eq_right Bool.false_ne_true]
        refine ⟨rfl, ⟨w, hw⟩, fun h => Bool.noConfusion h, fun ⟨i, hi, hok⟩ => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (Bool.false_ne_true (hcomp ⟨i, hlt, hok⟩)).elim
        · exact Bool.noConfusion (hcand.symm.trans hok)
      · rw [ite_eq_left rfl]; exact ⟨rfl, ⟨_, rfl⟩, fun _ => hcand, fun _ => rfl⟩
    · rw [ite_eq_left rfl]; exact ⟨rfl, ⟨w, hw⟩, fun _ => hsound rfl, fun _ => rfl⟩

/-- Soundness of `searchMatrixTuple` whenever a passing witness matrix exists. -/
theorem searchMatrixTuple_sound {Q : Type} (rowsOf colsOf : Q → ℕ)
    (check : Q → List (List Bool) → Bool) (q : Q)
    (hex : ∃ M : Fin (rowsOf q) → BitString (colsOf q),
      check q (List.ofFn fun r => List.ofFn (M r)) = true) :
    check q (searchMatrixTuple rowsOf colsOf check q) = true := by
  obtain ⟨M, hM⟩ := hex
  have hinv := run_searchMatrixTuple_inv rowsOf colsOf check (2 ^ (rowsOf q * colsOf q)) q
  dsimp only [searchMatrixTuple]
  rcases hrun : IndexFold.run (searchMatrixTupleStep rowsOf colsOf check)
      (2 ^ (rowsOf q * colsOf q)) (q, false, listRows (rowsOf q) (colsOf q) []) with
    ⟨_, q', found, best⟩
  rw [hrun] at hinv
  obtain ⟨-, -, hsound, hcomp⟩ := hinv
  let k : Fin (2 ^ (rowsOf q * colsOf q)) := equivFin (rowsOf q * colsOf q) (blocksEquiv.symm M)
  have hcand : listRows (rowsOf q) (colsOf q) (lowBits (rowsOf q * colsOf q) k.val) =
      List.ofFn (fun r => List.ofFn (M r)) := by
    rw [lowBits_eq_ofFn_equivFin_symm _ k, Equiv.symm_apply_apply, listRows_ofFn,
      block_blocksEquiv_symm]
  exact hsound (hcomp ⟨k.val, k.isLt, hcand ▸ hM⟩)

/-! ### Local check-matrix checker and sequential searcher -/

/-- Streaming local-code distance checker ([OpenAI2026ETH], Lemma 6.1) via `IndexFold.run`:
checks that `H0` has `c` rows of length `d` and every nonzero `w ∈ {0, 1} ^ d \ {0}` in its
`GF(2)` kernel has Hamming weight at least `minDist`, returning `false` on any violation. -/
def checkLocalCodeDistance (c d minDist : ℕ) (H0 : List (List Bool)) : Bool :=
  allPosIdxTuple d ((c, d, minDist), H0)
    ((H0.length == c) && H0.all (fun row => row.length == d))
    (fun _ idx =>
      let w := lowBits d idx
      !(H0.all fun row => !listDot row w) || decide (minDist ≤ w.count true))

/-- Exact characterization of `checkLocalCodeDistance`. -/
theorem checkLocalCodeDistance_eq_true_iff (c d minDist : ℕ) (H0 : List (List Bool)) :
    checkLocalCodeDistance c d minDist H0 = true ↔
      H0.length = c ∧ (∀ row ∈ H0, row.length = d) ∧
        ∀ w : Fin d → Bool, w ≠ 0 →
          (∀ i : Fin c, ofList d (H0.getD i.val []) ⬝ᵥ w = false) → minDist ≤ weight w := by
  rw [checkLocalCodeDistance, allPosIdxTuple_lowBits_eq_true_iff (fun _ => d) _ _
      (fun _ w => !(H0.all fun row => !listDot row w) || decide (minDist ≤ w.count true))]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  have hker_iff (hlen : H0.length = c) (hrows : ∀ row ∈ H0, row.length = d) (w : BitString d) :
      H0.all (fun row => !listDot row (List.ofFn w)) = true ↔
        ∀ i : Fin c, ofList d (H0.getD i.val []) ⬝ᵥ w = false := by
    nth_rw 1 [list_eq_ofFn_ofList hlen hrows]
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      Bool.not_eq_true', listDot_ofFn]
  refine ⟨fun ⟨⟨hlen, hrows⟩, hall⟩ => ⟨hlen, hrows, fun w hw0 hker => ?_⟩,
    fun ⟨hlen, hrows, hdist⟩ => ⟨⟨hlen, hrows⟩, fun w hw0 => ?_⟩⟩
  · have htest := hall w hw0
    rw [(hker_iff hlen hrows w).2 hker] at htest
    simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq, count_true_ofFn] using htest
  · by_cases hkerList : H0.all (fun row => !listDot row (List.ofFn w)) = true
    · rw [hkerList, Bool.not_true, Bool.false_or, decide_eq_true_eq, count_true_ofFn]
      exact hdist w hw0 ((hker_iff hlen hrows w).1 hkerList)
    · rw [Bool.eq_false_iff.mpr hkerList]; rfl

/-- Sequential `IndexFold` search ([OpenAI2026ETH], Lemma 6.1) over `0 .. 2 ^ (c * d) - 1`,
returning the first `c × d` check matrix passing `checkLocalCodeDistance`, or the total all-`false`
fallback `listRows c d []` when no candidate passes. -/
def findLocalCheckMatrix (c d minDist : ℕ) : List (List Bool) :=
  searchMatrixTuple (fun (c, _, _) => c) (fun (_, d, _) => d)
    (fun (c, d, minDist) => checkLocalCodeDistance c d minDist) (c, d, minDist)

/-- Soundness of `findLocalCheckMatrix` when a check matrix of distance `minDist` exists. -/
theorem weight_le_of_findLocalCheckMatrix {c d minDist : ℕ}
    (hex : ∃ A : Fin c → Fin d → Bool,
      ∀ w : Fin d → Bool, w ≠ 0 → (∀ i, A i ⬝ᵥ w = false) → minDist ≤ weight w) :
    let H0 := findLocalCheckMatrix c d minDist
    checkLocalCodeDistance c d minDist H0 = true ∧
      H0.length = c ∧ (∀ row ∈ H0, row.length = d) ∧
      ∀ w : Fin d → Bool, w ≠ 0 →
        (∀ i : Fin c, ofList d (H0.getD i.val []) ⬝ᵥ w = false) → minDist ≤ weight w := by
  obtain ⟨A, hA⟩ := hex
  have hcheck : checkLocalCodeDistance c d minDist (findLocalCheckMatrix c d minDist) = true := by
    rw [findLocalCheckMatrix]
    apply searchMatrixTuple_sound (fun (c, _, _) => c) (fun (_, d, _) => d)
      (fun (c, d, minDist) cand => checkLocalCodeDistance c d minDist cand) (c, d, minDist)
    refine ⟨A, (checkLocalCodeDistance_eq_true_iff c d minDist _).2 ⟨List.length_ofFn, by
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, List.length_ofFn,
        implies_true], ?_⟩⟩
    intro w hw0 hker; exact hA w hw0 fun i => by simpa only [ofList_getD_ofFn] using hker i
  exact ⟨hcheck, (checkLocalCodeDistance_eq_true_iff c d minDist _).1 hcheck⟩

end Cslib.Complexity.InitialTestsSearch
