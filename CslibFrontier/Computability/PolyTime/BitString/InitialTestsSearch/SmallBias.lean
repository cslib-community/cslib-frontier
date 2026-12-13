/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch.Core
public import CslibFrontier.Foundations.Combinatorics.Expander.TannerCode
public import CslibFrontier.Probability.SmallBias.Random
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.InitialTests
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Small-bias shift search and shortened Tanner parity-check matrix assembly

Small-bias shift checking and search (`checkSmallBiasShifts`, `findSmallBiasShifts`), shortened
Tanner check-matrix assembly (`buildShortenedTannerRows`), and unconditional Lemma 6.1 initial-test
matrix correctness (`initialTestsRows`, `initialTestsRows_spec`) from [OpenAI2026ETH], §6.1.

## Main definitions

* `Cslib.Complexity.InitialTestsSearch.checkSmallBiasShifts`,
  `Cslib.Complexity.InitialTestsSearch.findSmallBiasShifts`: streaming small-bias shift checker and
  sequential searcher.
* `Cslib.Complexity.InitialTestsSearch.buildShortenedTannerRows`,
  `Cslib.Complexity.InitialTestsSearch.initialTestsRows`: shortened Tanner check-matrix assembly.

## Main results

* `Cslib.Complexity.InitialTestsSearch.checkSmallBiasShifts_eq_true_iff`,
  `Cslib.Complexity.InitialTestsSearch.isSmallBias_findSmallBiasShifts`: small-bias checker and
  searcher specifications.
* `Cslib.Complexity.InitialTestsSearch.le_weight_of_buildShortenedTannerRows`,
  `Cslib.Complexity.InitialTestsSearch.initialTestsRows_spec`,
  `Cslib.Complexity.InitialTestsSearch.map_ofList_initialTestsRows_spec`: shortened Tanner distance
  transfer and unconditional Lemma 6.1 kernel-weight lower bound.
-/

@[expose] public section

namespace Cslib.Complexity.InitialTestsSearch
open Finset Cslib.BitString Cslib.GenericRAM Cslib.Probability.PMF

/-! ### Small-bias shift checker and sequential searcher -/

/-- Streaming small-bias shift checker ([OpenAI2026ETH], Lemma 6.1, eq. (6.2)): checks that
`shifts` has `d` rows of length `ell` and `|d - 2 * odd(b)| * maxBiasDen ≤ maxBiasNum * d` on all
nonzero masks `b ∈ {0, 1} ^ ell \ {0}`, returning `false` on any shape or bias violation. -/
def checkSmallBiasShifts (ell d maxBiasNum maxBiasDen : ℕ) (shifts : List (List Bool)) : Bool :=
  allPosIdxTuple ell ((ell, d, maxBiasNum, maxBiasDen), shifts)
    ((shifts.length == d) && shifts.all (fun row => row.length == ell))
    (fun _ idx =>
      let odd := shifts.countP fun row => listDot row (lowBits ell idx)
      let diff := (d - 2 * odd) + (2 * odd - d)
      decide (diff * maxBiasDen ≤ maxBiasNum * d))

/-- Exact characterization of `checkSmallBiasShifts` for `d ≥ 1` and `0 < maxBiasDen`. -/
theorem checkSmallBiasShifts_eq_true_iff {ell d maxBiasNum maxBiasDen : ℕ} [NeZero d]
    (hden : 0 < maxBiasDen) (shifts : List (List Bool)) :
    checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts = true ↔
      shifts.length = d ∧ (∀ row ∈ shifts, row.length = ell) ∧
        IsSmallBias ((maxBiasNum : ℝ) / maxBiasDen)
          ((uniformOfFintype (Fin d)).map fun j => ofList ell (shifts.getD j.val [])) := by
  have hd : 0 < d := NeZero.pos d; have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdenR : (0 : ℝ) < maxBiasDen := by exact_mod_cast hden
  rw [checkSmallBiasShifts, allPosIdxTuple_lowBits_eq_true_iff (fun _ => ell) _ _
      (fun _ bits =>
        let odd := shifts.countP (fun row => listDot row bits)
        let diff := (d - 2 * odd) + (2 * odd - d)
        decide (diff * maxBiasDen ≤ maxBiasNum * d))]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  set s : Fin d → Fin ell → Bool := fun j => ofList ell (shifts.getD j.val [])
  have hodd_eq (hlen : shifts.length = d) (hrows : ∀ row ∈ shifts, row.length = ell)
      (b : BitString ell) : shifts.countP (fun row => listDot row (List.ofFn b)) =
        #{j : Fin d | parityOn {i : Fin ell | b i = true} (s j) = true} := by
    nth_rw 1 [list_eq_ofFn_ofList hlen hrows]
    rw [List.countP_ofFn]; congr 1; ext j
    simp only [mem_filter, mem_univ, true_and]; rw [listDot_ofFn, dotProduct_eq_parityOn]
  have hbias_iff (S : Finset (Fin ell)) :
      ((d - 2 * #{j : Fin d | parityOn S (s j) = true}) +
        (2 * #{j : Fin d | parityOn S (s j) = true} - d)) * maxBiasDen ≤ maxBiasNum * d ↔
        |bias ((uniformOfFintype (Fin d)).map s) S| ≤ (maxBiasNum : ℝ) / maxBiasDen := by
    have hcast (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
      rcases le_total a b with h | h <;>
        simp only [Nat.sub_eq_zero_of_le h, zero_add, add_zero, Nat.cast_sub h]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      · exact (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))).symm
    rw [← @Nat.cast_le ℝ, Nat.cast_mul, Nat.cast_mul, hcast, Nat.cast_mul,
      Nat.cast_ofNat, ← sum_chi_eq S s, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card,
      Fintype.card_fin, abs_div, abs_of_pos hdR, div_le_div_iff₀ hdR hdenR]
  refine ⟨fun ⟨⟨hlen, hrows⟩, hall⟩ => ⟨hlen, hrows, fun S hS => ?_⟩,
    fun ⟨hlen, hrows, hbias⟩ => ⟨⟨hlen, hrows⟩, fun b hb0 => ?_⟩⟩
  · let b : BitString ell := fun i => decide (i ∈ S)
    have hb0 : b ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hS; intro h0; have := congrFun h0 i₀
      simp only [b, hi₀, decide_true] at this; exact Bool.false_ne_true this.symm
    have htest := hall b hb0
    have hS_eq : ({i : Fin ell | b i = true} : Finset (Fin ell)) = S := by
      ext i; simp only [b, mem_filter, mem_univ, decide_eq_true_eq, true_and]
    rw [decide_eq_true_eq, hodd_eq hlen hrows b, hS_eq] at htest; exact (hbias_iff S).1 htest
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb0; rw [decide_eq_true_eq, hodd_eq hlen hrows b]
    exact (hbias_iff _).2 (hbias _ ⟨i₀, mem_filter.mpr ⟨mem_univ i₀,
      Bool.eq_true_of_not_eq_false hi₀⟩⟩)

/-- Sequential `IndexFold` search ([OpenAI2026ETH], Lemma 6.1) over `0 .. 2 ^ (d * ell) - 1`,
returning the first `d × ell` shift table passing `checkSmallBiasShifts`, or the total all-`false`
fallback `listRows d ell []` when no candidate passes. -/
def findSmallBiasShifts (ell d maxBiasNum maxBiasDen : ℕ) : List (List Bool) :=
  searchMatrixTuple (fun (_, d, _, _) => d) (fun (ell, _, _, _) => ell)
    (fun (ell, d, num, den) => checkSmallBiasShifts ell d num den)
    (ell, d, maxBiasNum, maxBiasDen)

/-- Soundness of `findSmallBiasShifts` for `d ≥ 1` and `0 < maxBiasDen` when a witness exists. -/
theorem isSmallBias_findSmallBiasShifts {ell d maxBiasNum maxBiasDen : ℕ} [NeZero d]
    (hden : 0 < maxBiasDen) (hex : ∃ s : Fin d → Fin ell → Bool,
      IsSmallBias ((maxBiasNum : ℝ) / maxBiasDen) ((uniformOfFintype (Fin d)).map s)) :
    let shifts := findSmallBiasShifts ell d maxBiasNum maxBiasDen
    checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts = true ∧
      shifts.length = d ∧ (∀ row ∈ shifts, row.length = ell) ∧
      IsSmallBias ((maxBiasNum : ℝ) / maxBiasDen)
        ((uniformOfFintype (Fin d)).map fun j => ofList ell (shifts.getD j.val [])) := by
  obtain ⟨s, hs⟩ := hex
  have hcheck : checkSmallBiasShifts ell d maxBiasNum maxBiasDen
      (findSmallBiasShifts ell d maxBiasNum maxBiasDen) = true := by
    rw [findSmallBiasShifts]
    apply searchMatrixTuple_sound (fun (_, d, _, _) => d) (fun (ell, _, _, _) => ell)
      (fun (ell, d, num, den) => checkSmallBiasShifts ell d num den)
      (ell, d, maxBiasNum, maxBiasDen)
    refine ⟨s, (checkSmallBiasShifts_eq_true_iff hden _).2 ⟨List.length_ofFn, by
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, List.length_ofFn,
        implies_true], ?_⟩⟩
    convert hs using 2; funext j; exact ofList_getD_ofFn s j
  exact ⟨hcheck, (checkSmallBiasShifts_eq_true_iff hden _).1 hcheck⟩

/-! ### Shortened Tanner parity-check matrix builder -/

private def edgeEmbedding {m ell d : ℕ} (hd : 0 < d) (hm : m ≤ 2 ^ ell * d) :
    Fin m ↪ (Fin ell → Bool) × Fin d where
  toFun e := ((equivFin ell).symm ⟨e.val / d, (Nat.div_lt_iff_lt_mul hd).2 (e.isLt.trans_le hm)⟩,
    ⟨e.val % d, Nat.mod_lt e.val hd⟩)
  inj' e₁ e₂ h := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hdiv : e₁.val / d = e₂.val / d := congrArg Fin.val ((equivFin ell).symm.injective h₁)
    have hmod : e₁.val % d = e₂.val % d := congrArg Fin.val h₂
    ext; rw [← Nat.div_add_mod e₁.val d, ← Nat.div_add_mod e₂.val d, hdiv, hmod]

/-- Construct the `2 * 2 ^ ell * c` parity-check rows of length `m` for the shortened Tanner code
([OpenAI2026ETH], Lemma 6.1, p. 42), matching `Cslib.BitString.Tanner.shortRow`. Fills entries with
`false` when `d = 0` and pads/truncates missing `shifts` or `H0` entries with `false`. -/
def buildShortenedTannerRows (m ell d c : ℕ) (shifts H0 : List (List Bool)) : List (List Bool) :=
  [false, true].flatMap fun side =>
    (List.range (2 ^ ell)).flatMap fun vIdx =>
      let vBits := lowBits ell vIdx
      (List.range c).map fun i =>
        let aRow := H0.getD i []
        (List.range m).map fun e =>
          if d == 0 then false else
            let uBits := lowBits ell (e / d); let port := e % d
            let sBits := listRow ell 0 (shifts.getD port [])
            let endBits := if side then uBits.zipWith Bool.xor sBits else uBits
            if !(endBits.zipWith Bool.xor vBits).any id then aRow.getD port false else false

/-- Total row count `2 * 2 ^ ell * c` of `buildShortenedTannerRows`. -/
@[simp] theorem length_buildShortenedTannerRows (m ell d c : ℕ) (shifts H0 : List (List Bool)) :
    (buildShortenedTannerRows m ell d c shifts H0).length = 2 * 2 ^ ell * c := by
  rw [buildShortenedTannerRows, List.length_flatMap_of_forall_length_eq
    (k := 2 ^ ell * c) (fun _ _ => by
      rw [List.length_flatMap_of_forall_length_eq (k := c)
        (fun _ _ => by simp only [List.length_map, List.length_range]), List.length_range])]
  simp [Nat.mul_assoc]

/-- Every row produced by `buildShortenedTannerRows` has length `m`. -/
theorem length_mem_buildShortenedTannerRows {m ell d c : ℕ} {shifts H0 : List (List Bool)}
    {row : List Bool} (hrow : row ∈ buildShortenedTannerRows m ell d c shifts H0) :
    row.length = m := by
  simp only [buildShortenedTannerRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range, List.mem_map] at hrow
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hrow; simp only [List.length_map, List.length_range]

private theorem xor_any_eq_false_iff {ell : ℕ} (x y : BitString ell) :
    ((List.ofFn x).zipWith Bool.xor (List.ofFn y)).any id = false ↔ x = y := by
  have hxor (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  rw [← ofFn_add, List.any_eq_false]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq,
    Bool.not_eq_true, Pi.add_apply, Bool.add_eq_xor, hxor, funext_iff]

private theorem buildRow_eq_ofFn_shortRow {m ell d c : ℕ} (hd : 0 < d) (hm : m ≤ 2 ^ ell * d)
    (shifts H0 : List (List Bool)) (side : Bool) (v : Fin (2 ^ ell)) (i : Fin c) :
    (List.range m).map (fun e =>
      if d == 0 then false else
        let uBits := lowBits ell (e / d); let port := e % d
        let sBits := listRow ell 0 (shifts.getD port [])
        let endBits := if side then uBits.zipWith Bool.xor sBits else uBits
        if !(endBits.zipWith Bool.xor (lowBits ell v.val)).any id then
          (H0.getD i.val []).getD port false else false) =
      List.ofFn (Tanner.shortRow (fun j : Fin d => ofList ell (shifts.getD j.val []))
        (fun r : Fin c => ofList d (H0.getD r.val []))
        (edgeEmbedding hd hm) (side, (equivFin ell).symm v, i)) := by
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
  intro e he _; simp only [List.length_map, List.length_range] at he; let ef : Fin m := ⟨e, he⟩
  set endPt := if side then (edgeEmbedding hd hm ef).1 +
      ofList ell (shifts.getD (edgeEmbedding hd hm ef).2.val []) else (edgeEmbedding hd hm ef).1
  have hu : lowBits ell (e / d) = List.ofFn (edgeEmbedding hd hm ef).1 :=
    lowBits_eq_ofFn_equivFin_symm _ ⟨e / d, (Nat.div_lt_iff_lt_mul hd).2 (he.trans_le hm)⟩
  have hs : listRow ell 0 (shifts.getD (e % d) []) =
      List.ofFn (ofList ell (shifts.getD (edgeEmbedding hd hm ef).2.val [])) :=
    listRow_zero ell (shifts.getD (e % d) [])
  have hend : (if side then (lowBits ell (e / d)).zipWith Bool.xor
        (listRow ell 0 (shifts.getD (e % d) [])) else lowBits ell (e / d)) = List.ofFn endPt := by
    rw [hu, hs]; cases side <;> simp only [endPt, ↓reduceIte, Bool.false_eq_true, ofFn_add]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, beq_false_of_ne hd.ne',
    Bool.false_eq_true, ↓reduceIte, hend, lowBits_eq_ofFn_equivFin_symm _ v, Tanner.shortRow]
  change (if !((List.ofFn endPt).zipWith Bool.xor (List.ofFn ((equivFin ell).symm v))).any id then
      (H0.getD i.val []).getD (e % d) false else false) =
    if endPt = (equivFin ell).symm v then ofList d (H0.getD i.val []) (edgeEmbedding hd hm ef).2
      else false
  by_cases heq : endPt = (equivFin ell).symm v
  · rw [(xor_any_eq_false_iff _ _).2 heq]; simp only [heq, Bool.not_false, ↓reduceIte]; rfl
  · rw [Bool.eq_true_of_not_eq_false fun h => heq ((xor_any_eq_false_iff _ _).1 h)]
    simp only [heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Row-weight bound `row.count true ≤ d` for `buildShortenedTannerRows`. -/
theorem count_true_mem_buildShortenedTannerRows_le {m ell d c : ℕ} (hd : 0 < d)
    (hm : m ≤ 2 ^ ell * d) {shifts H0 : List (List Bool)} {row : List Bool}
    (hrow : row ∈ buildShortenedTannerRows m ell d c shifts H0) : row.count true ≤ d := by
  simp only [buildShortenedTannerRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range, List.mem_map] at hrow
  obtain ⟨side, _, vIdx, hv, i, hi, rfl⟩ := hrow
  rw [buildRow_eq_ofFn_shortRow hd hm shifts H0 side ⟨vIdx, hv⟩ ⟨i, hi⟩, count_true_ofFn]
  exact Tanner.weight_shortRow_le _ _ _ _

/-- Distance transfer from `Tanner.le_weight_of_shortRow` for `d ≥ 1`, `0 < maxBiasDen`. -/
theorem le_weight_of_buildShortenedTannerRows {m ell d c maxBiasNum maxBiasDen h : ℕ}
    [NeZero d] (hden : 0 < maxBiasDen) (hm : m ≤ 2 ^ ell * d) {shifts H0 : List (List Bool)}
    (hshifts : checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts = true)
    (hH0 : checkLocalCodeDistance c d (h + 1) H0 = true) {z : Fin m → Bool} (hz0 : z ≠ 0)
    (hz : ∀ row ∈ buildShortenedTannerRows m ell d c shifts H0, ofList m row ⬝ᵥ z = false) :
    ((h + 1 : ℕ) : ℝ) * ((h + 1 : ℕ) - ((maxBiasNum : ℝ) / maxBiasDen) * d) * 2 ^ ell ≤
      d * weight z := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdenR : (0 : ℝ) < maxBiasDen := by exact_mod_cast hden
  have hs := ((checkSmallBiasShifts_eq_true_iff hden shifts).1 hshifts).2.2
  have hA := ((checkLocalCodeDistance_eq_true_iff c d (h + 1) H0).1 hH0).2.2
  refine Tanner.le_weight_of_shortRow (fun j : Fin d => ofList ell (shifts.getD j.val []))
    (by positivity) hs (fun i : Fin c => ofList d (H0.getD i.val []))
    (fun w hw0 hker => Nat.lt_of_succ_le (hA w hw0 hker)) (edgeEmbedding hd hm) ?_ hz0
  rintro ⟨side, u, i⟩; let v : Fin (2 ^ ell) := equivFin ell u
  have hrow := hz _ (by
    simp only [buildShortenedTannerRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_range, List.mem_map]
    exact ⟨side, by cases side <;> decide, v.val, v.isLt, i.val, i.isLt, rfl⟩)
  rwa [buildRow_eq_ofFn_shortRow hd hm shifts H0 side v i, ofList_ofFn,
    (equivFin ell).symm_apply_apply u] at hrow

/-- Specialization of `buildShortenedTannerRows` to Lemma 6.1 (`1 ≤ n, m, B`, `m ≤ B * n`). -/
theorem le_mul_weight_of_buildShortenedTannerRows_params {n m B : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B) (hmn : m ≤ B * n) {shifts H0 : List (List Bool)}
    (hshifts : checkSmallBiasShifts (ellG m B) (dG m B) 1 (biasDen m B) shifts = true)
    (hH0 : checkLocalCodeDistance (cG m B) (dG m B) (hDist m B + 1) H0 = true) :
    let rows := buildShortenedTannerRows m (ellG m B) (dG m B) (cG m B) shifts H0
    rows.length ≤ 3 * n ∧
      (∀ row ∈ rows, row.length = m ∧ row.count true ≤ initialRowWeightBound B m) ∧
      ∀ z : Fin m → Bool, z ≠ 0 →
        (∀ row ∈ rows, ofList m row ⬝ᵥ z = false) → m ≤ greedyRowListLength B m * weight z := by
  have hd : 0 < dG m B := dG_pos hm hB; have : NeZero (dG m B) := ⟨hd.ne'⟩
  have hqd : m ≤ 2 ^ ellG m B * dG m B := le_qG_mul_dG hm hB
  have hden : 0 < biasDen m B := by unfold biasDen; positivity
  refine ⟨(length_buildShortenedTannerRows _ _ _ _ _ _).le.trans
      (two_mul_qG_mul_cG_le_three_mul hn hm hB hmn),
    fun row hrow => ⟨length_mem_buildShortenedTannerRows hrow,
      (count_true_mem_buildShortenedTannerRows_le hd hqd hrow).trans (Nat.min_le_right _ _)⟩,
    fun z hz0 hz => ?_⟩
  have htan := le_weight_of_buildShortenedTannerRows hden hqd hshifts hH0 hz0 hz
  set D : ℝ := 100 * (B : ℝ) * (mu m : ℝ); have hM : 0 < D := by positivity
  have hh_ge : (dG m B : ℝ) / D ≤ ((hDist m B + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hM]; dsimp only [D, mu]; exact_mod_cast dG_le_hDist_succ_mul hm hB
  have hdiff_ge : (dG m B : ℝ) / (2 * D) ≤
      ((hDist m B + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / (biasDen m B : ℝ) * (dG m B : ℝ) := by
    have : ((1 : ℕ) : ℝ) / (biasDen m B : ℝ) * (dG m B : ℝ) = (dG m B : ℝ) / (2 * D) := by
      dsimp only [D]; unfold biasDen mu; push_cast; ring
    have : (dG m B : ℝ) / D = 2 * ((dG m B : ℝ) / (2 * D)) := by ring
    linarith
  have hd0 : 0 ≤ (dG m B : ℝ) / D := by positivity
  have hmulP := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (mul_le_mul hh_ge hdiff_ge (by positivity) (hd0.trans hh_ge)) (by positivity)).trans htan)
    (by unfold greedyRowListLength; positivity : (0 : ℝ) ≤ greedyRowListLength B m)
  have hP_ident : ((dG m B : ℝ) / D) * ((dG m B : ℝ) / (2 * D)) * 2 ^ ellG m B *
      (greedyRowListLength B m : ℝ) = (dG m B : ℝ) * ((qG m B * dG m B : ℕ) : ℝ) := by
    dsimp only [D]; unfold greedyRowListLength qG mu; push_cast; field_simp; ring
  rw [hP_ident] at hmulP
  have := le_of_mul_le_mul_left (hmulP.trans_eq ((mul_right_comm _ _ _).trans (mul_assoc _ _ _)))
    (by exact_mod_cast hd : (0 : ℝ) < dG m B)
  exact (le_qG_mul_dG hm hB).trans (by exact_mod_cast this)

/-! ### Unconditional Lemma 6.1 initial-tests assembly -/

private theorem exists_shifts_params {m B : ℕ} [NeZero (dG m B)] (hB : 1 ≤ B) :
    ∃ s : Fin (dG m B) → Fin (ellG m B) → Bool,
      IsSmallBias ((1 : ℝ) / biasDen m B) ((uniformOfFintype (Fin (dG m B))).map s) := by
  rcases Nat.eq_zero_or_pos (ellG m B) with h0 | hpos
  · exact ⟨fun _ => 0, fun _ ⟨i, _⟩ => absurd i.isLt (by omega)⟩
  · have hmu : 0 < mu m := Nat.succ_pos _
    have hdenR : (0 : ℝ) < biasDen m B := by unfold biasDen; positivity
    refine exists_isSmallBias_map_of_exp_lt (ι := Fin (ellG m B)) (d := dG m B) (by positivity) ?_
    have hexp : ((1 : ℝ) / biasDen m B) ^ 2 * (dG m B : ℝ) / 2 = 4 * (mu m : ℝ) := by
      rw [dG_eq_of_ellG_pos hpos]; unfold initialRowWeightBound biasDen mu
      push_cast; field_simp; ring
    rw [Fintype.card_fin, hexp, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
    have hell_mu := ellG_le_mu m B
    have h8 : (2 : ℝ) * 2 ^ ellG m B ≤ (8 : ℝ) ^ mu m := by
      rw [← pow_succ', show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have he4 : (8 : ℝ) < Real.exp 4 := by
      linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) * (mu m : ℝ) = (mu m : ℝ) * 4 by ring, Real.exp_natCast_mul]
    exact h8.trans_lt (pow_lt_pow_left₀ he4 (by norm_num) (by omega))

private theorem exists_localMatrix_params {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    ∃ A : Fin (cG m B) → Fin (dG m B) → Bool,
      ∀ w : Fin (dG m B) → Bool, w ≠ 0 → (∀ i, A i ⬝ᵥ w = false) → hDist m B + 1 ≤ weight w := by
  suffices hball : #{w : Fin (dG m B) → Bool | w ≠ 0 ∧ weight w ≤ hDist m B} < 2 ^ cG m B by
    obtain ⟨A, hA⟩ := exists_forall_weight_le hball
    exact ⟨A, fun w hw0 hker => by_contra fun hlt => by
      obtain ⟨i, hi⟩ := hA w hw0 (by omega); exact Bool.false_ne_true ((hker i).symm.trans hi)⟩
  have hd_lt : dG m B < 2 ^ mu m :=
    (Nat.min_le_left _ _).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
  have hmu_h : mu m * hDist m B < cG m B := by
    have hc_ge : dG m B ≤ cG m B * (8 * B) := by
      rw [cG, ← Nat.ceilDiv_eq_add_pred_div]; exact Nat.le_ceilDiv_mul (by omega)
    have hle := Nat.mul_div_le (dG m B + 100 * B * mu m - 1) (100 * B * mu m)
    rw [← hDist_succ_eq hm hB] at hle; have := dG_pos hm hB
    have : B * (100 * (mu m * hDist m B)) + 100 * B * mu m =
        100 * B * mu m * (hDist m B + 1) := by ring
    have : cG m B * (8 * B) = B * (8 * cG m B) := by ring
    have := Nat.lt_of_mul_lt_mul_left (by omega : B * (100 * (mu m * hDist m B)) < B * (8 * cG m B))
    omega
  calc #{w : Fin (dG m B) → Bool | w ≠ 0 ∧ weight w ≤ hDist m B}
      ≤ #{w : Fin (dG m B) → Bool | weight w ≤ hDist m B} :=
        card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.2⟩
    _ ≤ (dG m B + 1) ^ hDist m B := card_filter_weight_le_le (dG m B) (hDist m B)
    _ ≤ (2 ^ mu m) ^ hDist m B := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ (mu m * hDist m B) := (Nat.pow_mul 2 (mu m) (hDist m B)).symm
    _ < 2 ^ cG m B := Nat.pow_lt_pow_right (by decide) hmu_h

/-- Deterministic Lemma 6.1 construction of the initial parity-check matrix `A^(0)` via
`findSmallBiasShifts`, `findLocalCheckMatrix`, and `buildShortenedTannerRows`. Returns `[]` in the
degenerate cases `m = 0` or `B = 0`. -/
def initialTestsRows (m B : ℕ) : List (List Bool) :=
  buildShortenedTannerRows m (ellG m B) (dG m B) (cG m B)
    (findSmallBiasShifts (ellG m B) (dG m B) 1 (biasDen m B))
    (findLocalCheckMatrix (cG m B) (dG m B) (hDist m B + 1))

/-- Unconditional correctness of `initialTestsRows` ([OpenAI2026ETH], 6.1) for `1 ≤ n, B` and
`m ≤ B * n`. -/
theorem initialTestsRows_spec {n m B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hmn : m ≤ B * n) :
    let rows := initialTestsRows m B
    rows.length ≤ 3 * n ∧
      (∀ row ∈ rows, row.length = m ∧ row.count true ≤ initialRowWeightBound B m) ∧
      ∀ z : Fin m → Bool, z ≠ 0 →
        (∀ row ∈ rows, ofList m row ⬝ᵥ z = false) → m ≤ greedyRowListLength B m * weight z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc0 : cG 0 B = 0 := by
      simp only [cG, dG, Nat.zero_min, zero_add]; exact Nat.div_eq_of_lt (by omega)
    have hnil : initialTestsRows 0 B = [] := List.eq_nil_of_length_eq_zero
      (by rw [initialTestsRows, length_buildShortenedTannerRows, hc0, mul_zero])
    simp [hnil]
  · have hd := dG_pos hm hB; have : NeZero (dG m B) := ⟨hd.ne'⟩
    have hden : 0 < biasDen m B := by unfold biasDen; positivity
    exact le_mul_weight_of_buildShortenedTannerRows_params hn hm hB hmn
      ((isSmallBias_findSmallBiasShifts (maxBiasNum := 1) hden
        (by simpa only [Nat.cast_one] using exists_shifts_params hB)).1)
      ((weight_le_of_findLocalCheckMatrix (exists_localMatrix_params hm hB)).1)

/-- Executable witness matching `Cslib.BitString.exists_initialTests` for `1 ≤ n, B` and
`m ≤ B * n`. -/
theorem map_ofList_initialTestsRows_spec {n m B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hmn : m ≤ B * n) :
    let rows := (initialTestsRows m B).map (ofList m)
    rows.length ≤ 3 * n ∧ (∀ r ∈ rows, weight r ≤ initialRowWeightBound B m) ∧
      ∀ z : Fin m → Bool, z ≠ 0 →
        (∀ r ∈ rows, r ⬝ᵥ z = false) → m ≤ greedyRowListLength B m * weight z := by
  obtain ⟨hlen, hrows, hdist⟩ := initialTestsRows_spec hn hB hmn
  refine ⟨by simpa only [List.length_map] using hlen, fun r hr => ?_,
    fun z hz0 hz => hdist z hz0 fun row hmem => hz _ (List.mem_map.mpr ⟨row, hmem, rfl⟩)⟩
  obtain ⟨row, hmem, rfl⟩ := List.mem_map.mp hr
  rw [← count_true_ofFn, ofFn_ofList (hrows row hmem).1]; exact (hrows row hmem).2

/-- Real division corollary `(m : ℝ) / greedyRowListLength B m ≤ weight z` for `1 ≤ n, B` and
`m ≤ B * n`. -/
theorem div_greedyRowListLength_le_weight_of_initialTestsRows {n m B : ℕ} (hn : 1 ≤ n)
    (hB : 1 ≤ B) (hmn : m ≤ B * n) {z : Fin m → Bool} (hz0 : z ≠ 0)
    (hz : ∀ row ∈ initialTestsRows m B, ofList m row ⬝ᵥ z = false) :
    (m : ℝ) / (greedyRowListLength B m : ℝ) ≤ (weight z : ℝ) := by
  have hP : (0 : ℝ) < greedyRowListLength B m := by unfold greedyRowListLength; positivity
  rw [div_le_iff₀ hP, mul_comm]
  obtain ⟨-, -, hdist⟩ := initialTestsRows_spec hn hB hmn
  exact_mod_cast hdist z hz0 hz

end Cslib.Complexity.InitialTestsSearch
