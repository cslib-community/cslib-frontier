/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.Tile
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Nat.Radix

/-!
# Native shared geometry, compact signed box tables, and callable lookup

Completes the shared native box-table pipeline: verifies callable valid-box lookup from
raw cube digits (`lookup`), combines shared geometry and tile filling (`exec_constructor`),
verifies initialized input adaptation (`exec_loadInput`, `exec_input`), and proves the
top-level admitted compiled-program witness (`runs_wide`, `bounded_reachable`).

## Main definitions

* `BoxTable.rawCubeDigit`: raw decimal/star digit encoding of a cube for lookup.
* `BoxTable.LookupParameters`: register invariant preserved by the lookup scan.

## Main results

* `BoxTable.exec_lookup`: actual valid-box lookup within `18 * L + 32` native instructions.
* `BoxTable.exec_constructor`: constructs shared geometry and one compact value table.
* `BoxTable.runs_wide`: original-input admission, actual initialized prefix, and charged halt,
  with the same final witness for computed ranks, values, and frame.
* `BoxTable.bounded_reachable`: every reachable initialized prefix has fitting native words.

## References

The finite boxes and recurrence are adapted from [AlmanWilliams2026, Section 4.2].
The shared directory and compact native representation are original alternatives to the
per-tile trie in the primary formal source at
[anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec4/Theorem30).
Both use the existing tensor terms and signed leaf-product sum, but the memory layout,
digit order, and charged costs differ. Shared setup and retained tile storage remain explicit;
no global all-tile amortization, wanted-query program, Corollary 26, or tuned 1.9992 bound
is claimed.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

section

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- A raw cube digit uses ten for a star and the existing native digit for a term. -/
@[expose] def cubeDigit {L : ℕ} (π : Cube L) (k : Fin L) : ℕ :=
  match π k with
  | .star => 10
  | .term lam => (DigitCodes.termDigits.symm lam).val

/-- Extend the real cube digits by zero outside its finite input span. -/
@[expose] def rawCubeDigit {L : ℕ} (π : Cube L) (k : ℕ) : ℕ :=
  if h : k < L then cubeDigit π ⟨k, h⟩ else 0

/-- The completion code accumulated in the first `k` native lookup iterations. -/
@[expose] def lookupCompletion (raw : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => lookupCompletion raw k + (if raw k = 10 then 9 else raw k) * 10 ^ k

/-- Every actual cube symbol fits the eleven-symbol input alphabet. -/
theorem cubeDigit_le_ten {L : ℕ} (π : Cube L) (k : Fin L) : cubeDigit π k ≤ 10 := by
  cases h : π k with
  | star => simp [cubeDigit, h]
  | term lam => simpa only [cubeDigit, h] using (DigitCodes.termDigits.symm lam).isLt.le

@[simp] theorem rawCubeDigit_fin {L : ℕ} (π : Cube L) (k : Fin L) :
    rawCubeDigit π k.val = cubeDigit π k := by simp [rawCubeDigit, k.isLt]

/-- The zero extension obeys the same digit bound at every natural index. -/
theorem rawCubeDigit_le_ten {L : ℕ} (π : Cube L) (k : ℕ) : rawCubeDigit π k ≤ 10 := by
  by_cases h : k < L
  · simpa only [rawCubeDigit, dite_eq_left h] using cubeDigit_le_ten π ⟨k, h⟩
  · simp [rawCubeDigit, h]

/-- Ten denotes precisely a star. -/
@[simp] theorem cubeDigit_eq_ten_iff {L : ℕ} (π : Cube L) (k : Fin L) :
    cubeDigit π k = 10 ↔ π k = .star := by
  cases h : π k with
  | star => simp [cubeDigit, h]
  | term lam =>
    have hlt := (DigitCodes.termDigits.symm lam).isLt
    simp [cubeDigit, h, Nat.ne_of_lt hlt]

/-- Nine denotes precisely a fixed P0 term. -/
@[simp] theorem cubeDigit_eq_nine_iff {L : ℕ} (π : Cube L) (k : Fin L) :
    cubeDigit π k = 9 ↔ π k = .term .P0 := by
  cases h : π k with
  | star => simp [cubeDigit, h]
  | term lam =>
    simp only [cubeDigit, h, CubeSymbol.term.injEq]
    refine ⟨fun hh => ?_, fun hh => by simp [hh, DigitCodes.termDigits]⟩
    calc
      lam = DigitCodes.termDigits (DigitCodes.termDigits.symm lam) :=
        (DigitCodes.termDigits.apply_symm_apply lam).symm
      _ = DigitCodes.termDigits 9 := congrArg DigitCodes.termDigits (Fin.ext hh)
      _ = .P0 := by decide

/-- Native prefix completion is the ordinary little-endian weighted digit sum. -/
theorem lookupCompletion_eq_sum (raw : ℕ → ℕ) (k : ℕ) :
    lookupCompletion raw k =
      ∑ i ∈ range k, (if raw i = 10 then 9 else raw i) * 10 ^ i := by
  induction k with
  | zero => simp [lookupCompletion]
  | succ k ih => rw [lookupCompletion, sum_range_succ, ih]

/-- Every completed prefix is a genuine decimal code, including empty input. -/
theorem lookupCompletion_lt {raw : ℕ → ℕ} {k : ℕ} (hraw : ∀ i < k, raw i ≤ 10) :
    lookupCompletion raw k < 10 ^ k := by
  induction k with
  | zero => simp [lookupCompletion]
  | succ k ih =>
    have hk := ih fun i hi => hraw i (by omega)
    have hd : (if raw k = 10 then 9 else raw k) ≤ 9 := by
      split <;> have := hraw k (by omega) <;> omega
    calc
      lookupCompletion raw (k + 1) <
          10 ^ k + (if raw k = 10 then 9 else raw k) * 10 ^ k :=
        Nat.add_lt_add_right hk _
      _ ≤ 10 ^ k + 9 * 10 ^ k := Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _
      _ = 10 ^ (k + 1) := by rw [pow_succ]; omega

/-- Actual completion of all input digits is exactly the encoder's existing leaf index. -/
theorem lookupCompletion_rawCubeDigit {L : ℕ} (π : Cube L) :
    lookupCompletion (rawCubeDigit π) L = (Encoding.leafIndex π.starsToP0).val := by
  rw [lookupCompletion_eq_sum, ← Fin.sum_univ_eq_sum_range, Encoding.leafIndex,
    finFunctionFinEquiv_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [rawCubeDigit_fin]
  cases h : π k with
  | star => simp [cubeDigit, Cube.starsToP0, h, DigitCodes.termDigits]
  | term lam => simp [cubeDigit, Cube.starsToP0, h, (DigitCodes.termDigits.symm lam).isLt.ne]

private theorem count_rawCubeDigit {L : ℕ} (π : Cube L) (p : ℕ → Prop) [DecidablePred p] :
    Nat.count (fun i => p (rawCubeDigit π i)) L =
      (univ.filter fun k : Fin L => p (cubeDigit π k)).card := by
  rw [Nat.count_eq_card_filter_range, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    filter_map, card_map]
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply, Fin.valEmbedding_apply,
    rawCubeDigit_fin]

/-- The native star counter reads the actual finite cube's star count. -/
theorem count_rawCubeDigit_stars {L : ℕ} (π : Cube L) :
    Nat.count (fun i => rawCubeDigit π i = 10) L = π.starLevels.card := by
  rw [count_rawCubeDigit π (· = 10)]
  congr 1
  ext k
  simp

/-- The native population counter reads fixed P0 terms plus stars completed with P0. -/
theorem count_rawCubeDigit_population {L : ℕ} (π : Cube L) :
    Nat.count (fun i => rawCubeDigit π i = 9 ∨ rawCubeDigit π i = 10) L =
      π.starLevels.card + π.P0Levels.card := by
  have hf : (univ.filter fun k : Fin L => cubeDigit π k = 9 ∨ cubeDigit π k = 10) =
      π.starLevels ∪ π.P0Levels := by
    ext k
    simp [or_comm]
  rw [count_rawCubeDigit π (fun d => d = 9 ∨ d = 10), hf,
    card_union_of_disjoint π.disjoint_starLevels_P0Levels]

/-- Completing stars preserves the population counted by the native lookup scan. -/
theorem population_lookupCompletion {L : ℕ} (π : Cube L) :
    population (lookupCompletion (rawCubeDigit π) L) L =
      π.starLevels.card + π.P0Levels.card := by
  rw [lookupCompletion_rawCubeDigit]
  simpa only [leafAt_leafIndex, card_P0Levels_starsToP0] using
    population_eq_card_P0Levels (Encoding.leafIndex π.starsToP0)

/-- A canonical box never has a fixed P0 before a later starred coordinate. -/
theorem no_fixed_before_star {L m t : ℕ} {π : Cube L} (hπ : IsBox m t π)
    (k : Fin L) (hk : π k = .star) :
    ¬ ∃ i : Fin L, i < k ∧ cubeDigit π i = 9 := by
  rintro ⟨i, hik, hi⟩
  exact lt_asymm hik (hπ.2 k (Cube.mem_starLevels.mpr hk) i
    (Cube.mem_P0Levels.mpr ((cubeDigit_eq_nine_iff π i).mp hi)))

/-- Natural-index form of the order invariant consumed by the native lookup scan. -/
theorem rawCubeDigit_no_fixed_before_star {L m t : ℕ} {π : Cube L} (hπ : IsBox m t π)
    {k : ℕ} (hk : k < L) (hs : rawCubeDigit π k = 10) :
    ¬ ∃ i < k, rawCubeDigit π i = 9 := by
  rintro ⟨i, hik, hi⟩
  exact no_fixed_before_star hπ ⟨k, hk⟩
    ((cubeDigit_eq_ten_iff π _).mp (by simpa only [rawCubeDigit, dite_eq_left hk] using hs))
    ⟨⟨i, hik.trans hk⟩, hik, by simpa only [rawCubeDigit, dite_eq_left (hik.trans hk)] using hi⟩

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Registers modified by the actual lookup digit scan. -/
@[expose] def LookupLocal (i : Fin registers) : Prop :=
  i = Reg.address ∨ i = Reg.digit ∨ i = Reg.invalid ∨ i = Reg.fixedSeen ∨
    i = Reg.stars ∨ i = Reg.population ∨ i = Reg.temporary ∨ i = Reg.completion ∨
    i = Reg.power ∨ i = Reg.level

instance (i : Fin registers) : Decidable (LookupLocal i) :=
  inferInstanceAs (Decidable (i = Reg.address ∨ i = Reg.digit ∨ i = Reg.invalid ∨
    i = Reg.fixedSeen ∨ i = Reg.stars ∨ i = Reg.population ∨ i = Reg.temporary ∨
    i = Reg.completion ∨ i = Reg.power ∨ i = Reg.level))

/-- The real scan preserves a valid prefix and charges both failed branch instructions. -/
theorem exec_lookupDigit {w L k C d s f c v : ℕ} (x : Data registers)
    (hk : k < L) (hd : d ≤ 10) (hs : s ≤ k) (hf : f ≤ k)
    (hc : c < 10 ^ k) (_hv : v ≤ 1) (horder : d = 10 → v = 0)
    (hC : x.regs Reg.cube = C) (hread : x.mem (C + k) = d)
    (hlevel : x.regs Reg.level = k) (hstars : x.regs Reg.stars = s)
    (hpop : x.regs Reg.population = f) (hcode : x.regs Reg.completion = c)
    (hseen : x.regs Reg.fixedSeen = v) (hinvalid : x.regs Reg.invalid = 0)
    (hpow : x.regs Reg.power = 10 ^ k) (h0 : x.regs Reg.nil = 0)
    (h1 : x.regs Reg.one = 1) (h9 : x.regs Reg.nine = 9)
    (h10 : x.regs Reg.ten = 10)
    (hfit : Fits w (C + 10 ^ L + L + 20)) :
    ∃ y, ExecWithin w lookupDigit x y 16 ∧ y.mem = x.mem ∧
      y.regs Reg.level = k + 1 ∧ y.regs Reg.power = 10 ^ (k + 1) ∧
      y.regs Reg.completion = c + (if d = 10 then 9 else d) * 10 ^ k ∧
      y.regs Reg.stars = s + (if d = 10 then 1 else 0) ∧
      y.regs Reg.population = f + (if d = 9 ∨ d = 10 then 1 else 0) ∧
      y.regs Reg.fixedSeen = (if d = 9 then 1 else v) ∧ y.regs Reg.invalid = 0 ∧
      (∀ i, ¬LookupLocal i → y.regs i = x.regs i) := by
  have hpowle : 10 ^ (k + 1) ≤ 10 ^ L :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hk)
  have hpow10 : 10 ^ k * 10 = 10 ^ (k + 1) := (pow_succ 10 k).symm
  suffices ∃ y, ExecWithin w lookupDigit x y 16 ∧ y.mem = x.mem ∧
      y.regs Reg.level = k + 1 ∧ y.regs Reg.power = 10 ^ (k + 1) ∧
      y.regs Reg.completion = c + (if d = 10 then 9 else d) * 10 ^ k ∧
      y.regs Reg.stars = s + (if d = 10 then 1 else 0) ∧
      y.regs Reg.population = f + (if d = 9 ∨ d = 10 then 1 else 0) ∧
      y.regs Reg.fixedSeen = (if d = 9 then 1 else v) ∧ y.regs Reg.invalid = 0 by
    obtain ⟨y, he, hm, hl, hp, hcomp, hst, hpop', hfx, hinv⟩ := this
    exact ⟨y, he, hm, hl, hp, hcomp, hst, hpop', hfx, hinv,
      fun i hi => he.regs_eq (by unfold LookupLocal at hi; decide +revert)⟩
  unfold lookupDigit
  rcases Nat.eq_or_lt_of_le hd with rfl | hdlt
  · have hv0 : v = 0 := horder rfl
    wram_exec [*]
    wram_simp [hpow10, hv0, or_true, *]
  · have hdm : d * 10 ^ k ≤ 9 * 10 ^ k := Nat.mul_le_mul_right _ (by omega)
    have hd10 : d ≠ 10 := by omega
    wram_exec [*]
    · wram_simp [hpow10, hc, true_or, *]
    · wram_simp [hpow10, hd10, hc, or_self, *]

/-- Persistent actual register contents used by a raw cube lookup scan. -/
structure LookupParameters (L C : ℕ) (x : Data registers) : Prop where
  /-- Original depth. -/
  levels : x.regs Reg.levels = L
  /-- Real input cube pointer. -/
  cube : x.regs Reg.cube = C
  /-- Constant zero. -/
  nil : x.regs Reg.nil = 0
  /-- Constant one. -/
  one : x.regs Reg.one = 1
  /-- Constant P0 digit. -/
  nine : x.regs Reg.nine = 9
  /-- Constant radix and star digit. -/
  ten : x.regs Reg.ten = 10

/-- The native loop computes every final lookup scalar from the actual cube words. -/
theorem exec_lookupLoop {w L m t C : ℕ} (x : Data registers) (π : Cube L)
    (hπ : IsBox m t π) (hx : LookupParameters L C x)
    (hread : ∀ i < L, x.mem (C + i) = rawCubeDigit π i)
    (hlevel : x.regs Reg.level = 0) (hpow : x.regs Reg.power = 1)
    (hcode : x.regs Reg.completion = 0) (hstars : x.regs Reg.stars = 0)
    (hpop : x.regs Reg.population = 0) (hseen : x.regs Reg.fixedSeen = 0)
    (hinvalid : x.regs Reg.invalid = 0)
    (hfit : Fits w (C + 10 ^ L + L + 20)) :
    ∃ y, ExecWithin w (.loop (.lt Reg.level Reg.levels) lookupDigit) x y (18 * L + 2) ∧
      y.mem = x.mem ∧ LookupParameters L C y ∧ y.regs Reg.level = L ∧
      y.regs Reg.power = 10 ^ L ∧
      y.regs Reg.completion = (Encoding.leafIndex π.starsToP0).val ∧
      y.regs Reg.stars = π.starLevels.card ∧
      y.regs Reg.population = π.starLevels.card + π.P0Levels.card ∧
      y.regs Reg.invalid = 0 ∧
      (∀ i, ¬LookupLocal i → y.regs i = x.regs i) := by
  let raw := rawCubeDigit π
  let P (j : ℕ) (y : Data registers) : Prop :=
    y.mem = x.mem ∧ y.regs Reg.power = 10 ^ j ∧
      y.regs Reg.completion = lookupCompletion raw j ∧
      y.regs Reg.stars = Nat.count (fun i => raw i = 10) j ∧
      y.regs Reg.population = Nat.count (fun i => raw i = 9 ∨ raw i = 10) j ∧
      y.regs Reg.fixedSeen = (if Nat.count (fun i => raw i = 9) j = 0 then 0 else 1) ∧
      y.regs Reg.invalid = 0
  wram_loop_count P limit L cost 16 [hlevel, hx.levels]
  · refine ⟨by simp [hpow], by simp [hcode, lookupCompletion], by simp [hstars],
      by simp [hpop], by simp [hseen], hinvalid⟩
  · intro k hk v m' hkl ⟨hm, hpower, hc, hs, hf, hv, hinv⟩
    wram_call (exec_lookupDigit (v := if Nat.count (fun i => raw i = 9) k = 0 then 0 else 1)
      _ hk (rawCubeDigit_le_ten π _) (Nat.count_le _)
      (Nat.count_le _) (lookupCompletion_lt fun i _ => rawCubeDigit_le_ten π i)
      (by split <;> omega)
      (fun hstar => ite_eq_left (Nat.count_of_forall_not fun i hi hh =>
        rawCubeDigit_no_fixed_before_star hπ hk hstar ⟨i, hi, hh⟩))
      _ _ _ _ _ _ _ _ _ _ _ _ _ hfit)
      [hx.cube, hm, hread _ hk, hkl, hs, hf, hc, hv, hinv, hpower, hx.nil, hx.one, hx.nine, hx.ten]
      with z ⟨hzm, hzl, hzp, hzc, hzs, hzf, hzv, hzi, -⟩
    refine ⟨le_rfl, hzl, hzm.trans (by wram_simp [hm]), hzp,
      by simpa only [lookupCompletion] using hzc, by simpa only [Nat.count_succ] using hzs,
      by simpa only [Nat.count_succ] using hzf, ?_, hzi⟩
    rw [hzv, Nat.count_succ]
    by_cases hd : raw k = 9 <;> simp [raw, hd]
  · rintro v m' hdone ⟨hm, hpower, hc, hs, hf, -, hinv⟩
    refine ⟨by omega, hm, ⟨by wram_simp [hx.levels], by wram_simp [hx.cube],
      by wram_simp [hx.nil], by wram_simp [hx.one], by wram_simp [hx.nine],
      by wram_simp [hx.ten]⟩, hdone, hpower,
      by simpa only [raw, lookupCompletion_rawCubeDigit] using hc,
      by simpa only [raw, count_rawCubeDigit_stars] using hs,
      by simpa only [raw, count_rawCubeDigit_population] using hf, hinv,
      fun i hi => Data.havoc_regs_of_preserves (by decide +kernel +revert) _ _ _⟩

/-- The complete scalar workspace modified by native lookup, including returned fields. -/
@[expose] def LookupWholeLocal (i : Fin registers) : Prop :=
  LookupLocal i ∨ i = Reg.nil ∨ i = Reg.one ∨ i = Reg.ten ∨ i = Reg.nine ∨
    i = Reg.three ∨ i = Reg.found ∨ i = Reg.answer ∨ i = Reg.childSlot ∨ i = Reg.childRank

instance (i : Fin registers) : Decidable (LookupWholeLocal i) :=
  inferInstanceAs (Decidable (LookupLocal i ∨ i = Reg.nil ∨ i = Reg.one ∨ i = Reg.ten ∨
    i = Reg.nine ∨ i = Reg.three ∨ i = Reg.found ∨ i = Reg.answer ∨
    i = Reg.childSlot ∨ i = Reg.childRank))

/-- Read the genuine signed word at a valid box's computed compact rank. -/
theorem exec_lookup {w L m t C D V : ℕ} (x : Data registers) (π : Cube L)
    (a b : Leaf L → ℤ) (hπ : IsBox m t π)
    (hL : x.regs Reg.levels = L) (hH : x.regs Reg.height = m - t)
    (hT : x.regs Reg.span = 10 ^ L) (hC : x.regs Reg.cube = C)
    (hD : x.regs Reg.directory = D) (hV : x.regs Reg.values = V)
    (hread : ∀ i < L, x.mem (C + i) = rawCubeDigit π i)
    (hdir : ∀ s < (m - t + 1) * 10 ^ L, x.mem (D + s) = directoryWord L (m - t) s)
    (hvalues : ∀ s < (m - t + 1) * 10 ^ L, Eligible L (m - t) s →
      x.mem (V + Nat.count (Eligible L (m - t)) s) = Signed.encode (slotValue a b s))
    (hfit : Fits w (C + D + V + (m - t + 1) * 10 ^ L + 10 ^ L + L + 30)) :
    ∃ y, ExecWithin w lookup x y (18 * L + 32) ∧ y.mem = x.mem ∧
      y.regs Reg.found = 1 ∧
      y.regs Reg.answer = Signed.encode (boxValue a b π.starLevels.card π) ∧
      (∀ i, ¬LookupWholeLocal i → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin w lookup x y (18 * L + 32) ∧ y.mem = x.mem ∧
      y.regs Reg.found = 1 ∧
      y.regs Reg.answer = Signed.encode (boxValue a b π.starLevels.card π) by
    obtain ⟨y, he, hm, hf, ha'⟩ := this
    exact ⟨y, he, hm, hf, ha',
      fun i hi => he.regs_eq (by unfold LookupWholeLocal LookupLocal at hi; decide +revert)⟩
  let s := cubeSlot π
  let r := Nat.count (Eligible L (m - t)) s
  have hs : s < (m - t + 1) * 10 ^ L := cubeSlot_lt hπ
  have hv : Eligible L (m - t) s := eligible_cubeSlot hπ
  have hr : r ≤ s := Nat.count_le _
  have hslot : π.starLevels.card * 10 ^ L + (Encoding.leafIndex π.starsToP0).val = s := rfl
  have hnH := hπ.1
  unfold lookup lookupSetup constants lookupFinish
  wram_exec [*]
  wram_call (exec_lookupLoop (C := C) _ π hπ (by constructor <;> wram_simp [*])
    (by simpa only [Data.set_mem] using hread)
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp) (by wram_simp) (by wram_simp) (hfit.of_le (by omega)))
    with z ⟨hzm, hzp, _, _, hzc, hzs, hzf, hzi, hframez⟩
  have hmem : z.mem = x.mem := by simpa only [Data.set_mem] using hzm
  have zH : z.regs Reg.height = m - t := by regs_frame
  have zT : z.regs Reg.span = 10 ^ L := by regs_frame
  have zD : z.regs Reg.directory = D := by regs_frame
  have zV : z.regs Reg.values = V := by regs_frame
  have hz0 : z.regs Reg.nil = 0 := hzp.nil
  have hz1 : z.regs Reg.one = 1 := hzp.one
  have hdw : directoryWord L (m - t) s = r + 1 := by
    rw [directoryWord, ite_eq_left hv]
  have hvalue : x.mem (V + r) = Signed.encode (slotValue a b s) := hvalues s hs hv
  wram_exec [*]
  refine ⟨by simpa only [Data.set_mem] using hmem, by wram_simp, ?_⟩
  have hval : slotValue a b s = boxValue a b π.starLevels.card π := by
    have hstars : recordStars L s = π.starLevels.card := by
      dsimp only [s, cubeSlot]; rw [recordStars_slot]
    rw [slotValue, hstars, slotCube_cubeSlot hπ]
  wram_simp [hval]

/-- Complete actual caller construction, with no assumed catalogue or table geometry. -/
theorem exec_constructor {w L m t D AA BB A B : ℕ} (x : Data registers)
    (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hL : x.regs Reg.levels = L) (hm : x.regs Reg.inner = m)
    (ht : x.regs Reg.threshold = t) (hD : x.regs Reg.directory = D)
    (hAA : x.regs Reg.arrayA = AA) (hBB : x.regs Reg.arrayB = BB)
    (hAD : AA + 10 ^ L ≤ D) (hBD : BB + 10 ^ L ≤ D)
    (hleft : ∀ c : Fin (10 ^ L), x.mem (AA + c.val) = Signed.encode (a (leafAt c)))
    (hright : ∀ c : Fin (10 ^ L), x.mem (BB + c.val) = Signed.encode (b (leafAt c)))
    (haddr : Fits (w + 2) (100 * (D + AA + BB + L + m + t +
      (m - t + 1) * 10 ^ L + 10)))
    (hmag : GenericRAM.Signed.Fits w (A + B + 10 ^ L * (A * B) : ℕ)) :
    ∃ y, ExecWithin (w + 2) (.seq geometry tile) x y
        (geometryTime L m t + 328 * (boxes L m t).card + 8) ∧
      y.regs Reg.levels = L ∧ y.regs Reg.inner = m ∧ y.regs Reg.threshold = t ∧
      y.regs Reg.height = m - t ∧ y.regs Reg.span = 10 ^ L ∧
      y.regs Reg.directory = D ∧
      y.regs Reg.records = D + (m - t + 1) * 10 ^ L ∧
      y.regs Reg.values = D + (m - t + 1) * 10 ^ L + 3 * (boxes L m t).card ∧
      y.regs Reg.count = (boxes L m t).card ∧
      y.regs Reg.arrayA = AA ∧ y.regs Reg.arrayB = BB ∧
      (∀ s < (m - t + 1) * 10 ^ L,
        y.mem (D + s) = directoryWord L (m - t) s) ∧
      (∀ s < (m - t + 1) * 10 ^ L, Eligible L (m - t) s →
        y.mem (D + (m - t + 1) * 10 ^ L + 3 * (boxes L m t).card +
          Nat.count (Eligible L (m - t)) s) = Signed.encode (slotValue a b s)) ∧
      (∀ q, ¬(D ≤ q ∧ q < D + (m - t + 1) * 10 ^ L + 4 * (boxes L m t).card) →
        y.mem q = x.mem q) := by
  let S := (m - t + 1) * 10 ^ L
  let K := (boxes L m t).card
  let V := D + S + 3 * K
  have hK : K = Nat.count (Eligible L (m - t)) S :=
    (count_eligible_eq_card_boxes L m t).symm
  have hKS : K ≤ S := hK ▸ Nat.count_le _
  have hTS : 10 ^ L ≤ S := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨v, hv, vp, vK, vV, vcat⟩ := exec_geometry x hL hm ht hD
    (haddr.of_le (by dsimp only [S] at hTS; omega))
  have vA : v.regs Reg.arrayA = AA := by regs_frame
  have vB : v.regs Reg.arrayB = BB := by regs_frame
  have vV' : v.regs Reg.values = V := vV
  have vleft (c : Fin (10 ^ L)) : v.mem (AA + c.val) = Signed.encode (a (leafAt c)) :=
    (vcat.frame _ (by have := c.isLt; omega) (by have := c.isLt; omega)).trans (hleft c)
  have vright (c : Fin (10 ^ L)) : v.mem (BB + c.val) = Signed.encode (b (leafAt c)) :=
    (vcat.frame _ (by have := c.isLt; omega) (by have := c.isLt; omega)).trans (hright c)
  obtain ⟨y, hy, yvalues, yframe, yregs⟩ := exec_tile v a b ha hb vp vV' vA vB
    (vK.trans hK) vcat (Nat.le_refl _) (by rw [← hK])
    (by dsimp only [V]; omega) (by dsimp only [V]; omega) vleft vright
    (haddr.of_le (by dsimp only [S, K] at hKS hTS; dsimp only [V, S, K]; omega)) hmag
  have he : ExecWithin (w + 2) (.seq geometry tile) x y
      (geometryTime L m t + 328 * K + 8) :=
    (hv.seq hy).mono (by dsimp only [geometryTime]; rw [← hK]; omega)
  refine ⟨y, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s hs => ?_, yvalues,
    fun q hq => ?_⟩
  iterate 11 regs_frame
  · rw [yframe _ (by dsimp only [V, S]; omega)]; exact vcat.directory s hs
  · change ¬(D ≤ q ∧ q < D + S + 4 * K) at hq
    rw [yframe _ (by rw [← hK]; dsimp only [V]; omega)]
    rw [vcat.frame _ (by change ¬(D ≤ q ∧ q < D + S); omega)
      (by rw [← hK]; change ¬(D + S ≤ q ∧ q < D + S + 3 * K); omega)]

/-- Actual scalar header loads with unchanged memory. -/
theorem exec_inputHeaders {w L m t : ℕ} (x : Data registers)
    (hL : x.mem 1 = L) (hm : x.mem 2 = m) (ht : x.mem 3 = t)
    (hfit : Fits w 3) :
    ∃ y, ExecWithin w inputHeaders x y 6 ∧ y.regs Reg.levels = L ∧
      y.regs Reg.inner = m ∧ y.regs Reg.threshold = t ∧ y.mem = x.mem := by
  wram_exec * [inputHeaders]
  wram_simp

/-- Complete native initialization from the three actual input header words. -/
theorem exec_loadInput {w L m t : ℕ} (x : Data registers)
    (hL : x.mem 1 = L) (hm : x.mem 2 = m) (ht : x.mem 3 = t)
    (hfit : Fits w (2 * 10 ^ L + L + 12)) :
    ∃ y, ExecWithin w loadInput x y (4 * L + 19) ∧
      y.regs Reg.levels = L ∧ y.regs Reg.inner = m ∧ y.regs Reg.threshold = t ∧
      y.regs Reg.arrayA = 4 ∧ y.regs Reg.arrayB = 4 + 10 ^ L ∧
      y.regs Reg.directory = directoryBase L ∧ y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold loadInput inputPointers
  wram_call (exec_inputHeaders x hL hm ht (by fits)) with a ⟨aL, am, ath, haμ⟩
  wram_call (exec_constants a (by fits)) with b ⟨_, _, b10, _, _, hbμ, bf⟩
  wram_call (exec_span b (by regs_frame) b10 (by fits)) with c ⟨cT, _, hcμ, cf⟩
  wram_exec *
  refine ⟨by regs_frame, by regs_frame, by regs_frame,
    by wram_simp, by wram_simp, ?_, by wram_simp; exact hcμ.trans (hbμ.trans haμ)⟩
  wram_simp [directoryBase]
  omega

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

attribute [local wram_arith] directoryBase addressBound valueBase recordBase memoryEnd

/-- Actual initialized construction, with all geometry and value work discharged. -/
theorem exec_input {w L m t A B : ℕ} (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (haddr : Fits (w + 2) (addressBound L m t))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    InputFits (w + 2) (input L m t a b) ∧
    ∃ y, ExecWithin (w + 2) program (State.init (input L m t a b)).data y
        (timeBound L m t - 1) ∧ y.Bounded (w + 2) ∧
      y.regs Reg.levels = L ∧ y.regs Reg.height = m - t ∧
      y.regs Reg.span = 10 ^ L ∧ y.regs Reg.directory = directoryBase L ∧
      y.regs Reg.values = valueBase L m t ∧
      y.regs Reg.count = (boxes L m t).card ∧
      (∀ s < (m - t + 1) * 10 ^ L,
        y.mem (directoryBase L + s) = directoryWord L (m - t) s) ∧
      (∀ s < (m - t + 1) * 10 ^ L, Eligible L (m - t) s →
        y.mem (valueBase L m t + Nat.count (Eligible L (m - t)) s) =
          Signed.encode (slotValue (fun τ => a (Encoding.leafIndex τ))
            (fun τ => b (Encoding.leafIndex τ)) s)) ∧
      (∀ q, ¬(directoryBase L ≤ q ∧ q < memoryEnd L m t) →
        y.mem q = (State.init (input L m t a b) : State registers).data.mem q) := by
  have hi := input_fits a b ha hb haddr hmag
  let x : Data registers := (State.init (input L m t a b)).data
  let S := (m - t + 1) * 10 ^ L
  let K := (boxes L m t).card
  have hK : K = Nat.count (Eligible L (m - t)) S :=
    (count_eligible_eq_card_boxes L m t).symm
  have hKS : K ≤ S := hK ▸ Nat.count_le _
  have hT : 10 ^ L ≤ S := Nat.le_mul_of_pos_left _ (by omega)
  have hA : 4 + 10 ^ L ≤ directoryBase L := by wram_omega
  have hB : 4 + 10 ^ L + 10 ^ L = directoryBase L := by wram_omega
  obtain ⟨xL, xm, xt, xA, xB⟩ := input_readback L m t a b
  obtain ⟨u, hu, uL, um, ut, uA, uB, uD, uμ⟩ := exec_loadInput (L := L) (m := m) (t := t) x xL xm xt
    (haddr.of_le (by wram_omega))
  obtain ⟨v, hv, vp, vK, vV, vcat⟩ := exec_geometry
    (L := L) (m := m) (t := t) (D := directoryBase L) u uL um ut uD
    (haddr.of_le (by wram_omega))
  have vA : v.regs Reg.arrayA = 4 := by regs_frame
  have vB : v.regs Reg.arrayB = 4 + 10 ^ L := by regs_frame
  have vV' : v.regs Reg.values = valueBase L m t := vV
  have vleft (i : Fin (10 ^ L)) : v.mem (4 + i.val) = Signed.encode (a i) := by
    rw [vcat.frame _ (by have := i.isLt; omega) (by wram_omega [i.isLt]), uμ]
    exact xA i
  have vright (i : Fin (10 ^ L)) : v.mem (4 + 10 ^ L + i.val) = Signed.encode (b i) := by
    rw [vcat.frame _ (by have := i.isLt; omega) (by wram_omega [i.isLt]), uμ]
    exact xB i
  obtain ⟨y, hy, yvalues, yframe, yregs⟩ := exec_tile v
    (fun τ => a (Encoding.leafIndex τ)) (fun τ => b (Encoding.leafIndex τ))
    (fun τ => ha _) (fun τ => hb _) vp vV' vA vB (vK.trans hK)
    vcat (Nat.le_refl _) (by rw [← hK]; exact Nat.le_refl _)
    (by wram_omega) (by wram_omega)
    (fun i => by simpa only [leafIndex_leafAt] using vleft i)
    (fun i => by simpa only [leafIndex_leafAt] using vright i)
    (haddr.of_le (by wram_omega)) hmag
  have he : ExecWithin (w + 2) program x y (timeBound L m t - 1) := (hu.seq (hv.seq hy)).mono
    (by simp only [timeBound, geometryTime, tileTime, count_eligible_eq_card_boxes]; omega)
  refine ⟨hi, y, he, he.bounded (Data.Bounded.init hi), by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    fun s hs => (yframe _ (by wram_omega)).trans (vcat.directory s hs),
    yvalues, fun q hq => ?_⟩
  rw [yframe _ (by rw [← hK]; wram_omega),
    vcat.frame _ (by wram_omega) (by rw [← hK]; wram_omega), uμ]

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- The standard compiler gives a real initialized prefix and charged halt with the same data. -/
theorem runs_wide {W L m t A B : ℕ} (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (hW : admissionWidth L m t A B ≤ W) :
    InputFits W (input L m t a b) ∧
    ∃ y n, n + 1 ≤ timeBound L m t ∧
      Runs W (program.program Reg.values) (State.init (input L m t a b))
        ⟨program.size, y⟩ n ∧
      Executes W (program.program Reg.values) (State.init (input L m t a b))
        (valueBase L m t) (n + 1) ∧ y.Bounded W ∧
      y.regs Reg.levels = L ∧ y.regs Reg.height = m - t ∧
      y.regs Reg.span = 10 ^ L ∧ y.regs Reg.directory = directoryBase L ∧
      y.regs Reg.values = valueBase L m t ∧
      y.regs Reg.count = (boxes L m t).card ∧
      (∀ s < (m - t + 1) * 10 ^ L,
        y.mem (directoryBase L + s) = directoryWord L (m - t) s) ∧
      (∀ s < (m - t + 1) * 10 ^ L, Eligible L (m - t) s →
        y.mem (valueBase L m t + Nat.count (Eligible L (m - t)) s) =
          Signed.encode (slotValue (fun τ => a (Encoding.leafIndex τ))
            (fun τ => b (Encoding.leafIndex τ)) s)) ∧
      (∀ q, ¬(directoryBase L ≤ q ∧ q < memoryEnd L m t) →
        y.mem q = (State.init (input L m t a b) : State registers).data.mem q) := by
  obtain ⟨hw, haddr, hmag⟩ := admission_bounds hW
  have hwidth : W - 2 + 2 = W := by unfold admissionWidth at hW; omega
  obtain ⟨hi, y, ⟨n, hn, he⟩, hy, hL, hH, hT, hD, hV, hK, hd, hv, hf⟩ :=
    exec_input a b ha hb (by simpa only [hwidth] using haddr) hmag
  refine ⟨by simpa only [hwidth] using hi, y, n, ?_, ?_, ?_,
    by simpa only [hwidth] using hy, hL, hH, hT, hD, hV, hK, hd, hv, hf⟩
  · have ht : 0 < timeBound L m t := by unfold timeBound; omega
    omega
  · simpa only [hwidth, Nat.zero_add, State.init] using he.runs (pc := 0)
      (p := program.program Reg.values) (Program.Contains.self _).append_left
  · simpa only [hwidth, hV, State.init] using he.executes Reg.values

/-- Every reachable initialized prefix has fitting native words under the same admission. -/
theorem bounded_reachable {W L m t A B n : ℕ} (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (hW : admissionWidth L m t A B ≤ W) {y : State registers}
    (hy : Runs W (program.program Reg.values) (State.init (input L m t a b)) y n) :
    y.data.Bounded W := by
  have hi := (runs_wide a b ha hb hW).1
  exact hy.bounded_init hi

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
