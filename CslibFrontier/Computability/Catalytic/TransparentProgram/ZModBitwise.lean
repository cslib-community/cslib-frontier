/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.TransparentProgram.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Bitwise `ZMod (2 ^ m)` Arithmetic, Ripple-Carry/Borrow, and Streaming Extraction

Prime-free bitwise `ZMod (2 ^ m)` arithmetic supporting catalytic bit-tape simulation without
requiring prime moduli:

* `Cslib.Catalytic.ofBits`, `Cslib.Catalytic.toBits`: LSB-first bijection between `Fin m → Bool`
  and `ZMod (2 ^ m)` (`ofBits_toBits`, `ofBits_injective`, `toBits_ofBits`).
* `Cslib.Catalytic.rippleBit`, `Cslib.Catalytic.rippleAddBit`, `Cslib.Catalytic.rippleSubBit`,
  `Cslib.Catalytic.addMulBits`: single-bit-flip ripple-carry/borrow increment/decrement and
  schoolbook multiply-accumulate (`ofBits_rippleAddBit`, `ofBits_rippleSubBit`,
  `ofBits_addMulBits`).
* `Cslib.Catalytic.zmod_ne_zero_iff_exists_testBit_add_ne`, `Cslib.Catalytic.extractCarry`,
  `Cslib.Catalytic.extractBit`, `Cslib.Catalytic.extractBit_zmod_add`: 1-clean-bit zero test and
  1-clean-carry-bit streaming LSB-to-MSB extractor.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

/-! ### Bitwise `ZMod (2 ^ m)` ripple-carry/borrow and 1-carry-bit extraction -/

/-- Interpret an `m`-bit vector `bits : Fin m → Bool` (LSB first) as an element of
`ZMod (2 ^ m)`. -/
@[expose] def ofBits {m : ℕ} (bits : Fin m → Bool) : ZMod (2 ^ m) :=
  ∑ i : Fin m, if bits i then (2 ^ i.val : ZMod (2 ^ m)) else 0

/-- Extract the `m`-bit LSB-first representation of `x : ZMod (2 ^ m)`. -/
@[expose] def toBits {m : ℕ} (x : ZMod (2 ^ m)) : Fin m → Bool :=
  fun i => x.val.testBit i.val

private theorem sum_testBit_two_pow :
    ∀ (m x : ℕ), (∑ i : Fin m, if x.testBit i.val then 2 ^ i.val else 0) = x % 2 ^ m
  | 0, x => by simp [Nat.mod_one]
  | m + 1, x => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sum_testBit_two_pow m x]
    have hmod : x % 2 ^ (m + 1) = x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h0 | h1
    · simp [h0]
    · simp [h1]

@[simp] theorem ofBits_toBits {m : ℕ} (x : ZMod (2 ^ m)) : ofBits (toBits x) = x := by
  have : NeZero (2 ^ m) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos m)⟩
  have hcast : ofBits (toBits x) =
      ((∑ i : Fin m, if x.val.testBit i.val then 2 ^ i.val else 0 : ℕ) : ZMod (2 ^ m)) := by
    simp only [ofBits, toBits, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h <;> simp [h]
  rw [hcast, sum_testBit_two_pow, Nat.mod_eq_of_lt (ZMod.val_lt x), ZMod.natCast_zmod_val]

/-- Injectivity of `ofBits : (Fin m → Bool) → ZMod (2 ^ m)` via finite cardinality. -/
theorem ofBits_injective {m : ℕ} : Function.Injective (@ofBits m) := by
  have hsurj : Function.Surjective (@ofBits m) := fun x => ⟨toBits x, ofBits_toBits x⟩
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  exact ((Fintype.bijective_iff_surjective_and_card (@ofBits m)).mpr
    ⟨hsurj, by simp [ZMod.card]⟩).1

/-- Left inverse of `ofBits`: `toBits (ofBits bits) = bits`. -/
@[simp] theorem toBits_ofBits {m : ℕ} (bits : Fin m → Bool) :
    toBits (ofBits bits) = bits :=
  ofBits_injective (ofBits_toBits (ofBits bits))

private theorem ofBits_update_flip {m : ℕ} (bits : Fin m → Bool) (idx : Fin m) :
    ofBits (Function.update bits idx (!bits idx)) =
      ofBits bits +
        if bits idx then -(2 ^ idx.val : ZMod (2 ^ m)) else (2 ^ idx.val : ZMod (2 ^ m)) := by
  rw [ofBits, ofBits, Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ idx)
    (fun i (b : Bool) => if b = true then (2 ^ i.val : ZMod (2 ^ m)) else 0)]
  cases bits idx <;> simp

/-- Unified ripple-carry increment (`add = true`) / ripple-borrow decrement (`add = false`) starting
at bit index `p` (strictly single-bit flips). -/
@[expose] def rippleBit (m : ℕ) (add : Bool) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | p, bits =>
    if hp : p < m then
      let b := bits ⟨p, hp⟩
      let bits' := Function.update bits ⟨p, hp⟩ (!b)
      if b == add then rippleBit m add (p + 1) bits' else bits'
    else bits
  termination_by p => m - p

/-- Unified ripple-carry (`add = true`) / ripple-borrow (`add = false`) invariant
on `ZMod (2 ^ m)`. -/
theorem ofBits_rippleBit (m : ℕ) (add : Bool) :
    ∀ (p : ℕ) (bits : Fin m → Bool),
      ofBits (rippleBit m add p bits) = ofBits bits + signedOne add * (2 ^ p : ZMod (2 ^ m)) := by
  intro p
  induction hrem : m - p generalizing p with
  | zero =>
    intro bits
    rw [rippleBit]
    simp only [show ¬p < m by omega, ↓reduceDIte]
    have hz : (2 ^ p : ZMod (2 ^ m)) = 0 := by
      rw [show (2 ^ p : ZMod (2 ^ m)) = ((2 ^ p : ℕ) : ZMod (2 ^ m)) by simp,
        ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [hz, mul_zero, add_zero]
  | succ r ih =>
    intro bits
    have hp : p < m := by omega
    rw [rippleBit]
    simp only [hp, ↓reduceDIte]
    set idx : Fin m := ⟨p, hp⟩
    have hflip := ofBits_update_flip bits idx
    by_cases hcarry : bits idx = add
    · simp only [hcarry, beq_self_eq_true, ↓reduceIte]
      rw [ih (p + 1) (by omega), ← hcarry, hflip]
      cases add <;> simp only [hcarry, ↓reduceIte, Bool.false_eq_true, idx, signedOne_true,
        signedOne_false, pow_succ] <;> ring
    · simp only [beq_eq_false_iff_ne.mpr hcarry, Bool.false_eq_true, ↓reduceIte]
      rw [hflip]
      cases add <;> cases hb : bits idx
      · exact absurd hb hcarry
      · simp only [↓reduceIte, idx, signedOne_false, neg_mul, one_mul]
      · simp only [Bool.false_eq_true, ↓reduceIte, idx, signedOne_true, one_mul]
      · exact absurd hb hcarry

/-- Ripple-carry increment starting at bit index `p` (flips bits strictly by single-bit
negation). -/
@[expose] def rippleAddBit (m : ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool) :=
  rippleBit m true

theorem rippleAddBit_eq (m p : ℕ) (bits : Fin m → Bool) :
    rippleAddBit m p bits =
      if hp : p < m then
        let b := bits ⟨p, hp⟩
        let bits' := Function.update bits ⟨p, hp⟩ (!b)
        if b then rippleAddBit m (p + 1) bits' else bits'
      else bits := by
  rw [rippleAddBit, rippleBit]
  split_ifs with hp
  · cases bits ⟨p, hp⟩ <;> rfl
  · rfl

theorem ofBits_rippleAddBit (m : ℕ) (p : ℕ) (bits : Fin m → Bool) :
    ofBits (rippleAddBit m p bits) = ofBits bits + (2 ^ p : ZMod (2 ^ m)) := by
  simpa only [rippleAddBit, signedOne_true, one_mul] using ofBits_rippleBit m true p bits

/-- Ripple-borrow decrement starting at bit index `p` (strictly single-bit flips). -/
@[expose] def rippleSubBit (m : ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool) :=
  rippleBit m false

theorem rippleSubBit_eq (m p : ℕ) (bits : Fin m → Bool) :
    rippleSubBit m p bits =
      if hp : p < m then
        let b := bits ⟨p, hp⟩
        let bits' := Function.update bits ⟨p, hp⟩ (!b)
        if b then bits' else rippleSubBit m (p + 1) bits'
      else bits := by
  rw [rippleSubBit, rippleBit]
  split_ifs with hp
  · cases bits ⟨p, hp⟩ <;> rfl
  · rfl

theorem ofBits_rippleSubBit (m : ℕ) (p : ℕ) (bits : Fin m → Bool) :
    ofBits (rippleSubBit m p bits) = ofBits bits - (2 ^ p : ZMod (2 ^ m)) := by
  simpa only [rippleSubBit, signedOne_false, neg_mul, one_mul, sub_eq_add_neg] using
    ofBits_rippleBit m false p bits

/-- Schoolbook bitwise multiply-accumulate `dst ← dst + signedOne sign * (a * b)` in `ZMod (2 ^ m)`,
modifying `dst` purely via `rippleAddBit` / `rippleSubBit`. -/
@[expose] def addMulBits (m : ℕ) (sign : Bool) (a b dst : Fin m → Bool) : Fin m → Bool :=
  (List.finRange m).foldl (fun acc i =>
    (List.finRange m).foldl (fun acc' j =>
      if a i && b j then
        if sign then rippleAddBit m (i.val + j.val) acc'
        else rippleSubBit m (i.val + j.val) acc'
      else acc') acc) dst

private theorem ofBits_foldl_inner {m : ℕ} (sign : Bool) (a b : Fin m → Bool) (i : Fin m) :
    ∀ (l : List (Fin m)) (acc : Fin m → Bool),
      ofBits (l.foldl (fun acc' j =>
        if a i && b j then
          if sign then rippleAddBit m (i.val + j.val) acc'
          else rippleSubBit m (i.val + j.val) acc'
        else acc') acc) =
      ofBits acc + (l.map fun j =>
        if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0).sum
  | [], acc => by simp
  | j :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ofBits_foldl_inner sign a b i l]
    cases ha : a i <;> cases hb : b j <;> cases sign <;>
      simp [ofBits_rippleAddBit, ofBits_rippleSubBit, sub_eq_add_neg, add_assoc]

private theorem ofBits_foldl_outer {m : ℕ} (sign : Bool) (a b : Fin m → Bool) :
    ∀ (l : List (Fin m)) (acc : Fin m → Bool),
      ofBits (l.foldl (fun acc i =>
        (List.finRange m).foldl (fun acc' j =>
          if a i && b j then
            if sign then rippleAddBit m (i.val + j.val) acc'
            else rippleSubBit m (i.val + j.val) acc'
          else acc') acc) acc) =
      ofBits acc + (l.map fun i =>
        ∑ j : Fin m,
          if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0).sum
  | [], acc => by simp
  | i :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ofBits_foldl_outer sign a b l, ofBits_foldl_inner]
    have hsum : ((List.finRange m).map fun j =>
        if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0).sum =
        ∑ j : Fin m,
          if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0 := by
      rw [← Fin.sum_univ_def]
    rw [hsum, add_assoc]

theorem ofBits_addMulBits {m : ℕ} (sign : Bool) (a b dst : Fin m → Bool) :
    ofBits (addMulBits m sign a b dst) =
      ofBits dst + signedOne sign * (ofBits a * ofBits b) := by
  rw [addMulBits, ofBits_foldl_outer, ← Fin.sum_univ_def]
  congr 1
  simp only [ofBits]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases a i <;> cases b j <;> simp [pow_add]

/-- **1-clean-bit zero test in `ZMod (2 ^ m)`**: `x ≠ 0` iff some bit of `τ + x` differs from
`τ`. -/
theorem zmod_ne_zero_iff_exists_testBit_add_ne {m : ℕ} (τ x : ZMod (2 ^ m)) :
    x ≠ 0 ↔ ∃ i : Fin m, (τ + x).val.testBit i.val ≠ τ.val.testBit i.val := by
  constructor
  · intro hx
    by_contra hall
    push Not at hall
    have htb : toBits (τ + x) = toBits τ := funext hall
    have heq : τ + x = τ := by rw [← ofBits_toBits (τ + x), htb, ofBits_toBits]
    exact hx (add_left_cancel (a := τ) (by simpa using heq))
  · rintro ⟨i, hi⟩ h0
    subst h0
    simp at hi

/-- Carry bit tracked when streaming `x` from LSB to MSB given only single-bit probes of `τ` and
`s = τ + x` (`1` clean carry bit total). -/
@[expose] def extractCarry (τ s : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 =>
    let c := extractCarry τ s i
    let ti := τ.testBit i
    let xi := s.testBit i ^^ ti ^^ c
    (ti && xi) || (ti && c) || (xi && c)

/-- Recovered bit `i` of `x` from single-bit probes of `τ` and `s = τ + x`. -/
@[expose] def extractBit (τ s : ℕ) (i : ℕ) : Bool :=
  s.testBit i ^^ τ.testBit i ^^ extractCarry τ s i

private theorem extractCarry_add (τ x : ℕ) :
    ∀ i : ℕ, extractCarry τ (τ + x) i = decide (2 ^ i ≤ τ % 2 ^ i + x % 2 ^ i)
  | 0 => by simp [extractCarry, Nat.mod_one]
  | i + 1 => by
    rw [extractCarry, extractCarry_add τ x i]
    have hτ : τ % 2 ^ (i + 1) = τ % 2 ^ i + 2 ^ i * (τ / 2 ^ i % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hx : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hltτ : τ % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have hltx : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.add_div (Nat.two_pow_pos i), hτ, hx, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (τ / 2 ^ i) with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h1 | h1 <;>
    by_cases hc : 2 ^ i ≤ τ % 2 ^ i + x % 2 ^ i <;>
    simp [Nat.add_mod, h0, h1, hc] <;> omega

private theorem extractCarry_mod_eq {m τ s : ℕ} :
    ∀ i ≤ m, extractCarry τ (s % 2 ^ m) i = extractCarry τ s i
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [extractCarry, extractCarry_mod_eq (m := m) i (by omega), Nat.testBit_mod_two_pow,
      show i < m by omega, decide_true, Bool.true_and]

/-- **1-clean-carry-bit streaming extraction**: for arbitrary `τ, x : ZMod (2 ^ m)` and every bit
`i : Fin m`, `extractBit τ.val (τ + x).val i.val = x.val.testBit i.val`. -/
theorem extractBit_zmod_add {m : ℕ} (τ x : ZMod (2 ^ m)) (i : Fin m) :
    extractBit τ.val (τ + x).val i.val = x.val.testBit i.val := by
  have : NeZero (2 ^ m) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos m)⟩
  rw [ZMod.val_add, extractBit, extractCarry_mod_eq i.val (Nat.le_of_lt i.isLt),
    Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and, extractCarry_add,
    Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.add_div (Nat.two_pow_pos i.val)]
  rcases Nat.mod_two_eq_zero_or_one (τ.val / 2 ^ i.val) with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h1 | h1 <;>
  by_cases hc : 2 ^ i.val ≤ τ.val % 2 ^ i.val + x.val % 2 ^ i.val <;>
  simp [Nat.add_mod, h0, h1, hc]

/-- Exact bit-level threshold criterion for any `x < 2 ^ m`: `2 ^ thr < x` iff either some bit
`j ∈ (thr, m)` is set, or bit `thr` is set together with some lower bit `j < thr`. -/
theorem two_pow_lt_iff_testBit {m thr x : ℕ} (hx : x < 2 ^ m) :
    2 ^ thr < x ↔
      (∃ j < m, thr < j ∧ x.testBit j = true) ∨
        (x.testBit thr = true ∧ ∃ j < thr, x.testBit j = true) := by
  have hgt_iff : (∃ j < m, thr < j ∧ x.testBit j = true) ↔ 2 ^ (thr + 1) ≤ x := by
    refine ⟨fun ⟨j, _, hj, htb⟩ =>
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.ge_two_pow_of_testBit htb),
      fun hle => ?_⟩
    have htb := Nat.testBit_log2 (Nat.div_pos hle (Nat.two_pow_pos _)).ne'
    rw [Nat.testBit_div_two_pow] at htb
    have hlt_m : (x / 2 ^ (thr + 1)).log2 + (thr + 1) < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (Nat.ge_two_pow_of_testBit htb) hx)
    exact ⟨(x / 2 ^ (thr + 1)).log2 + (thr + 1), hlt_m, by omega, htb⟩
  have hlo_iff : (∃ j < thr, x.testBit j = true) ↔ 0 < x % 2 ^ thr := by
    refine ⟨fun ⟨j, hj, htb⟩ => Nat.pos_of_ne_zero fun h0 => ?_, fun hpos => ?_⟩
    · have h : (x % 2 ^ thr).testBit j = true := by
        rwa [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      simp [h0] at h
    · have htb := Nat.testBit_log2 hpos.ne'
      rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at htb
      exact ⟨(x % 2 ^ thr).log2, htb.1, htb.2⟩
  rw [hgt_iff, hlo_iff]
  have hdiv : x = 2 ^ thr * (x / 2 ^ thr) + x % 2 ^ thr := (Nat.div_add_mod x (2 ^ thr)).symm
  have hrem : x % 2 ^ thr < 2 ^ thr := Nat.mod_lt x (Nat.two_pow_pos thr)
  have htb_thr : x.testBit thr = true ↔ (x / 2 ^ thr) % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ thr) with h | h <;> simp [h]
  rw [htb_thr, pow_succ]
  constructor
  · intro hlt
    by_cases hge : 2 ^ thr * 2 ≤ x
    · exact Or.inl hge
    · right
      have hq : x / 2 ^ thr = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      exact ⟨by simp [hq], by rw [hq, mul_one] at hdiv; omega⟩
  · rintro (hge | ⟨hq, hmod⟩)
    · have := Nat.two_pow_pos thr
      omega
    · have hqpos : 1 ≤ x / 2 ^ thr := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq
      have : 2 ^ thr * 1 ≤ 2 ^ thr * (x / 2 ^ thr) := Nat.mul_le_mul_left _ hqpos
      omega

end Cslib.Catalytic
