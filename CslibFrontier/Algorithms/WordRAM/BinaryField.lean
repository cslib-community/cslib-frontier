/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width-Blind `WordRAM` Subroutines for `BinaryField p` (`GF(2^p)`)

Pure-register, width-blind (`¬ReadsWidth`), deterministic (`IsRandFree`) `Basis.standard`
Word-RAM subroutines (`Code .standard 20`) for arithmetic in `Cslib.BinaryField p`:

* `polyRemCode`: binary polynomial long-division remainder over `𝔽₂[X]`.
* `isIrredCode`: trial-division irreducibility test for degree-`p` binary polynomials.
* `findIrredCode` / `findIrredInitCode`: exhaustive search for `Cslib.leastIrreducible p`.
* `mulModCode` / `mulModInitCode`: Russian-peasant carryless multiplication modulo a degree-`p`
  polynomial.
* `parityDotCode` / `parityDotInitCode`: mod-2 inner product of `p`-bit packed words.

The core `Code .standard 20` subroutines assume constant/power registers (`rZero = 0`, `rOne = 1`,
`rTwoW = 2 ^ p`, `rTwoW1 = 2 ^ (p + 1)`) are preloaded by the caller (e.g. inside inner loops);
the `*InitCode` wrappers initialize those registers themselves from `rW = p` for standalone calls.
-/

public section

namespace Cslib.Algorithms.WordRAM.BinaryField

open Cslib Cslib.WordRAM
open scoped Polynomial

/-- Register slot holding constant `0`. -/
abbrev rZero : Fin 20 := 0
/-- Register slot holding constant `1`. -/
abbrev rOne : Fin 20 := 1
/-- Register slot holding the field degree `p`. -/
abbrev rW : Fin 20 := 2
/-- Register slot holding `2 ^ p`. -/
abbrev rTwoW : Fin 20 := 3
/-- Register slot holding `2 ^ (p + 1)`. -/
abbrev rTwoW1 : Fin 20 := 4
/-- Register slot holding the multiplier code `x < 2 ^ p`. -/
abbrev rX : Fin 20 := 5
/-- Register slot holding the dot-product operand `y < 2 ^ p`. -/
abbrev rY : Fin 20 := 6
/-- Register slot holding the modulus polynomial code `g ∈ [2 ^ p, 2 ^ (p + 1))`. -/
abbrev rMod : Fin 20 := 7
/-- Register slot holding the candidate polynomial code `m` during irreducibility search. -/
abbrev rCand : Fin 20 := 8
/-- Register slot holding the found flag (`0`/`1`) or accumulator element `cur < 2 ^ p`. -/
abbrev rFound : Fin 20 := 9
/-- Register slot holding the irreducibility flag (`0`/`1`). -/
abbrev rIrred : Fin 20 := 10
/-- Register slot holding the trial divisor degree `k`. -/
abbrev rK : Fin 20 := 11
/-- Register slot holding the degree loop limit `p / 2 + 1`. -/
abbrev rKLim : Fin 20 := 12
/-- Register slot holding the trial divisor code `d`. -/
abbrev rDiv : Fin 20 := 13
/-- Register slot holding the divisor loop limit `2 ^ (k + 1)`. -/
abbrev rDivLim : Fin 20 := 14
/-- Register slot holding the remainder / parity-dot output. -/
abbrev rRem : Fin 20 := 15
/-- Scratch register for the active bit mask / shifted operand. -/
abbrev rBit : Fin 20 := 16
/-- Scratch register for the shifted divisor / multiplicand. -/
abbrev rShift : Fin 20 := 17
/-- Scratch temporary register. -/
abbrev rTmp : Fin 20 := 18
/-- Loop index register. -/
abbrev rIdx : Fin 20 := 19

/-- Binary polynomial long-division remainder over `𝔽₂[X]`: reduces `rCand` (degree `rW`) modulo
`rDiv` (degree `rK`, `1 ≤ rK ≤ rW`) into `rRem < 2 ^ rK`. -/
@[expose] def polyRemCode : Code .standard 20 :=
  ram[
    rRem ← rCand;
    rBit ← rTwoW;
    rTmp ← rW - rK;
    rShift ← rDiv <<< rTmp;
    rIdx ← rTmp + rOne;
    while rZero < rIdx do [
      rTmp ← rRem &&& rBit;
      if rZero < rTmp then [
        rRem ← rRem ^^^ rShift
      ] else [
        rRem ← rRem
      ];
      rBit ← rBit >>> rOne;
      rShift ← rShift >>> rOne;
      rIdx ← rIdx - rOne
    ]
  ]

/-- Trial-division irreducibility test on `Basis.standard`: sets `rIrred = 1` iff `polyOfCode rCand`
(of degree `rW ≥ 1`) has no divisor of degree in `[1, rW / 2]`. -/
@[expose] def isIrredCode : Code .standard 20 :=
  ram[
    rIrred ← rOne;
    rK ← rOne;
    rKLim ← rW >>> rOne;
    rKLim ← rKLim + rOne;
    while rK < rKLim do [
      rDiv ← rOne <<< rK;
      rDivLim ← rDiv <<< rOne;
      while rDiv < rDivLim do [
        ⟪polyRemCode⟫;
        if rRem = rZero then [
          rIrred ← rZero
        ] else [
          rIrred ← rIrred
        ];
        rDiv ← rDiv + rOne
      ];
      rK ← rK + rOne
    ]
  ]

/-- Exhaustive search over `[2 ^ rW, 2 ^ (rW + 1))` storing the code of `Cslib.leastIrreducible rW`
in `rMod` (assuming `rZero = 0`, `rOne = 1`, `rTwoW = 2 ^ rW`, `rTwoW1 = 2 ^ (rW + 1)`). -/
@[expose] def findIrredCode : Code .standard 20 :=
  ram[
    rCand ← rTwoW;
    rFound ← rZero;
    rMod ← rZero;
    while rCand < rTwoW1 do [
      if rFound = rZero then [
        ⟪isIrredCode⟫;
        if rIrred = rOne then [
          rMod ← rCand;
          rFound ← rOne
        ] else [
          rFound ← rFound
        ]
      ] else [
        rFound ← rFound
      ];
      rCand ← rCand + rOne
    ]
  ]

/-- Self-initializing wrapper around `findIrredCode` requiring only `rW = p`. -/
@[expose] def findIrredInitCode : Code .standard 20 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwoW ← rOne <<< rW;
    rTwoW1 ← rTwoW <<< rOne;
    ⟪findIrredCode⟫
  ]

/-- First half of one `mulModCode` iteration: conditionally XOR `rShift` into `rRem` and advance
`rBit`. -/
@[expose] def mulModRemCode : Code .standard 20 :=
  ram[
    rTmp ← rBit &&& rOne;
    if rTmp = rOne then [
      rRem ← rRem ^^^ rShift
    ] else [
      rRem ← rRem
    ];
    rBit ← rBit >>> rOne
  ]

/-- Second half of one `mulModCode` iteration: double `rShift` modulo `rMod` and increment
`rIdx`. -/
@[expose] def mulModShiftCode : Code .standard 20 :=
  ram[
    rShift ← rShift <<< rOne;
    rTmp ← rShift &&& rTwoW;
    if rZero < rTmp then [
      rShift ← rShift ^^^ rMod
    ] else [
      rShift ← rShift
    ];
    rIdx ← rIdx + rOne
  ]

/-- Russian-peasant carryless multiplication in `BinaryField rW`: replaces `rFound` by
`rFound * rX (mod rMod)` in `O(rW)` `Basis.standard` instructions (assuming `rZero = 0`,
`rOne = 1`, `rTwoW = 2 ^ rW`). -/
@[expose] def mulModCode : Code .standard 20 :=
  ram[
    rRem ← rZero;
    rShift ← rFound;
    rBit ← rX;
    rIdx ← rZero;
    while rIdx < rW do [
      ⟪mulModRemCode⟫;
      ⟪mulModShiftCode⟫
    ];
    rFound ← rRem
  ]

/-- Self-initializing wrapper around `mulModCode` requiring only `rW`, `rX`, `rMod`, `rFound`. -/
@[expose] def mulModInitCode : Code .standard 20 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwoW ← rOne <<< rW;
    ⟪mulModCode⟫
  ]

/-- Mod-2 inner product of the low `rW` bits of `rFound` and `rY`, written to `rRem ∈ {0, 1}`
(assuming `rZero = 0`, `rOne = 1`). -/
@[expose] def parityDotCode : Code .standard 20 :=
  ram[
    rBit ← rFound &&& rY;
    rRem ← rZero;
    rIdx ← rZero;
    while rIdx < rW do [
      rTmp ← rBit &&& rOne;
      rRem ← rRem ^^^ rTmp;
      rBit ← rBit >>> rOne;
      rIdx ← rIdx + rOne
    ]
  ]

/-- Self-initializing wrapper around `parityDotCode` requiring only `rW`, `rFound`, `rY`. -/
@[expose] def parityDotInitCode : Code .standard 20 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    ⟪parityDotCode⟫
  ]

theorem isRandFree_findIrredCode : findIrredCode.IsRandFree := by decide
theorem not_readsWidth_findIrredCode : ¬findIrredCode.ReadsWidth := by decide
theorem isRandFree_findIrredInitCode : findIrredInitCode.IsRandFree := by decide
theorem not_readsWidth_findIrredInitCode : ¬findIrredInitCode.ReadsWidth := by decide
theorem isRandFree_mulModCode : mulModCode.IsRandFree := by decide
theorem not_readsWidth_mulModCode : ¬mulModCode.ReadsWidth := by decide
theorem isRandFree_mulModInitCode : mulModInitCode.IsRandFree := by decide
theorem not_readsWidth_mulModInitCode : ¬mulModInitCode.ReadsWidth := by decide
theorem isRandFree_parityDotCode : parityDotCode.IsRandFree := by decide
theorem not_readsWidth_parityDotCode : ¬parityDotCode.ReadsWidth := by decide
theorem isRandFree_parityDotInitCode : parityDotInitCode.IsRandFree := by decide
theorem not_readsWidth_parityDotInitCode : ¬parityDotInitCode.ReadsWidth := by decide

/-- Step bound for `isIrredCode` at degree `p`. -/
@[expose] def irredTime (p : ℕ) : ℕ :=
  (p / 2) * (2 ^ (p / 2) * (9 * p + 25) + 12) + 8

/-- Step bound for `findIrredCode` at degree `p`. -/
@[expose] def findIrredTime (p : ℕ) : ℕ :=
  2 ^ p * (irredTime p + 12) + 8

theorem irredTime_le_mul_two_pow_sq (p : ℕ) : irredTime p ≤ 32 * (2 ^ p) ^ 2 + 8 := by
  unfold irredTime
  have hp_le : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  have hhalf_le : p / 2 ≤ 2 ^ (p / 2) := Nat.lt_two_pow_self.le
  have hpow_half : 2 ^ (p / 2) * 2 ^ (p / 2) ≤ 2 ^ p := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : p / 2 * 2 ^ (p / 2) ≤ 2 ^ p :=
    (Nat.mul_le_mul_right _ hhalf_le).trans hpow_half
  have h3 : (p / 2) * (2 ^ (p / 2) * (9 * p + 25) + 12) ≤ 32 * (2 ^ p) ^ 2 := by
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · have : p / 2 = 0 := by omega
      simp [this]
    · set q := 2 ^ p
      have hq4 : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hp2
      have h4 : (p / 2) * 2 ^ (p / 2) * (9 * p + 25) ≤ q * (9 * p + 25) :=
        Nat.mul_le_mul_right _ h1
      have h5 : p * q ≤ q ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ hp_le
      have h7 : (p / 2) * 12 ≤ 6 * q := by omega
      have h8 : q * (9 * p + 25) = 9 * (p * q) + 25 * q := by ring
      have h10 : 25 * q + 6 * q ≤ 16 * q ^ 2 := by nlinarith
      calc (p / 2) * (2 ^ (p / 2) * (9 * p + 25) + 12)
          = (p / 2) * 2 ^ (p / 2) * (9 * p + 25) + (p / 2) * 12 := by ring
        _ ≤ q * (9 * p + 25) + 6 * q := Nat.add_le_add h4 h7
        _ ≤ 32 * q ^ 2 := by omega
  omega

theorem findIrredTime_le_cube {p : ℕ} (hp : 1 ≤ p) :
    findIrredTime p ≤ 64 * (2 ^ p) ^ 3 + 56 := by
  unfold findIrredTime
  set q := 2 ^ p
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hirr : irredTime p ≤ 32 * q ^ 2 + 8 := irredTime_le_mul_two_pow_sq p
  have hinner : irredTime p + 12 ≤ 64 * q ^ 2 := by nlinarith
  have hmul : q * (irredTime p + 12) ≤ 64 * q ^ 3 := by
    calc q * (irredTime p + 12) ≤ q * (64 * q ^ 2) := Nat.mul_le_mul_left q hinner
      _ = 64 * q ^ 3 := by ring
  omega

/-! ### Bit-level `GF(2)[X]` polynomial arithmetic helpers -/

private theorem lt_two_pow_of_testBit_false {x k : ℕ}
    (h : ∀ j, k ≤ j → x.testBit j = false) : x < 2 ^ k := by
  have hmod : x % 2 ^ k = x := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < k
    · simp [hj]
    · simp [hj, h j (Nat.le_of_not_lt hj)]
  rw [← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

private theorem xor_lt_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k :=
  lt_two_pow_of_testBit_false fun j hj => by
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) hj)),
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hj))]
    rfl

private theorem testBit_top_of_bounds {d k : ℕ} (h1 : 2 ^ k ≤ d) (h2 : d < 2 ^ (k + 1)) :
    d.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : d / 2 ^ k = 1 :=
    Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ'] at h2; omega)
  simp [hdiv]

private theorem xor_shiftLeft_lt {r d k s : ℕ} (hr : r < 2 ^ (k + s + 1))
    (hbit : r.testBit (k + s) = true) (hd1 : 2 ^ k ≤ d) (hd2 : d < 2 ^ (k + 1)) :
    r ^^^ (d <<< s) < 2 ^ (k + s) := by
  refine lt_two_pow_of_testBit_false fun j hj => ?_
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases heq : j = k + s
  · subst heq
    have hs : s ≤ k + s := Nat.le_add_left s k
    have hsub : k + s - s = k := Nat.add_sub_cancel k s
    simp [hbit, hs, hsub, testBit_top_of_bounds hd1 hd2]
  · have hgt : k + s + 1 ≤ j := by omega
    have hr0 : r.testBit j = false :=
      Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) hgt))
    have hd0 : d.testBit (j - s) = false :=
      Nat.testBit_lt_two_pow (hd2.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hr0, hd0]

private theorem lt_two_pow_of_top_false {r m : ℕ} (hr : r < 2 ^ (m + 1))
    (hf : r.testBit m = false) : r < 2 ^ m :=
  lt_two_pow_of_testBit_false fun j hj => by
    by_cases heq : j = m
    · exact heq ▸ hf
    · exact Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem and_two_pow_pos_iff {x m : ℕ} : 0 < x &&& 2 ^ m ↔ x.testBit m = true := by
  have heq : x &&& 2 ^ m = if x.testBit m then 2 ^ m else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hjm : m = j
    · subst hjm
      cases hx : x.testBit m <;> simp
    · cases hx : x.testBit m <;> simp [hjm]
  rw [heq]
  cases x.testBit m <;> simp

private theorem and_one_eq_testBit_zero (x : ℕ) : x &&& 1 = (x.testBit 0).toNat := by
  have h := and_two_pow_pos_iff (x := x) (m := 0)
  rw [pow_zero] at h
  have hle : x &&& 1 ≤ 1 := Nat.and_le_right
  cases hx : x.testBit 0 <;> simp [hx] at h ⊢ <;> omega

private theorem polyOfCode_mod_two_pow_succ (x j : ℕ) :
    polyOfCode (x % 2 ^ (j + 1)) =
      polyOfCode (x % 2 ^ j) + if x.testBit j then Polynomial.X ^ j else 0 := by
  ext i
  rw [Polynomial.coeff_add, coeff_polyOfCode, coeff_polyOfCode, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  split_ifs with hbit
  · rw [Polynomial.coeff_X_pow]
    by_cases hij : i = j
    · subst hij
      simp [hbit, BitString.bitEquiv_symm_true, BitString.bitEquiv_symm_false]
    · by_cases hlt : i < j
      · have hlt1 : i < j + 1 := by omega
        simp [hlt, hlt1, hij]
      · have hge1 : ¬(i < j + 1) := by omega
        simp [hlt, hge1, hij, BitString.bitEquiv_symm_false]
  · rw [Polynomial.coeff_zero, add_zero]
    by_cases hij : i = j
    · subst hij
      simp [hbit]
    · by_cases hlt : i < j
      · have hlt1 : i < j + 1 := by omega
        simp [hlt, hlt1]
      · have hge1 : ¬(i < j + 1) := by omega
        simp [hlt, hge1]

/-- Bit `t` of `BinaryField.equivBits` on `(BinaryField.equivFin hw).symm ⟨a, ha⟩` is
`a.testBit t`. -/
theorem testBit_equivBits_symm_fin {w a : ℕ} (hw : w ≠ 0) (ha : a < 2 ^ w) (t : Fin w) :
    Cslib.BinaryField.equivBits hw ((Cslib.BinaryField.equivFin hw).symm ⟨a, ha⟩) t =
      a.testBit t.val := by
  rw [Cslib.BinaryField.equivFin_symm_eq_mk_polyOfCode hw,
    Cslib.BinaryField.equivBits_mk hw (degree_polyOfCode_lt ha), coeff_polyOfCode,
    RingEquiv.apply_symm_apply]

/-- The `𝔽₂` inner product of `BinaryField.equivBits` equals the XOR-fold over `List.range w`. -/
theorem dotProduct_equivBits_eq_foldl {w a b : ℕ} (hw : w ≠ 0)
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    Cslib.BinaryField.equivBits hw ((Cslib.BinaryField.equivFin hw).symm ⟨a, ha⟩) ⬝ᵥ
        Cslib.BinaryField.equivBits hw ((Cslib.BinaryField.equivFin hw).symm ⟨b, hb⟩) =
      (List.range w).foldl (fun acc t => acc ^^ (a.testBit t && b.testBit t)) false := by
  have haux : ∀ k (hk : k ≤ w),
      (∑ t : Fin k, (a.testBit t.val && b.testBit t.val : Bool)) =
        (List.range k).foldl (fun acc t => acc ^^ (a.testBit t && b.testBit t)) false := by
    intro k hk
    induction k with
    | zero => simp [Bool.zero_eq_false]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← ih (Nat.le_of_succ_le hk)]
      rfl
  rw [dotProduct]
  have hsum : (∑ t : Fin w,
      Cslib.BinaryField.equivBits hw ((Cslib.BinaryField.equivFin hw).symm ⟨a, ha⟩) t *
      Cslib.BinaryField.equivBits hw ((Cslib.BinaryField.equivFin hw).symm ⟨b, hb⟩) t) =
      ∑ t : Fin w, (a.testBit t.val && b.testBit t.val : Bool) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [testBit_equivBits_symm_fin hw ha t, testBit_equivBits_symm_fin hw hb t]
    rfl
  rw [hsum]
  exact haux w le_rfl

private theorem poly_dvd_sub_self_iff {p q r : (ZMod 2)[X]} (h : p ∣ r - q) :
    p ∣ q ↔ p ∣ r := by
  constructor
  · intro hq
    simpa using dvd_add h hq
  · intro hr
    simpa using dvd_sub hr h

private theorem dvd_polyOfCode_of_lt_iff {d r k : ℕ}
    (hd1 : 2 ^ k ≤ d) (hd2 : d < 2 ^ (k + 1)) (hr : r < 2 ^ k) :
    polyOfCode d ∣ polyOfCode r ↔ r = 0 := by
  have hd0 : d ≠ 0 := by
    have := Nat.two_pow_pos k
    omega
  have hdegD : (polyOfCode d).natDegree = k := by
    rw [natDegree_polyOfCode hd0]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, hd0⟩)).mpr ⟨hd1, hd2⟩
  constructor
  · intro hdvd
    have hr0 : polyOfCode r = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hdvd <| by
        rw [Polynomial.degree_eq_natDegree (polyOfCode_ne_zero_and_natDegree hd0).1, hdegD]
        exact degree_polyOfCode_lt hr
    exact polyOfCode_injective (hr0.trans polyOfCode_zero.symm)
  · rintro rfl
    simp

/-! ### `polyRemCode` execution specification -/

private def PolyRemInv (p m k d : ℕ) (mem0 : ℕ → ℕ) (s : Data 20) : Prop :=
  let q := s.regs rIdx
  q ≤ p - k + 1 ∧
  s.regs rZero = 0 ∧ s.regs rOne = 1 ∧
  s.regs rRem < 2 ^ (k + q) ∧
  (0 < q → s.regs rBit = 2 ^ (k + q - 1) ∧ s.regs rShift = d <<< (q - 1)) ∧
  polyOfCode d ∣ polyOfCode (s.regs rRem) - polyOfCode m ∧
  s.mem = mem0

private theorem polyRem_step {w p m k d : ℕ} {mem0 : ℕ → ℕ}
    (hkp : k ≤ p) (hd1 : 2 ^ k ≤ d) (hd2 : d < 2 ^ (k + 1)) (hfit : Fits w (2 ^ (p + 1)))
    {s : Data 20} (hs : PolyRemInv p m k d mem0 s) (hc : (Cond.lt rZero rIdx).Holds s) :
    ∃ t, ExecWithin w
        (ram[
          rTmp ← rRem &&& rBit;
          if rZero < rTmp then [ rRem ← rRem ^^^ rShift ] else [ rRem ← rRem ];
          rBit ← rBit >>> rOne;
          rShift ← rShift >>> rOne;
          rIdx ← rIdx - rOne
        ]) s t 7 ∧
      PolyRemInv p m k d mem0 t ∧ t.regs rIdx < s.regs rIdx := by
  obtain ⟨hq_le, hs0, hs1, hrem_lt, hpos_eq, hdvd, hmem⟩ := hs
  have hp_lt : p < 2 ^ p := Nat.lt_two_pow_self
  have h2p1_eq : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
  have hq_pos : 0 < s.regs rIdx := by simpa only [Cond.holds_lt, hs0] using hc
  obtain ⟨q, hq_eq⟩ : ∃ q, s.regs rIdx = q + 1 := ⟨s.regs rIdx - 1, by omega⟩
  obtain ⟨hbit_eq, hshift_eq⟩ := hpos_eq hq_pos
  rw [hq_eq, show k + (q + 1) - 1 = k + q by omega] at hbit_eq
  rw [hq_eq, Nat.add_sub_cancel] at hshift_eq
  rw [hq_eq, show k + (q + 1) = k + q + 1 by omega] at hrem_lt
  have hbit_lt_p1 : 2 ^ (k + q) ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hshift_lt_p1 : d <<< q < 2 ^ (p + 1) := by
    rw [Nat.shiftLeft_eq]
    calc d * 2 ^ q < 2 ^ (k + 1) * 2 ^ q := Nat.mul_lt_mul_of_pos_right hd2 (Nat.two_pow_pos _)
      _ = 2 ^ (k + q + 1) := by rw [← pow_add, show k + 1 + q = k + q + 1 by omega]
      _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hfit_and : Fits w (s.regs rRem &&& 2 ^ (k + q)) :=
    hfit.of_le (Nat.and_le_right.trans hbit_lt_p1)
  have hfit_bit1 : Fits w (2 ^ (k + q) >>> 1) :=
    hfit.of_le ((Nat.shiftRight_eq_div_pow _ _ ▸ Nat.div_le_self _ _).trans hbit_lt_p1)
  have hfit_shift1 : Fits w ((d <<< q) >>> 1) :=
    hfit.of_le ((Nat.shiftRight_eq_div_pow _ _ ▸ Nat.div_le_self _ _).trans hshift_lt_p1.le)
  have hfit_q : Fits w q := hfit.of_le (by omega)
  have hbit_shr : 0 < q → 2 ^ (k + q) >>> 1 = 2 ^ (k + q - 1) := fun hq0 => by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    conv_lhs => rw [show k + q = (k + q - 1) + 1 by omega, pow_succ]
    exact Nat.mul_div_cancel _ (by decide)
  have hshift_shr : 0 < q → (d <<< q) >>> 1 = d <<< (q - 1) := fun hq0 => by
    rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_div_cancel _ (by decide)
  by_cases htest : (s.regs rRem).testBit (k + q) = true
  · have hand_pos : 0 < s.regs rRem &&& 2 ^ (k + q) := and_two_pow_pos_iff.mpr htest
    have hxor_lt : s.regs rRem ^^^ (d <<< q) < 2 ^ (k + q) :=
      xor_shiftLeft_lt hrem_lt htest hd1 hd2
    have hfit_xor : Fits w (s.regs rRem ^^^ (d <<< q)) :=
      hfit.of_le (hxor_lt.le.trans hbit_lt_p1)
    refine WP.exists_execWithin ?_
    wram_exec [hs0, hs1, hbit_eq, hshift_eq, hq_eq, hfit_and, hfit_xor, hfit_bit1, hfit_shift1,
      hfit_q, hand_pos]
    refine ⟨⟨by wram_simp; omega, by wram_simp [hs0], by wram_simp [hs1],
      by wram_simp; exact hxor_lt, fun hq0 => ?_, ?_, hmem⟩, by wram_simp; omega⟩
    · have hq0' : 0 < q := by wram_simp at hq0; omega
      exact ⟨by wram_simp [hbit_shr hq0'], by wram_simp [hshift_shr hq0']⟩
    · wram_simp
      rw [polyOfCode_xor, polyOfCode_shiftLeft, add_sub_right_comm]
      exact dvd_add hdvd (dvd_mul_left _ _)
  · have htestF : (s.regs rRem).testBit (k + q) = false := Bool.eq_false_iff.mpr htest
    have hand_zero : ¬(0 < s.regs rRem &&& 2 ^ (k + q)) := by
      rw [and_two_pow_pos_iff]
      exact htest
    have hrem_lt' : s.regs rRem < 2 ^ (k + q) := lt_two_pow_of_top_false hrem_lt htestF
    refine WP.exists_execWithin ?_
    wram_exec [hs0, hs1, hbit_eq, hshift_eq, hq_eq, hfit_and, hfit_bit1, hfit_shift1, hfit_q,
      hand_zero]
    refine ⟨⟨by wram_simp; omega, by wram_simp [hs0], by wram_simp [hs1],
      by wram_simp; exact hrem_lt', fun hq0 => ?_, by wram_simp; exact hdvd, hmem⟩,
      by wram_simp; omega⟩
    have hq0' : 0 < q := by wram_simp at hq0; omega
    exact ⟨by wram_simp [hbit_shr hq0'], by wram_simp [hshift_shr hq0']⟩

/-- `polyRemCode` reduces `polyOfCode m` modulo `polyOfCode d` into `rRem < 2 ^ k`, setting
`rRem = 0 ↔ polyOfCode d ∣ polyOfCode m`. -/
theorem polyRemCode_exec {w p m k d : ℕ} (x : Data 20)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (hW : x.regs rW = p)
    (hTwoW : x.regs rTwoW = 2 ^ p) (hCand : x.regs rCand = m)
    (hK : x.regs rK = k) (hDiv : x.regs rDiv = d)
    (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (_hm1 : 2 ^ p ≤ m) (hm2 : m < 2 ^ (p + 1))
    (hd1 : 2 ^ k ≤ d) (hd2 : d < 2 ^ (k + 1))
    (hfit : Fits w (2 ^ (p + 1))) :
    ∃ y, ExecWithin w polyRemCode x y (9 * p + 16) ∧
      y.regs rRem < 2 ^ k ∧
      (y.regs rRem = 0 ↔ polyOfCode d ∣ polyOfCode m) ∧
      y.mem = x.mem := by
  have hp_lt : p < 2 ^ p := Nat.lt_two_pow_self
  have h2p1_eq : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
  have hfit_pk : Fits w (p - k) := hfit.of_le (by omega)
  have hfit_pk1 : Fits w (p - k + 1) := hfit.of_le (by omega)
  have hd_shift_lt : d <<< (p - k) < 2 ^ (p + 1) := by
    rw [Nat.shiftLeft_eq]
    calc d * 2 ^ (p - k) < 2 ^ (k + 1) * 2 ^ (p - k) :=
          Nat.mul_lt_mul_of_pos_right hd2 (Nat.two_pow_pos _)
      _ = 2 ^ (p + 1) := by rw [← pow_add, show k + 1 + (p - k) = p + 1 by omega]
  have hfit_dshift : Fits w (d <<< (p - k)) := hfit.of_le hd_shift_lt.le
  refine WP.exists_execWithin ?_
  wram_exec [polyRemCode, hCand, hTwoW, hW, hK, hDiv, h1, hfit_pk, hfit_dshift, hfit_pk1]
  refine WP.name fun s₀ hs₀ => ?_
  have hInv0 : PolyRemInv p m k d x.mem s₀ := by
    subst hs₀
    refine ⟨by wram_simp; exact le_rfl, by wram_simp [h0], by wram_simp [h1], ?_, ?_, ?_, rfl⟩
    · wram_simp; rw [show k + (p - k + 1) = p + 1 by omega]; exact hm2
    · intro _; wram_simp; rw [show k + (p - k + 1) - 1 = p by omega]
    · wram_simp; rw [sub_self]; exact dvd_zero _
  obtain ⟨y, hy_ex, hy_inv, hy_stop⟩ :=
    ExecWithin.loop_invariant (PolyRemInv p m k d x.mem) (fun s => s.regs rIdx)
      (fun _ hs hc => polyRem_step hkp hd1 hd2 hfit hs hc) hInv0
  obtain ⟨_, hy0, _, hy_rem_lt, _, hy_dvd, hy_mem⟩ := hy_inv
  have hy_idx0 : y.regs rIdx = 0 := by simp only [Cond.holds_lt, hy0] at hy_stop; omega
  rw [hy_idx0, Nat.add_zero] at hy_rem_lt
  refine WP.of_execWithin hy_ex ⟨?_, hy_rem_lt, ?_, hy_mem⟩
  · subst hs₀; wram_simp; omega
  · rw [← dvd_polyOfCode_of_lt_iff hd1 hd2 hy_rem_lt, ← poly_dvd_sub_self_iff hy_dvd]

/-! ### `isIrredCode` execution specification -/

private def IsIrredOuterInv (p m : ℕ) (mem0 : ℕ → ℕ) (k : ℕ) (s : Data 20) : Prop :=
  1 ≤ k ∧ k ≤ p / 2 + 1 ∧
  s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rW = p ∧
  s.regs rTwoW = 2 ^ p ∧ s.regs rCand = m ∧ s.regs rKLim = p / 2 + 1 ∧
  s.regs rIrred ≤ 1 ∧
  (s.regs rIrred = 1 ↔ ∀ d, 2 ≤ d → d < 2 ^ k → ¬polyOfCode d ∣ polyOfCode m) ∧
  s.mem = mem0

private def IsIrredInnerInv (p m k : ℕ) (mem0 : ℕ → ℕ) (d : ℕ) (u : Data 20) : Prop :=
  2 ^ k ≤ d ∧ d ≤ 2 ^ (k + 1) ∧
  u.regs rZero = 0 ∧ u.regs rOne = 1 ∧ u.regs rW = p ∧
  u.regs rTwoW = 2 ^ p ∧ u.regs rCand = m ∧ u.regs rK = k ∧
  u.regs rKLim = p / 2 + 1 ∧ u.regs rDivLim = 2 ^ (k + 1) ∧
  u.regs rIrred ≤ 1 ∧
  (u.regs rIrred = 1 ↔ ∀ j, 2 ≤ j → j < d → ¬polyOfCode j ∣ polyOfCode m) ∧
  u.mem = mem0

private theorem isIrred_inner_step {w p m k : ℕ} {mem0 : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hm1 : 2 ^ p ≤ m) (hm2 : m < 2 ^ (p + 1))
    (h2k1_le : 2 ^ (k + 1) ≤ 2 ^ (p + 1)) (hfit : Fits w (2 ^ (p + 1)))
    {u : Data 20} (hu : IsIrredInnerInv p m k mem0 (u.regs rDiv) u)
    (hult : u.regs rDiv < 2 ^ (k + 1)) :
    ∃ v, ExecWithin w
        (ram[
          ⟪polyRemCode⟫;
          if rRem = rZero then [ rIrred ← rZero ] else [ rIrred ← rIrred ];
          rDiv ← rDiv + rOne
        ]) u v (9 * p + 23) ∧
      IsIrredInnerInv p m k mem0 (u.regs rDiv + 1) v ∧ v.regs rDiv = u.regs rDiv + 1 := by
  obtain ⟨hd1, _, hu0, hu1, huW, huTwoW, huCand, huK, huKLim, huDivLim, huIle, huIiff, huMem⟩ := hu
  set d := u.regs rDiv with hd_def
  have hfit_d1 : Fits w (d + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  obtain ⟨u₁, he₁, _, hrem_iff, hu1_mem⟩ :=
    polyRemCode_exec u hu0 hu1 huW huTwoW huCand huK hd_def.symm hk1 hkp hm1 hm2 hd1 hult hfit
  refine WP.seq (WP.of_execWithin he₁ ?_)
  have hu1_0 : u₁.regs rZero = 0 := (he₁.regs_eq (by decide)).trans hu0
  have hu1_1 : u₁.regs rOne = 1 := (he₁.regs_eq (by decide)).trans hu1
  have hu1_W : u₁.regs rW = p := (he₁.regs_eq (by decide)).trans huW
  have hu1_2W : u₁.regs rTwoW = 2 ^ p := (he₁.regs_eq (by decide)).trans huTwoW
  have hu1_Cand : u₁.regs rCand = m := (he₁.regs_eq (by decide)).trans huCand
  have hu1_K : u₁.regs rK = k := (he₁.regs_eq (by decide)).trans huK
  have hu1_KLim : u₁.regs rKLim = p / 2 + 1 := (he₁.regs_eq (by decide)).trans huKLim
  have hu1_Div : u₁.regs rDiv = d := (he₁.regs_eq (by decide)).trans hd_def.symm
  have hu1_DivLim : u₁.regs rDivLim = 2 ^ (k + 1) := (he₁.regs_eq (by decide)).trans huDivLim
  have hu1_Irred : u₁.regs rIrred = u.regs rIrred := he₁.regs_eq (by decide)
  wram_exec [hu1_0, hu1_1, hu1_Div, hu1_Irred, hfit_d1]
  · refine ⟨⟨by omega, by omega, by wram_simp [hu1_0], by wram_simp [hu1_1],
      by wram_simp [hu1_W], by wram_simp [hu1_2W], by wram_simp [hu1_Cand],
      by wram_simp [hu1_K], by wram_simp [hu1_KLim], by wram_simp [hu1_DivLim], by wram_simp,
      ?_, hu1_mem.trans huMem⟩, by wram_simp⟩
    wram_simp
    rw [false_iff]
    intro hall
    have hd2 : 2 ≤ d := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      omega
    exact hall d hd2 (Nat.lt_succ_self d) (hrem_iff.mp hc)
  · refine ⟨⟨by omega, by omega, by wram_simp [hu1_0], by wram_simp [hu1_1],
      by wram_simp [hu1_W], by wram_simp [hu1_2W], by wram_simp [hu1_Cand],
      by wram_simp [hu1_K], by wram_simp [hu1_KLim], by wram_simp [hu1_DivLim],
      by wram_simp; exact huIle, ?_, hu1_mem.trans huMem⟩, by wram_simp⟩
    wram_simp
    rw [huIiff]
    have hndvd : ¬polyOfCode d ∣ polyOfCode m := mt hrem_iff.mpr hc
    constructor
    · intro hprev j hj2 hjlt
      by_cases hjd : j = d
      · exact hjd ▸ hndvd
      · exact hprev j hj2 (by omega)
    · intro hall j hj2 hjlt
      exact hall j hj2 (by omega)

private theorem isIrred_outer_step {w p m : ℕ} {mem0 : ℕ → ℕ}
    (hm1 : 2 ^ p ≤ m) (hm2 : m < 2 ^ (p + 1)) (hfit : Fits w (2 ^ (p + 1)))
    {s : Data 20} (hs : IsIrredOuterInv p m mem0 (s.regs rK) s) (hlt : s.regs rK < p / 2 + 1) :
    ∃ t, ExecWithin w
        (ram[
          rDiv ← rOne <<< rK;
          rDivLim ← rDiv <<< rOne;
          while rDiv < rDivLim do [
            ⟪polyRemCode⟫;
            if rRem = rZero then [ rIrred ← rZero ] else [ rIrred ← rIrred ];
            rDiv ← rDiv + rOne
          ];
          rK ← rK + rOne
        ]) s t (2 ^ (p / 2) * (9 * p + 25) + 10) ∧
      IsIrredOuterInv p m mem0 (s.regs rK + 1) t ∧ t.regs rK = s.regs rK + 1 := by
  obtain ⟨hk1, _, hs0, hs1, hsW, hsTwoW, hsCand, hklim, hirred_le, hirred_iff, hmem⟩ := hs
  set k := s.regs rK with hk_def
  have hp_lt : p < 2 ^ p := Nat.lt_two_pow_self
  have h2p1_eq : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
  have hkp : k ≤ p := by omega
  have h2k_le : 2 ^ k ≤ 2 ^ (p / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2k1_le : 2 ^ (k + 1) ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1k : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  have h1k1 : (1 <<< k) <<< 1 = 2 ^ (k + 1) := by rw [h1k, Nat.shiftLeft_eq, pow_one, pow_succ]
  have hfit_2k : Fits w (1 <<< k) := by
    rw [h1k]
    exact hfit.of_le (h2k_le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hfit_2k1 : Fits w ((1 <<< k) <<< 1) := h1k1 ▸ hfit.of_le h2k1_le
  have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hs1, ← hk_def, hfit_2k, hfit_2k1]
  refine WP.name fun s₁ hs₁ => ?_
  have hInner0 : IsIrredInnerInv p m k mem0 (s₁.regs rDiv) s₁ := by
    subst hs₁
    refine ⟨by wram_simp [h1k]; exact le_rfl,
      by wram_simp [h1k]; exact Nat.pow_le_pow_right (by decide) (Nat.le_succ k),
      by wram_simp [hs0], by wram_simp [hs1], by wram_simp [hsW], by wram_simp [hsTwoW],
      by wram_simp [hsCand], by wram_simp [← hk_def], by wram_simp [hklim],
      by wram_simp [h1k1], by wram_simp; exact hirred_le, by wram_simp [h1k]; exact hirred_iff,
      hmem⟩
  have hInnerLe : s₁.regs rDiv ≤ 2 ^ (k + 1) := by
    subst hs₁; wram_simp [h1k]; exact Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  obtain ⟨s₂, hs2_ex, hs2_inv, _⟩ :=
    ExecWithin.loop_count (index := rDiv) (limit := rDivLim) (IsIrredInnerInv p m k mem0)
      (fun u hu => hu.2.2.2.2.2.2.2.2.2.1)
      (fun _ hu hult => isIrred_inner_step hk1 hkp hm1 hm2 h2k1_le hfit hu hult) hInnerLe hInner0
  refine WP.of_execWithin hs2_ex ?_
  obtain ⟨_, _, hs2_0, hs2_1, hs2_W, hs2_2W, hs2_Cand, hs2_K, hs2_KLim, _, hs2_ile, hs2_iiff,
    hs2_mem⟩ := hs2_inv
  wram_exec [hs2_K, hs2_1, hfit_k1]
  refine ⟨?_, ⟨by omega, by omega, by wram_simp [hs2_0], by wram_simp [hs2_1],
    by wram_simp [hs2_W], by wram_simp [hs2_2W], by wram_simp [hs2_Cand], by wram_simp [hs2_KLim],
    by wram_simp; exact hs2_ile, by wram_simp; exact hs2_iiff, hs2_mem⟩, by wram_simp⟩
  subst hs₁
  have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ']; omega
  wram_simp [h1k, hsub]
  have hadd : 9 * p + 23 + 2 = 9 * p + 25 := by omega
  rw [hadd]
  have hmul := Nat.mul_le_mul_right (9 * p + 25) h2k_le
  omega

private theorem irreducible_polyOfCode_iff_no_small_dvd {p m : ℕ}
    (hp : 1 ≤ p) (hm1 : 2 ^ p ≤ m) (hm2 : m < 2 ^ (p + 1)) :
    (∀ d, 2 ≤ d → d < 2 ^ (p / 2 + 1) → ¬polyOfCode d ∣ polyOfCode m) ↔
      Irreducible (polyOfCode m) := by
  have hm0 : m ≠ 0 := by have := Nat.two_pow_pos p; omega
  have hm_deg : (polyOfCode m).natDegree = p := by
    rw [natDegree_polyOfCode hm0]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, hm0⟩)).mpr ⟨hm1, hm2⟩
  rw [Polynomial.irreducible_iff_lt_natDegree_lt
    (polyOfCode_ne_zero_and_natDegree hm0).1
    (Polynomial.not_isUnit_of_natDegree_pos _ (by omega)), hm_deg]
  constructor
  · intro h q hq hdq hdvd
    obtain ⟨d, rfl⟩ := polyOfCode_surjective q
    have hd0 : d ≠ 0 := fun h0' => hq.ne_zero (h0' ▸ polyOfCode_zero)
    rw [natDegree_polyOfCode hd0, Finset.mem_Ioc] at hdq
    have hd2 : 2 ≤ d :=
      (Nat.pow_le_pow_right (by decide) hdq.1).trans (Nat.pow_log_le_self 2 hd0)
    have hdlt : d < 2 ^ (p / 2 + 1) :=
      (Nat.lt_pow_succ_log_self (by decide) d).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact h d hd2 hdlt hdvd
  · intro h d hd2 hdlt hdvd
    have hd0 : d ≠ 0 := by omega
    have hlog1 : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) (by simpa using hd2)
    have hlog2 : Nat.log 2 d ≤ p / 2 := Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hd0 hdlt)
    exact h (polyOfCode d) (monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hd0).1)
      (by simpa only [natDegree_polyOfCode hd0, Finset.mem_Ioc] using ⟨hlog1, hlog2⟩) hdvd

/-- `isIrredCode` sets `rIrred = 1 ↔ Irreducible (polyOfCode m)` in `irredTime p` steps. -/
theorem isIrredCode_exec {w p m : ℕ} (x : Data 20)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (hW : x.regs rW = p)
    (hTwoW : x.regs rTwoW = 2 ^ p) (hCand : x.regs rCand = m)
    (hp : 1 ≤ p) (hm1 : 2 ^ p ≤ m) (hm2 : m < 2 ^ (p + 1))
    (hfit : Fits w (2 ^ (p + 1))) :
    ∃ y, ExecWithin w isIrredCode x y (irredTime p) ∧
      y.regs rIrred ≤ 1 ∧
      (y.regs rIrred = 1 ↔ Irreducible (polyOfCode m)) ∧
      y.mem = x.mem := by
  have hp_lt : p < 2 ^ p := Nat.lt_two_pow_self
  have h2p1_eq : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
  have hfit_half : Fits w (p >>> 1) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]; exact hfit.of_le (by omega)
  have hfit_klim : Fits w ((p >>> 1) + 1) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]; exact hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [isIrredCode, h1, hW, hfit_half, hfit_klim]
  refine WP.name fun s₀ hs₀ => ?_
  have hOuter0 : IsIrredOuterInv p m x.mem (s₀.regs rK) s₀ := by
    subst hs₀
    refine ⟨by wram_simp, by wram_simp, by wram_simp [h0], by wram_simp [h1],
      by wram_simp [hW], by wram_simp [hTwoW], by wram_simp [hCand],
      by wram_simp [Nat.shiftRight_eq_div_pow], by wram_simp, ?_, rfl⟩
    wram_simp; rw [true_iff]; intro d hd1 hd2; omega
  have hOuterLe : s₀.regs rK ≤ p / 2 + 1 := by subst hs₀; wram_simp
  obtain ⟨y, hy_ex, hy_inv, _⟩ :=
    ExecWithin.loop_count (index := rK) (limit := rKLim) (IsIrredOuterInv p m x.mem)
      (fun s hs => hs.2.2.2.2.2.2.2.1)
      (fun _ hs hlt => isIrred_outer_step hm1 hm2 hfit hs hlt) hOuterLe hOuter0
  obtain ⟨_, _, _, _, _, _, _, _, hy_ile, hy_iiff, hy_mem⟩ := hy_inv
  refine WP.of_execWithin hy_ex ⟨?_, hy_ile, ?_, hy_mem⟩
  · subst hs₀
    wram_simp [irredTime]
    have hadd : 2 ^ (p / 2) * (9 * p + 25) + 10 + 2 = 2 ^ (p / 2) * (9 * p + 25) + 12 := by omega
    rw [hadd]; omega
  · exact hy_iiff.trans (irreducible_polyOfCode_iff_no_small_dvd hp hm1 hm2)

/-! ### `findIrredCode` and `findIrredInitCode` execution specifications -/

private def FindIrredInv (p : ℕ) (mem0 : ℕ → ℕ) (m : ℕ) (s : Data 20) : Prop :=
  2 ^ p ≤ m ∧ m ≤ 2 ^ (p + 1) ∧
  s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rW = p ∧
  s.regs rTwoW = 2 ^ p ∧ s.regs rTwoW1 = 2 ^ (p + 1) ∧
  s.regs rFound ≤ 1 ∧
  (s.regs rFound = 0 → ∀ j, 2 ^ p ≤ j → j < m → ¬Irreducible (polyOfCode j)) ∧
  (s.regs rFound = 1 →
    2 ^ p ≤ s.regs rMod ∧ s.regs rMod < m ∧ Irreducible (polyOfCode (s.regs rMod)) ∧
    ∀ j, 2 ^ p ≤ j → j < s.regs rMod → ¬Irreducible (polyOfCode j)) ∧
  s.mem = mem0

private theorem findIrred_step {w p : ℕ} {mem0 : ℕ → ℕ}
    (hp : 1 ≤ p) (hfit : Fits w (2 ^ (p + 1)))
    {s : Data 20} (hs : FindIrredInv p mem0 (s.regs rCand) s) (hlt : s.regs rCand < 2 ^ (p + 1)) :
    ∃ t, ExecWithin w
        (ram[
          if rFound = rZero then [
            ⟪isIrredCode⟫;
            if rIrred = rOne then [ rMod ← rCand; rFound ← rOne ] else [ rFound ← rFound ]
          ] else [
            rFound ← rFound
          ];
          rCand ← rCand + rOne
        ]) s t (irredTime p + 10) ∧
      FindIrredInv p mem0 (s.regs rCand + 1) t ∧ t.regs rCand = s.regs rCand + 1 := by
  obtain ⟨hm1, _, hs0, hs1, hsW, hs2W, hs2W1, hfle, hnf, hf, hmem⟩ := hs
  set m := s.regs rCand with hm_def
  have hfit_m1 : Fits w (m + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hs0, hs1, ← hm_def, hfit_m1]
  · have hfound0 : s.regs rFound = 0 := hc
    obtain ⟨s₁, he₁, _, hs1_iiff, hs1_mem⟩ :=
      isIrredCode_exec s hs0 hs1 hsW hs2W hm_def.symm hp hm1 hlt hfit
    refine WP.of_execWithin he₁ ?_
    have hs1_0 : s₁.regs rZero = 0 := (he₁.regs_eq (by decide)).trans hs0
    have hs1_1 : s₁.regs rOne = 1 := (he₁.regs_eq (by decide)).trans hs1
    have hs1_W : s₁.regs rW = p := (he₁.regs_eq (by decide)).trans hsW
    have hs1_2W : s₁.regs rTwoW = 2 ^ p := (he₁.regs_eq (by decide)).trans hs2W
    have hs1_2W1 : s₁.regs rTwoW1 = 2 ^ (p + 1) := (he₁.regs_eq (by decide)).trans hs2W1
    have hs1_Cand : s₁.regs rCand = m := (he₁.regs_eq (by decide)).trans hm_def.symm
    have hs1_Found : s₁.regs rFound = 0 := (he₁.regs_eq (by decide)).trans hfound0
    wram_exec [hs1_1, hs1_Cand, hs1_Found, hfit_m1]
    · refine ⟨⟨by omega, by omega, by wram_simp [hs1_0], by wram_simp [hs1_1],
        by wram_simp [hs1_W], by wram_simp [hs1_2W], by wram_simp [hs1_2W1], by wram_simp,
        fun h0' => by wram_simp at h0',
        fun _ => ⟨by wram_simp; exact hm1, by wram_simp; exact Nat.lt_succ_self m,
          by wram_simp; exact hs1_iiff.mp hc,
          fun j hj1 hj2 => by wram_simp at hj2; exact hnf hfound0 j hj1 hj2⟩,
        hs1_mem.trans hmem⟩, by wram_simp⟩
    · refine ⟨⟨by omega, by omega, by wram_simp [hs1_0], by wram_simp [hs1_1],
        by wram_simp [hs1_W], by wram_simp [hs1_2W], by wram_simp [hs1_2W1], by wram_simp,
        fun _ j hj1 hj2 => ?_, fun h1' => by wram_simp at h1',
        hs1_mem.trans hmem⟩, by wram_simp⟩
      by_cases hjm : j = m
      · exact hjm ▸ mt hs1_iiff.mpr hc
      · exact hnf hfound0 j hj1 (by omega)
  · have hf1 : s.regs rFound = 1 := by omega
    obtain ⟨hmod1, hmod2, hmod_irr, hmod_min⟩ := hf hf1
    refine ⟨⟨by omega, by omega, by wram_simp [hs0], by wram_simp [hs1],
      by wram_simp [hsW], by wram_simp [hs2W], by wram_simp [hs2W1], by wram_simp [hf1],
      fun h0' => by wram_simp [hf1] at h0',
      fun _ => ⟨by wram_simp; exact hmod1, by wram_simp; omega, by wram_simp; exact hmod_irr,
        by wram_simp; exact hmod_min⟩,
      hmem⟩, by wram_simp⟩

/-- `findIrredCode` computes the code of `Cslib.leastIrreducible p` into `rMod` in
`findIrredTime p` steps, preserving `rW` and memory. -/
theorem findIrredCode_exec {w p : ℕ} (x : Data 20)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (hW : x.regs rW = p)
    (hTwoW : x.regs rTwoW = 2 ^ p) (hTwoW1 : x.regs rTwoW1 = 2 ^ (p + 1))
    (hp : 1 ≤ p) (hfit : Fits w (2 ^ (p + 1))) :
    ∃ y, ExecWithin w findIrredCode x y (findIrredTime p) ∧
      y.regs rW = p ∧
      2 ^ p ≤ y.regs rMod ∧ y.regs rMod < 2 ^ (p + 1) ∧
      polyOfCode (y.regs rMod) = leastIrreducible p ∧
      y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [findIrredCode, hTwoW, h0]
  refine WP.name fun s₀ hs₀ => ?_
  have hInv0 : FindIrredInv p x.mem (s₀.regs rCand) s₀ := by
    subst hs₀
    refine ⟨by wram_simp; exact le_rfl,
      by wram_simp; exact Nat.pow_le_pow_right (by decide) (Nat.le_succ p),
      by wram_simp [h0], by wram_simp [h1], by wram_simp [hW], by wram_simp [hTwoW],
      by wram_simp [hTwoW1], by wram_simp, fun _ j hj1 hj2 => by wram_simp at hj2; omega,
      fun h1' => by wram_simp at h1', rfl⟩
  have hLe : s₀.regs rCand ≤ 2 ^ (p + 1) := by
    subst hs₀; wram_simp; exact Nat.pow_le_pow_right (by decide) (Nat.le_succ p)
  obtain ⟨y, hy_ex, hy_inv, _⟩ :=
    ExecWithin.loop_count (index := rCand) (limit := rTwoW1) (FindIrredInv p x.mem)
      (fun s hs => hs.2.2.2.2.2.2.1) (fun _ hs hlt => findIrred_step hp hfit hs hlt) hLe hInv0
  obtain ⟨_, _, _, _, hyW, _, _, hy_fle, hy_nf, hy_f, hy_mem⟩ := hy_inv
  have hp0 : p ≠ 0 := by omega
  obtain ⟨m₀, hm0_1, hm0_2, hm0_eq, hm0_min⟩ := exists_code_leastIrreducible hp0
  have hm0_irr : Irreducible (polyOfCode m₀) := hm0_eq ▸ irreducible_leastIrreducible p
  have hy_f1 : y.regs rFound = 1 := by
    by_contra hne; exact hy_nf (by omega) m₀ hm0_1 hm0_2 hm0_irr
  obtain ⟨hmod1, hmod2, hmod_irr, hmod_min⟩ := hy_f hy_f1
  have hmod_deg : (polyOfCode (y.regs rMod)).natDegree = p := by
    have h0' : y.regs rMod ≠ 0 := by have := Nat.two_pow_pos p; omega
    rw [natDegree_polyOfCode h0']
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, h0'⟩)).mpr ⟨hmod1, hmod2⟩
  have hmod_eq_m0 : y.regs rMod = m₀ := by
    rcases lt_trichotomy (y.regs rMod) m₀ with hlt | heq | hgt
    · exact absurd ⟨hmod_irr, hmod_deg⟩ (hm0_min (y.regs rMod) hlt)
    · exact heq
    · exact absurd hm0_irr (hmod_min m₀ hm0_1 hgt)
  refine WP.of_execWithin hy_ex ⟨?_, hyW, hmod1, hmod2, by rw [hmod_eq_m0, ← hm0_eq], hy_mem⟩
  subst hs₀
  have hsub : 2 ^ (p + 1) - 2 ^ p = 2 ^ p := by rw [pow_succ']; omega
  wram_simp [findIrredTime, hsub]
  have hadd : irredTime p + 10 + 2 = irredTime p + 12 := by omega
  rw [hadd]; omega

/-- `findIrredInitCode` initializes constants and computes the code of `Cslib.leastIrreducible p`
into `rMod` in `64 * (2 ^ p) ^ 3 + 64` steps. -/
theorem findIrredInitCode_exec {w p : ℕ} (x : Data 20)
    (hW : x.regs rW = p) (hp : 1 ≤ p) (hfit : Fits w (2 ^ (p + 1))) :
    ∃ y, ExecWithin w findIrredInitCode x y (64 * (2 ^ p) ^ 3 + 64) ∧
      y.regs rW = p ∧
      2 ^ p ≤ y.regs rMod ∧ y.regs rMod < 2 ^ (p + 1) ∧
      polyOfCode (y.regs rMod) = leastIrreducible p ∧
      y.mem = x.mem := by
  have hsh2p : 1 <<< p = 2 ^ p := by rw [Nat.shiftLeft_eq, one_mul]
  have hf2p : Fits w (2 ^ p) := hfit.of_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ p))
  have hf1 : Fits w 1 := hf2p.of_le (Nat.two_pow_pos p)
  have hf0 : Fits w 0 := hf1.of_le (Nat.zero_le _)
  have hsh2p1 : 2 ^ p <<< 1 = 2 ^ (p + 1) := by rw [Nat.shiftLeft_eq, pow_one, pow_succ]
  refine WP.exists_execWithin ?_
  wram_exec [findIrredInitCode, hW, hf0, hf1, hsh2p, hsh2p1, hf2p, hfit]
  wram_call (findIrredCode_exec _ (by wram_simp) (by wram_simp) (by wram_simp [hW])
    (by wram_simp) (by wram_simp) hp hfit) with y ⟨hyW, hm1, hm2, hmod, hymem⟩
  have hbound := findIrredTime_le_cube hp
  exact ⟨by omega, hyW, hm1, hm2, hmod, by wram_simp [hymem]⟩

/-! ### `mulModCode` and `mulModInitCode` execution specifications -/

private def MulModInv (p g cur vx : ℕ) (mem0 : ℕ → ℕ) (j : ℕ) (s : Data 20) : Prop :=
  j ≤ p ∧
  s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rW = p ∧
  s.regs rTwoW = 2 ^ p ∧ s.regs rX = vx ∧ s.regs rMod = g ∧
  s.regs rRem < 2 ^ p ∧
  s.regs rShift < 2 ^ p ∧
  s.regs rBit = vx >>> j ∧
  AdjoinRoot.mk (polyOfCode g) (polyOfCode (s.regs rShift)) =
    AdjoinRoot.mk (polyOfCode g) (Polynomial.X ^ j * polyOfCode cur) ∧
  AdjoinRoot.mk (polyOfCode g) (polyOfCode (s.regs rRem)) =
    AdjoinRoot.mk (polyOfCode g) (polyOfCode cur * polyOfCode (vx % 2 ^ j)) ∧
  s.mem = mem0

private theorem mulMod_rem_half {w p g cur vx j : ℕ} {mem0 : ℕ → ℕ}
    (hvx : vx < 2 ^ p) (hfit : Fits w (2 ^ (p + 1)))
    {s : Data 20} (hs : MulModInv p g cur vx mem0 j s) (hj : s.regs rIdx = j) :
    ∃ u, ExecWithin w mulModRemCode s u 5 ∧
      u.regs rZero = 0 ∧ u.regs rOne = 1 ∧ u.regs rW = p ∧ u.regs rTwoW = 2 ^ p ∧
      u.regs rX = vx ∧ u.regs rMod = g ∧ u.regs rShift = s.regs rShift ∧
      u.regs rIdx = j ∧ u.regs rRem < 2 ^ p ∧ u.regs rBit = vx >>> (j + 1) ∧
      AdjoinRoot.mk (polyOfCode g) (polyOfCode (u.regs rRem)) =
        AdjoinRoot.mk (polyOfCode g) (polyOfCode cur * polyOfCode (vx % 2 ^ (j + 1))) ∧
      u.mem = mem0 := by
  obtain ⟨_, hs0, hs1, hsW, hs2W, hsX, hsMod, hrem_lt, hsh_lt, hbit_eq, hsh_mk, hrem_mk, hmem⟩ := hs
  have h2p_le : 2 ^ p ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ p)
  have hbit_and : (vx >>> j) &&& 1 = (vx.testBit j).toNat := by
    rw [and_one_eq_testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  have hbit_shr : (vx >>> j) >>> 1 = vx >>> (j + 1) := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ, pow_zero, one_mul]
  have hfit_and1 : Fits w ((vx >>> j) &&& 1) :=
    hfit.of_le (Nat.and_le_right.trans (by have := Nat.two_pow_pos (p + 1); omega))
  have hfit_xor_rem : Fits w (s.regs rRem ^^^ s.regs rShift) :=
    hfit.of_le ((xor_lt_two_pow hrem_lt hsh_lt).le.trans h2p_le)
  have hfit_bit_shr : Fits w ((vx >>> j) >>> 1) := by
    rw [hbit_shr, Nat.shiftRight_eq_div_pow]
    exact hfit.of_le ((Nat.div_le_self _ _).trans (hvx.le.trans h2p_le))
  refine WP.exists_execWithin ?_
  cases htb : vx.testBit j
  · have hne1 : ¬((vx >>> j) &&& 1 = 1) := by rw [hbit_and, htb]; decide
    wram_exec [mulModRemCode, hbit_eq, hs1, hfit_and1, hne1, hfit_bit_shr]
    refine ⟨by wram_simp [hs0], by wram_simp [hs1], by wram_simp [hsW], by wram_simp [hs2W],
      by wram_simp [hsX], by wram_simp [hsMod], by wram_simp, by wram_simp [hj],
      by wram_simp; exact hrem_lt, by wram_simp [hbit_shr], ?_, hmem⟩
    wram_simp
    rw [polyOfCode_mod_two_pow_succ, htb, ite_eq_right Bool.false_ne_true, add_zero]
    exact hrem_mk
  · have heq1 : (vx >>> j) &&& 1 = 1 := by rw [hbit_and, htb]; rfl
    wram_exec [mulModRemCode, hbit_eq, hs1, hfit_and1, heq1, hfit_xor_rem, hfit_bit_shr]
    refine ⟨by wram_simp [hs0], by wram_simp [hs1], by wram_simp [hsW], by wram_simp [hs2W],
      by wram_simp [hsX], by wram_simp [hsMod], by wram_simp, by wram_simp [hj],
      by wram_simp; exact xor_lt_two_pow hrem_lt hsh_lt, by wram_simp [hbit_shr], ?_, hmem⟩
    wram_simp
    rw [polyOfCode_xor, map_add, hrem_mk, hsh_mk, polyOfCode_mod_two_pow_succ, htb,
      ite_eq_left rfl, mul_add, map_add, map_mul, map_mul, map_mul,
      mul_comm (AdjoinRoot.mk (polyOfCode g) (polyOfCode cur))
        (AdjoinRoot.mk (polyOfCode g) (Polynomial.X ^ j))]

private theorem mulMod_shift_half {w p g cur j : ℕ}
    (hg1 : 2 ^ p ≤ g) (hg2 : g < 2 ^ (p + 1)) (hfit : Fits w (2 ^ (p + 1)))
    {u : Data 20} (hu0 : u.regs rZero = 0) (hu1 : u.regs rOne = 1)
    (hu2W : u.regs rTwoW = 2 ^ p) (huMod : u.regs rMod = g) (huIdx : u.regs rIdx = j)
    (hsh_lt : u.regs rShift < 2 ^ p) (hlt : j < p)
    (hsh_mk : AdjoinRoot.mk (polyOfCode g) (polyOfCode (u.regs rShift)) =
      AdjoinRoot.mk (polyOfCode g) (Polynomial.X ^ j * polyOfCode cur)) :
    ∃ t, ExecWithin w mulModShiftCode u t 7 ∧
      t.regs rShift < 2 ^ p ∧
      AdjoinRoot.mk (polyOfCode g) (polyOfCode (t.regs rShift)) =
        AdjoinRoot.mk (polyOfCode g) (Polynomial.X ^ (j + 1) * polyOfCode cur) ∧
      t.regs rIdx = j + 1 ∧ t.mem = u.mem := by
  have hp_lt : p < 2 ^ p := Nat.lt_two_pow_self
  have h2p_le : 2 ^ p ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ p)
  have h2p1_eq : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
  have hsh_dbl_lt : u.regs rShift <<< 1 < 2 ^ (p + 1) := by
    rw [Nat.shiftLeft_eq, pow_one, h2p1_eq]; omega
  have hsh_dbl_mk :
      AdjoinRoot.mk (polyOfCode g) (polyOfCode (u.regs rShift <<< 1)) =
        AdjoinRoot.mk (polyOfCode g) (Polynomial.X ^ (j + 1) * polyOfCode cur) := by
    rw [polyOfCode_shiftLeft, pow_one, map_mul, hsh_mk, ← map_mul, ← mul_assoc, ← pow_succ']
  have hfit_sh_dbl : Fits w (u.regs rShift <<< 1) := hfit.of_le hsh_dbl_lt.le
  have hfit_and2 : Fits w ((u.regs rShift <<< 1) &&& 2 ^ p) :=
    hfit.of_le (Nat.and_le_right.trans h2p_le)
  have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  by_cases htop : (u.regs rShift <<< 1).testBit p = true
  · have hand_pos : 0 < (u.regs rShift <<< 1) &&& 2 ^ p := and_two_pow_pos_iff.mpr htop
    have hxor_lt : (u.regs rShift <<< 1) ^^^ g < 2 ^ p := by
      have := xor_shiftLeft_lt (k := p) (s := 0) (by simpa using hsh_dbl_lt)
        (by simpa using htop) hg1 hg2
      simpa using this
    have hfit_xor_sh : Fits w ((u.regs rShift <<< 1) ^^^ g) := hfit.of_le (hxor_lt.le.trans h2p_le)
    wram_exec [mulModShiftCode, hu0, hu1, hu2W, huMod, huIdx, hfit_sh_dbl, hfit_and2, hand_pos,
      hfit_xor_sh, hfit_j1]
    refine ⟨by wram_simp; exact hxor_lt, ?_, by wram_simp, rfl⟩
    wram_simp
    rw [polyOfCode_xor, map_add, AdjoinRoot.mk_self, add_zero, hsh_dbl_mk]
  · have htopF : (u.regs rShift <<< 1).testBit p = false := Bool.eq_false_iff.mpr htop
    have hand_zero : ¬(0 < (u.regs rShift <<< 1) &&& 2 ^ p) := by
      rw [and_two_pow_pos_iff]; exact htop
    have hsh_lt' : u.regs rShift <<< 1 < 2 ^ p := lt_two_pow_of_top_false hsh_dbl_lt htopF
    wram_exec [mulModShiftCode, hu0, hu1, hu2W, huIdx, hfit_sh_dbl, hfit_and2, hand_zero, hfit_j1]
    exact ⟨by wram_simp; exact hsh_lt', by wram_simp; exact hsh_dbl_mk, by wram_simp, rfl⟩

private theorem mulMod_step {w p g cur vx : ℕ} {mem0 : ℕ → ℕ}
    (hg1 : 2 ^ p ≤ g) (hg2 : g < 2 ^ (p + 1)) (hvx : vx < 2 ^ p) (hfit : Fits w (2 ^ (p + 1)))
    {s : Data 20} (hs : MulModInv p g cur vx mem0 (s.regs rIdx) s) (hlt : s.regs rIdx < p) :
    ∃ t, ExecWithin w (ram[ ⟪mulModRemCode⟫; ⟪mulModShiftCode⟫ ]) s t 14 ∧
      MulModInv p g cur vx mem0 (s.regs rIdx + 1) t ∧ t.regs rIdx = s.regs rIdx + 1 := by
  set j := s.regs rIdx with hj_def
  have hsh_lt := hs.2.2.2.2.2.2.2.2.1
  have hsh_mk := hs.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u, he1, hu0, hu1, huW, hu2W, huX, huMod, huSh, huIdx, huRem_lt, huBit, huRem_mk,
    huMem⟩ := mulMod_rem_half hvx hfit hs hj_def.symm
  obtain ⟨t, he2, htSh_lt, htSh_mk, htIdx, htMem⟩ :=
    mulMod_shift_half hg1 hg2 hfit hu0 hu1 hu2W huMod huIdx (huSh ▸ hsh_lt) hlt (huSh ▸ hsh_mk)
  have htRem : t.regs rRem = u.regs rRem := he2.regs_eq (by decide)
  refine ⟨t, (he1.seq he2).mono (by omega), ⟨by omega,
    (he2.regs_eq (by decide)).trans hu0, (he2.regs_eq (by decide)).trans hu1,
    (he2.regs_eq (by decide)).trans huW, (he2.regs_eq (by decide)).trans hu2W,
    (he2.regs_eq (by decide)).trans huX, (he2.regs_eq (by decide)).trans huMod,
    htRem.symm ▸ huRem_lt, htSh_lt,
    (he2.regs_eq (by decide)).trans huBit, htSh_mk,
    htRem.symm ▸ huRem_mk, htMem.trans huMem⟩, htIdx⟩

/-- `mulModCode` replaces `rFound` with `cur * vx (mod polyOfCode g)` in `16 * p + 12` steps. -/
theorem mulModCode_exec {w p g cur vx : ℕ} (x : Data 20)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (hW : x.regs rW = p)
    (hTwoW : x.regs rTwoW = 2 ^ p) (hX : x.regs rX = vx)
    (hMod : x.regs rMod = g) (hFound : x.regs rFound = cur)
    (hg1 : 2 ^ p ≤ g) (hg2 : g < 2 ^ (p + 1))
    (hcur : cur < 2 ^ p) (hvx : vx < 2 ^ p) (hfit : Fits w (2 ^ (p + 1))) :
    ∃ y, ExecWithin w mulModCode x y (16 * p + 12) ∧
      y.regs rW = p ∧ y.regs rX = vx ∧ y.regs rMod = g ∧
      y.regs rFound < 2 ^ p ∧
      AdjoinRoot.mk (polyOfCode g) (polyOfCode (y.regs rFound)) =
        AdjoinRoot.mk (polyOfCode g) (polyOfCode cur * polyOfCode vx) ∧
      y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  wram_exec [mulModCode, h0, hFound, hX]
  refine WP.name fun s₀ hs₀ => ?_
  have hInv0 : MulModInv p g cur vx x.mem (s₀.regs rIdx) s₀ := by
    subst hs₀
    refine ⟨by wram_simp; exact Nat.zero_le p, by wram_simp [h0], by wram_simp [h1],
      by wram_simp [hW], by wram_simp [hTwoW], by wram_simp [hX], by wram_simp [hMod],
      by wram_simp; exact Nat.two_pow_pos p, by wram_simp; exact hcur,
      by wram_simp; exact Nat.shiftRight_zero.symm,
      by wram_simp; rw [pow_zero, one_mul],
      by wram_simp; rw [pow_zero, Nat.mod_one, polyOfCode_zero, mul_zero], rfl⟩
  have hLe : s₀.regs rIdx ≤ p := by subst hs₀; wram_simp; exact Nat.zero_le p
  obtain ⟨s₂, hs2_ex, hs2_inv, _⟩ :=
    ExecWithin.loop_count (index := rIdx) (limit := rW) (MulModInv p g cur vx x.mem)
      (fun s hs => hs.2.2.2.1) (fun _ hs hlt => mulMod_step hg1 hg2 hvx hfit hs hlt) hLe hInv0
  refine WP.of_execWithin hs2_ex ?_
  obtain ⟨_, _, _, hs2_W, _, hs2_X, hs2_Mod, hs2_rem_lt, _, _, _, hs2_rem_mk, hs2_mem⟩ := hs2_inv
  rw [Nat.mod_eq_of_lt hvx] at hs2_rem_mk
  wram_exec
  exact ⟨by wram_simp [hs2_W], by wram_simp [hs2_X], by wram_simp [hs2_Mod],
    by wram_simp; exact hs2_rem_lt, by wram_simp; exact hs2_rem_mk, hs2_mem⟩

/-- `mulModInitCode` initializes constants and computes `cur * vx (mod polyOfCode g)` into `rFound`
in `16 * p + 16` steps. -/
theorem mulModInitCode_exec {w p g cur vx : ℕ} (x : Data 20)
    (hW : x.regs rW = p) (hX : x.regs rX = vx) (hMod : x.regs rMod = g)
    (hFound : x.regs rFound = cur)
    (hg1 : 2 ^ p ≤ g) (hg2 : g < 2 ^ (p + 1))
    (hcur : cur < 2 ^ p) (hvx : vx < 2 ^ p) (hfit : Fits w (2 ^ (p + 1))) :
    ∃ y, ExecWithin w mulModInitCode x y (16 * p + 16) ∧
      y.regs rW = p ∧ y.regs rX = vx ∧ y.regs rMod = g ∧
      y.regs rFound < 2 ^ p ∧
      AdjoinRoot.mk (polyOfCode g) (polyOfCode (y.regs rFound)) =
        AdjoinRoot.mk (polyOfCode g) (polyOfCode cur * polyOfCode vx) ∧
      y.mem = x.mem := by
  have h2p_lt : 2 ^ p < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p)
  have hf0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  have hf1 : Fits w 1 := hfit.of_le (by have := Nat.two_pow_pos (p + 1); omega)
  have hf2p : Fits w (2 ^ p) := hfit.of_le h2p_lt.le
  have hsh2p : 1 <<< p = 2 ^ p := by rw [Nat.shiftLeft_eq, one_mul]
  refine WP.exists_execWithin ?_
  wram_exec [mulModInitCode, hW, hf0, hf1, hsh2p, hf2p]
  wram_call (mulModCode_exec _ (by wram_simp) (by wram_simp) (by wram_simp [hW])
    (by wram_simp) (by wram_simp [hX]) (by wram_simp [hMod]) (by wram_simp [hFound])
    hg1 hg2 hcur hvx hfit) with y ⟨hyW, hyX, hyMod, hyF_lt, hyF_mk, hymem⟩
  exact ⟨by omega, hyW, hyX, hyMod, hyF_lt, hyF_mk, by wram_simp [hymem]⟩

/-! ### `parityDotCode` and `parityDotInitCode` execution specifications -/

private def ParityDotInv (p cur vy : ℕ) (mem0 : ℕ → ℕ) (j : ℕ) (s : Data 20) : Prop :=
  j ≤ p ∧ s.regs rOne = 1 ∧ s.regs rW = p ∧
  s.regs rBit = (cur &&& vy) >>> j ∧
  s.regs rRem =
    ((List.range j).foldl (fun acc t => acc ^^ (cur.testBit t && vy.testBit t)) false).toNat ∧
  s.mem = mem0

private theorem parityDot_step {w p cur vy : ℕ} {mem0 : ℕ → ℕ}
    (hcur : cur < 2 ^ p) (hfit : Fits w (2 ^ p))
    {s : Data 20} (hs : ParityDotInv p cur vy mem0 (s.regs rIdx) s) (hlt : s.regs rIdx < p) :
    ∃ t, ExecWithin w
        (ram[
          rTmp ← rBit &&& rOne;
          rRem ← rRem ^^^ rTmp;
          rBit ← rBit >>> rOne;
          rIdx ← rIdx + rOne
        ]) s t 4 ∧
      ParityDotInv p cur vy mem0 (s.regs rIdx + 1) t ∧ t.regs rIdx = s.regs rIdx + 1 := by
  obtain ⟨_, hs1, hsW, hbit_eq, hrem_eq, hmem⟩ := hs
  set j := s.regs rIdx with hj_def
  have hp_lt : p < 2 ^ p := Nat.lt_two_pow_self
  have hfit_1 : Fits w 1 := hfit.of_le (by have := Nat.two_pow_pos p; omega)
  have hbit_and : ((cur &&& vy) >>> j) &&& 1 = (cur.testBit j && vy.testBit j).toNat := by
    rw [and_one_eq_testBit_zero, Nat.testBit_shiftRight, Nat.add_zero, Nat.testBit_and]
  have hbit_shr : ((cur &&& vy) >>> j) >>> 1 = (cur &&& vy) >>> (j + 1) := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ, pow_zero, one_mul]
  have hxor_toNat (b₁ b₂ : Bool) : b₁.toNat ^^^ b₂.toNat = (b₁ ^^ b₂).toNat := by
    cases b₁ <;> cases b₂ <;> decide
  have hfit_and1 : Fits w (((cur &&& vy) >>> j) &&& 1) := hfit_1.of_le Nat.and_le_right
  have hfit_xor : Fits w (s.regs rRem ^^^ (((cur &&& vy) >>> j) &&& 1)) := by
    rw [hrem_eq, hbit_and, hxor_toNat]
    exact hfit_1.of_le (by cases (_ ^^ _) <;> decide)
  have hfit_shr : Fits w (((cur &&& vy) >>> j) >>> 1) := by
    rw [hbit_shr, Nat.shiftRight_eq_div_pow]
    exact hfit.of_le ((Nat.div_le_self _ _).trans (Nat.and_le_left.trans hcur.le))
  have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hbit_eq, hs1, ← hj_def, hfit_and1, hfit_xor, hfit_shr, hfit_j1]
  refine ⟨⟨by omega, by wram_simp [hs1], by wram_simp [hsW],
    by wram_simp [hbit_shr], ?_, hmem⟩, by wram_simp⟩
  wram_simp
  rw [hrem_eq, hbit_and, hxor_toNat, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- `parityDotCode` computes the mod-2 inner product of the low `p` bits of `cur` and `vy` into
`rRem` in `6 * p + 6` steps (hence `≤ 8 * p + 6`). -/
theorem parityDotCode_exec {w p cur vy : ℕ} (x : Data 20)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (hW : x.regs rW = p)
    (hFound : x.regs rFound = cur) (hY : x.regs rY = vy)
    (hcur : cur < 2 ^ p) (_hvy : vy < 2 ^ p) (hfit : Fits w (2 ^ p)) :
    ∃ y, ExecWithin w parityDotCode x y (6 * p + 6) ∧
      y.regs rRem =
        ((List.range p).foldl (fun acc t => acc ^^ (cur.testBit t && vy.testBit t)) false).toNat ∧
      y.mem = x.mem := by
  have hfit_and : Fits w (cur &&& vy) := hfit.of_le (Nat.and_le_left.trans hcur.le)
  refine WP.exists_execWithin ?_
  wram_exec [parityDotCode, hFound, hY, h0, hfit_and]
  refine WP.name fun s₀ hs₀ => ?_
  have hInv0 : ParityDotInv p cur vy x.mem (s₀.regs rIdx) s₀ := by
    subst hs₀
    exact ⟨by wram_simp; exact Nat.zero_le p, by wram_simp [h1], by wram_simp [hW],
      by wram_simp; exact Nat.shiftRight_zero.symm, by wram_simp; rfl, rfl⟩
  have hLe : s₀.regs rIdx ≤ p := by subst hs₀; wram_simp; exact Nat.zero_le p
  obtain ⟨y, hy_ex, hy_inv, _⟩ :=
    ExecWithin.loop_count (index := rIdx) (limit := rW) (ParityDotInv p cur vy x.mem)
      (fun s hs => hs.2.2.1) (fun _ hs hlt => parityDot_step hcur hfit hs hlt) hLe hInv0
  obtain ⟨_, _, _, _, hy_rem, hy_mem⟩ := hy_inv
  exact WP.of_execWithin hy_ex ⟨by subst hs₀; wram_simp; omega, hy_rem, hy_mem⟩

/-- `parityDotInitCode` initializes constants and computes the `BinaryField.equivBits` mod-2 inner
product into `rRem` in `7 * p + 10` steps. -/
theorem parityDotInitCode_exec {w p a b : ℕ} (x : Data 20)
    (hW : x.regs rW = p) (hF : x.regs rFound = a) (hY : x.regs rY = b)
    (hp : p ≠ 0) (ha : a < 2 ^ p) (hb : b < 2 ^ p) (hfit : Fits w (2 ^ p)) :
    ∃ y, ExecWithin w parityDotInitCode x y (7 * p + 10) ∧
      y.regs rRem =
        ((Cslib.BinaryField.equivBits hp ((Cslib.BinaryField.equivFin hp).symm ⟨a, ha⟩) ⬝ᵥ
          Cslib.BinaryField.equivBits hp ((Cslib.BinaryField.equivFin hp).symm ⟨b, hb⟩))).toNat ∧
      y.mem = x.mem := by
  have hf0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  have hf1 : Fits w 1 := hfit.of_le (Nat.two_pow_pos p)
  refine WP.exists_execWithin ?_
  wram_exec [parityDotInitCode, hf0, hf1]
  wram_call (parityDotCode_exec _ (by wram_simp) (by wram_simp) (by wram_simp [hW])
    (by wram_simp [hF]) (by wram_simp [hY]) ha hb hfit) with y ⟨hyRem, hymem⟩
  exact ⟨by omega, by rw [hyRem, dotProduct_equivBits_eq_foldl hp ha hb], by wram_simp [hymem]⟩

end Cslib.Algorithms.WordRAM.BinaryField
