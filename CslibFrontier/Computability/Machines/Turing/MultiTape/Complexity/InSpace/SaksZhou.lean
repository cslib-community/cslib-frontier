/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NisanGenerator
public import CslibFrontier.Probability.SaksZhou.Nisan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Recursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-bounded evaluation of the Saks–Zhou iteration

To evaluate the Saks–Zhou rounded powering iteration [SaksZhou1999] on a Turing machine within
space `O(r + n₂ (s + d))` ([Chattopadhyay and Liao, Lemma A.4][ChattopadhyayLiao2020];
[Hoza, Theorem A.3][Hoza2021]), the walk realizing each `d`-bit dyadic substochastic matrix on
`Fin N` must be explicit rather than chosen by `Fintype.equivOfCardEq`:

1. `Cslib.Probability.SaksZhou.shiftSeedOfNat` packs `NisanShiftSeed b k n₂ d` into a natural
   below `2 ^ (k * (3 * b - 1) + n₂ * d)`, enumerating all `(hs, z)` pairs bijectively
   (`countP_range_shiftSeedOfNat`).
2. `Cslib.Probability.SaksZhou.finWalkStep` and `Cslib.Probability.SaksZhou.finBitNisanPow` define
   the prefix-sum walk over `Fin N` reading the low `d` bits of each `b`-bit block, preserving the
   Saks–Zhou accuracy bound (`dens_snapIter_finBitNisanPow_far_le`).
3. `Cslib.Probability.SaksZhou.entryNat` computes the exact `2 ^ d`-scaled integer numerator of the
   `r`-th Saks–Zhou iterate (`entryNat_div_eq_snapIter`), and `entryNat_inSpace` certifies its
   evaluation on `Turing.MultiTapeTM` via `ComputableInSpace.recWith`, storing only `O(log N + m +
   d + s)` bits per stack frame while keeping the shared seed on the read-only input tape.

## Main definitions

* `Cslib.Probability.SaksZhou.shiftSeedOfNat`: `NisanShiftSeed` unpacked from the bits of a natural.
* `Cslib.Probability.SaksZhou.finWalkStep`, `Cslib.Probability.SaksZhou.finBitNisanPow`: explicit
  prefix-sum walk and Nisan-powered matrix operator on `Fin N`.
* `Cslib.Probability.SaksZhou.entryNat`: recursive integer evaluator of the `2 ^ d`-scaled Saks–Zhou
  matrix iterate.
* `Cslib.Probability.SaksZhou.encNatPair`: encoding of a vertex pair `ℕ × ℕ`.

## Main results

* `Cslib.Probability.SaksZhou.countP_range_shiftSeedOfNat`: naturals below
  `2 ^ (k * (3 * b - 1) + n₂ * d)` enumerate `NisanShiftSeed b k n₂ d` once each.
* `Cslib.Probability.SaksZhou.dens_snapIter_finBitNisanPow_far_le`: Saks–Zhou error bound for
  `finBitNisanPow`.
* `Cslib.Probability.SaksZhou.entryNat_le_two_pow`,
  `Cslib.Probability.SaksZhou.entryNat_div_eq_snapIter`: `entryNat` stays at most `2 ^ d` and its
  `2 ^ d` quotient equals `snapIter` of `finBitNisanPow`.
* `Cslib.Probability.SaksZhou.entryNat_inSpace`: `entryNat` is computable on `MultiTapeTM` within
  the seed space plus `(s + 1)` stack frames.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [M. Saks and S. Zhou, *BP_H SPACE(S) ⊆ DSPACE(S^{3/2})*][SaksZhou1999]: publisher copy not
  consulted.
* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020], arXiv v4, Appendix A.1
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021], Appendix A
-/

public section

namespace Cslib.Probability.SaksZhou

open Cslib.BitString Cslib.Crypto.PRG Cslib.Probability Finset Matrix

/-! ### Packing `NisanShiftSeed` in naturals -/

/-- The Saks–Zhou randomness `NisanShiftSeed b k n₂ d` held in the bits of `pNat`: the `n₂`
rounding shifts occupy bits `0, …, n₂ * d - 1` (`d` bits each), and the `k` Toeplitz hash seeds on
`b`-bit blocks occupy bits `n₂ * d` onward (`3 * b - 1` bits each). -/
def shiftSeedOfNat (b k n₂ d pNat : ℕ) : NisanShiftSeed b k n₂ d :=
  (fun ℓ => hashSeedOfNat b (pNat / 2 ^ (n₂ * d)) (ℓ * (3 * b - 1)),
    fun r => ⟨(pNat / 2 ^ (r * d)) % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩)

private theorem testBit_div_two_pow_eq (x a j : ℕ) :
    (x / 2 ^ a).testBit j = x.testBit (a + j) := by
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

private theorem shiftSeedOfNat_injOn (b k n₂ d : ℕ) :
    Set.InjOn (shiftSeedOfNat b k n₂ d) (Finset.range (2 ^ (k * (3 * b - 1) + n₂ * d))) := by
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hp₁ hp₂
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n₂ * d + k * (3 * b - 1)
  · by_cases hid : i < n₂ * d
    · have hd_pos : 0 < d := by
        rcases d with _ | d
        · simp at hid
        · omega
      have hr : i / d < n₂ := (Nat.div_lt_iff_lt_mul hd_pos).mpr hid
      have ht : i % d < d := Nat.mod_lt i hd_pos
      have hsh := congrArg Fin.val (congrFun (congrArg Prod.snd heq) ⟨i / d, hr⟩)
      simp only [shiftSeedOfNat] at hsh
      have hbit := congrArg (fun x => x.testBit (i % d)) hsh
      simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and,
        testBit_div_two_pow_eq] at hbit
      have hdiv := Nat.div_add_mod i d
      have hmul : i / d * d + i % d = i := by linarith
      simpa only [hmul] using hbit
    · have hlt : i - n₂ * d < k * (3 * b - 1) := by omega
      have hpos : 0 < 3 * b - 1 := by
        rcases b with _ | b
        · simp at hlt
        · omega
      set j := i - n₂ * d with hj
      set w := 3 * b - 1 with hw
      have hℓ : j / w < k := (Nat.div_lt_iff_lt_mul hpos).mpr hlt
      have hdm := Nat.div_add_mod j w
      have hr := Nat.mod_lt j hpos
      have hseed := congrFun (congrArg Prod.fst heq) ⟨j / w, hℓ⟩
      simp only [shiftSeedOfNat, hashSeedOfNat, Prod.mk.injEq, ← hw] at hseed
      have hmul := Nat.mul_comm (j / w) w
      by_cases hr' : j % w < b + b - 1
      · have hb1 := congrFun hseed.1 ⟨j % w, hr'⟩
        simp only [testBit_div_two_pow_eq] at hb1
        have hi' : n₂ * d + (j / w * w + j % w) = i := by omega
        simpa only [hi'] using hb1
      · have hb2 := congrFun hseed.2 ⟨j % w - (b + b - 1), by omega⟩
        simp only [testBit_div_two_pow_eq] at hb2
        have hi' : n₂ * d + (j / w * w + (b + b - 1) + (j % w - (b + b - 1))) = i := by omega
        simpa only [hi'] using hb2
  · have hle : 2 ^ (k * (3 * b - 1) + n₂ * d) ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (hp₁.trans_le hle), Nat.testBit_lt_two_pow (hp₂.trans_le hle)]

/-- **Packed seeds enumerate `NisanShiftSeed`**: counting naturals below
`2 ^ (k * (3 * b - 1) + n₂ * d)` whose unpacked seed satisfies `pred` equals the cardinality of the
filter on `NisanShiftSeed b k n₂ d`. -/
theorem countP_range_shiftSeedOfNat (b k n₂ d : ℕ) (pred : NisanShiftSeed b k n₂ d → Bool) :
    ((List.range (2 ^ (k * (3 * b - 1) + n₂ * d))).countP fun pNat =>
        pred (shiftSeedOfNat b k n₂ d pNat)) =
      (Finset.univ.filter fun p => pred p = true).card := by
  have himage : (Finset.range (2 ^ (k * (3 * b - 1) + n₂ * d))).image (shiftSeedOfNat b k n₂ d) =
      Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn (shiftSeedOfNat_injOn b k n₂ d), Finset.card_range,
        card_nisanShiftSeed])
  rw [← himage, Finset.filter_image, Finset.card_image_of_injOn
    ((shiftSeedOfNat_injOn b k n₂ d).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
    List.countP_eq_length_filter]
  simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range]

private theorem testBit_add_two_pow_mul {b x₀ hsNat : ℕ} (hx₀ : x₀ < 2 ^ b) (i : ℕ) :
    (x₀ + 2 ^ b * hsNat).testBit i =
      if i < b then x₀.testBit i else hsNat.testBit (i - b) := by
  have hrw : x₀ + 2 ^ b * hsNat = x₀ + hsNat * 2 ^ b := by ring
  split_ifs with hi
  · have hmod : (x₀ + 2 ^ b * hsNat) % 2 ^ b = x₀ := by
      rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx₀]
    have h1 := congrArg (fun n => n.testBit i) hmod
    simpa only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] using h1
  · have hdiv : (x₀ + 2 ^ b * hsNat) / 2 ^ b = hsNat := by
      rw [hrw, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hx₀, Nat.zero_add]
    have h1 := congrArg (fun n => n.testBit (i - b)) hdiv
    rw [testBit_div_two_pow_eq, Nat.add_sub_of_le (Nat.not_lt.mp hi)] at h1
    exact h1

private theorem seedOfNat_add_two_pow_mul (b k n₂ d pNat x₀ : ℕ) (hx₀ : x₀ < 2 ^ b) :
    Nisan.seedOfNat b k (x₀ + 2 ^ b * (pNat / 2 ^ (n₂ * d))) =
      ((fun i : Fin b => x₀.testBit i), (shiftSeedOfNat b k n₂ d pNat).1) := by
  ext i
  · dsimp only [Nisan.seedOfNat]
    rw [testBit_add_two_pow_mul hx₀, ite_eq_left i.isLt]
  · rename_i t
    simp only [Nisan.seedOfNat, shiftSeedOfNat, hashSeedOfNat]
    rw [testBit_add_two_pow_mul hx₀, ite_eq_right (by omega)]
    exact congrArg _ (by omega)
  · rename_i t
    simp only [Nisan.seedOfNat, shiftSeedOfNat, hashSeedOfNat]
    rw [testBit_add_two_pow_mul hx₀, ite_eq_right (by omega)]
    exact congrArg _ (by omega)

/-! ### Explicit prefix-sum walk on `Fin N` -/

private theorem testBit_foldr_range (g : ℕ → Bool) (n k : ℕ) :
    ((List.range n).foldr (fun i acc => 2 * acc + (g i).toNat) 0).testBit k =
      (decide (k < n) && g k) := by
  induction n generalizing g k with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, ← Nat.bit_val]
    cases k <;> simp [Nat.testBit_bit_succ, ih]

/-- The natural below `2 ^ d` formed from the low `d` bits of `x : BitString b` (zero-padded if
`b < d`). -/
private def lowBitsToNat {b : ℕ} (d : ℕ) (x : BitString b) : ℕ :=
  (List.range d).foldr (fun i acc => 2 * acc + (if h : i < b then x ⟨i, h⟩ else false).toNat) 0

private theorem testBit_lowBitsToNat {b : ℕ} (d : ℕ) (x : BitString b) (k : ℕ) :
    (lowBitsToNat d x).testBit k =
      (decide (k < d) && if h : k < b then x ⟨k, h⟩ else false) :=
  testBit_foldr_range _ d k

private theorem lowBitsToNat_lt {b : ℕ} (d : ℕ) (x : BitString b) : lowBitsToNat d x < 2 ^ d :=
  Nat.lt_pow_two_of_testBit _ fun k hk => by
    simp [testBit_lowBitsToNat, Nat.not_lt.mpr hk]

private def lowSplitEquiv {d b : ℕ} (hdb : d ≤ b) :
    BitString b ≃ Fin (2 ^ d) × BitString (b - d) where
  toFun x := (⟨lowBitsToNat d x, lowBitsToNat_lt d x⟩,
    fun j => x ⟨d + j, by have := j.isLt; omega⟩)
  invFun p i := if hi : i.val < d then p.1.val.testBit i.val
    else p.2 ⟨i.val - d, by have := i.isLt; omega⟩
  left_inv x := funext fun i => by
    dsimp only
    split_ifs with hi
    · rw [testBit_lowBitsToNat, decide_eq_true hi, Bool.true_and, dite_eq_left i.isLt]
    · exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨r, y⟩
    ext k
    · refine Nat.eq_of_testBit_eq fun k => ?_
      rw [testBit_lowBitsToNat]
      by_cases hk : k < d
      · have hkb : k < b := hk.trans_le hdb
        simp [hk, hkb]
      · have hr : r.val.testBit k = false :=
          Nat.testBit_lt_two_pow (r.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
        simp [hk, hr]
    · dsimp only
      rw [dite_eq_right (by omega)]
      exact congrArg y (Fin.ext (by dsimp only; omega))

private theorem card_filter_lowBitsToNat_eq {d b : ℕ} (hdb : d ≤ b) {r : ℕ} (hr : r < 2 ^ d) :
    #{x : BitString b | lowBitsToNat d x = r} = 2 ^ (b - d) := by
  rw [Finset.card_filter, ← (lowSplitEquiv hdb).symm.sum_comp, Fintype.sum_prod_type]
  have hkey (q : Fin (2 ^ d)) (y : BitString (b - d)) :
      lowBitsToNat d ((lowSplitEquiv hdb).symm (q, y)) = q.val :=
    congrArg (fun p => p.1.val) ((lowSplitEquiv hdb).apply_symm_apply (q, y))
  simp only [hkey]
  rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin (2 ^ d))
    (fun q _ hq => Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hq (Fin.ext h)))
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Tail-recursive prefix-sum scan: starting at index `v ≤ N` with cumulative weight `cum`, returns
the first `j` in `[v, N)` where `r < cum + ∑_{i ∈ [v, j]} w i`, or `none` if none exists. -/
private def prefixStepAux (w : ℕ → ℕ) (N r v cum : ℕ) : Option ℕ :=
  if _ : v < N then
    if r < cum + w v then some v
    else prefixStepAux w N r (v + 1) (cum + w v)
  else none
termination_by N - v

private theorem prefixStepAux_of_ge (w : ℕ → ℕ) {N r v cum : ℕ} (hv : N ≤ v) :
    prefixStepAux w N r v cum = none := by
  rw [prefixStepAux, dite_eq_right (Nat.not_lt.mpr hv)]

private theorem prefixStepAux_of_lt (w : ℕ → ℕ) {N r v cum : ℕ} (hv : v < N) :
    prefixStepAux w N r v cum =
      if r < cum + w v then some v else prefixStepAux w N r (v + 1) (cum + w v) := by
  rw [prefixStepAux, dite_eq_left hv]

private theorem prefixStepAux_eq_some_iff (w : ℕ → ℕ) (N r : ℕ) :
    ∀ {v cum j : ℕ}, v ≤ N → cum ≤ r →
      (prefixStepAux w N r v cum = some j ↔
        v ≤ j ∧ j < N ∧ cum + ∑ i ∈ Finset.Ico v j, w i ≤ r ∧
          r < cum + ∑ i ∈ Finset.Ico v j, w i + w j) := by
  intro v
  induction hrem : N - v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    intro cum j hvN hcum
    by_cases hv : v < N
    · rw [prefixStepAux_of_lt w hv]
      split_ifs with hlt
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl
          simp only [le_refl, hv, Finset.Ico_self, Finset.sum_empty, add_zero, hcum, hlt, and_self]
        · rintro ⟨hvj, _, hle, _⟩
          by_contra hne
          have hvlt : v < j := by omega
          have hmem : v ∈ Finset.Ico v j := Finset.mem_Ico.mpr ⟨le_rfl, hvlt⟩
          have hwv : w v ≤ ∑ i ∈ Finset.Ico v j, w i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          omega
      · have hcum' : cum + w v ≤ r := Nat.not_lt.mp hlt
        have hIco : Finset.Ico v (v + 1) = {v} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [ih (N - (v + 1)) (by omega) rfl (by omega) hcum']
        constructor
        · rintro ⟨hv1, hjN, hle, hlt'⟩
          have hsum : w v + ∑ i ∈ Finset.Ico (v + 1) j, w i = ∑ i ∈ Finset.Ico v j, w i := by
            have heq := Finset.sum_Ico_consecutive w (Nat.le_succ v) hv1
            rwa [hIco, Finset.sum_singleton] at heq
          exact ⟨by omega, hjN, by omega, by omega⟩
        · rintro ⟨hvj, hjN, hle, hlt'⟩
          have hv1 : v + 1 ≤ j := by
            by_contra h
            obtain rfl : j = v := by omega
            simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hlt'
            omega
          have hsum : w v + ∑ i ∈ Finset.Ico (v + 1) j, w i = ∑ i ∈ Finset.Ico v j, w i := by
            have heq := Finset.sum_Ico_consecutive w (Nat.le_succ v) hv1
            rwa [hIco, Finset.sum_singleton] at heq
          exact ⟨hv1, hjN, by omega, by omega⟩
    · obtain rfl : v = N := by omega
      rw [prefixStepAux_of_ge w le_rfl]
      simp only [reduceCtorEq, false_iff]
      omega

private theorem prefixStepAux_zero_eq_some_iff (w : ℕ → ℕ) (N r j : ℕ) :
    prefixStepAux w N r 0 0 = some j ↔
      j < N ∧ ∑ i ∈ Finset.range j, w i ≤ r ∧ r < ∑ i ∈ Finset.range j, w i + w j := by
  rw [prefixStepAux_eq_some_iff w N r (Nat.zero_le N) (Nat.zero_le r)]
  simp only [Nat.zero_le, true_and, zero_add, Nat.Ico_zero_eq_range]

/-- Explicit prefix-sum walk step on `Option (Fin N)` driven by the low `d` bits of
`x : BitString b`: `none` is an absorbing sink, and from `some u` the values `r ∈ [0, 2 ^ d)` are
partitioned into consecutive intervals of length `⌊A u v * 2 ^ d⌋₊` for `v = 0, …, N - 1`. -/
noncomputable def finWalkStep {N b : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    Option (Fin N) → BitString b → Option (Fin N)
  | none, _ => none
  | some u, x =>
    match prefixStepAux (fun j => if h : j < N then ⌊A u ⟨j, h⟩ * 2 ^ d⌋₊ else 0)
        N (lowBitsToNat d x) 0 0 with
    | some j => if h : j < N then some ⟨j, h⟩ else none
    | none => none

@[simp] theorem finWalkStep_none {N b : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (x : BitString b) : finWalkStep d A none x = none := by
  rw [finWalkStep]

private theorem foldl_finWalkStep_none {N b : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (l : List (BitString b)) : l.foldl (finWalkStep d A) none = none := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, finWalkStep_none, ih]

private theorem finWalkStep_some_eq_some_iff {N b : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (u v : Fin N) (x : BitString b) :
    finWalkStep d A (some u) x = some v ↔
      (∑ j ∈ Finset.range v.val, if h : j < N then ⌊A u ⟨j, h⟩ * 2 ^ d⌋₊ else 0) ≤
        lowBitsToNat d x ∧
      lowBitsToNat d x <
        (∑ j ∈ Finset.range v.val, if h : j < N then ⌊A u ⟨j, h⟩ * 2 ^ d⌋₊ else 0) +
          ⌊A u v * 2 ^ d⌋₊ := by
  rw [finWalkStep]
  rcases hp : prefixStepAux (fun j => if h : j < N then ⌊A u ⟨j, h⟩ * 2 ^ d⌋₊ else 0)
      N (lowBitsToNat d x) 0 0 with _ | j
  · simp only [reduceCtorEq, false_iff]
    intro h
    have hsome : prefixStepAux (fun j => if h : j < N then ⌊A u ⟨j, h⟩ * 2 ^ d⌋₊ else 0)
        N (lowBitsToNat d x) 0 0 = some v.val := by
      rw [prefixStepAux_zero_eq_some_iff]
      exact ⟨v.isLt, h.1, by simpa only [dite_eq_left v.isLt] using h.2⟩
    rw [hp] at hsome
    cases hsome
  · rw [prefixStepAux_zero_eq_some_iff] at hp
    obtain ⟨hjN, hle, hlt⟩ := hp
    dsimp only
    rw [dite_eq_left hjN, Option.some.injEq, Fin.ext_iff]
    constructor
    · rintro rfl
      exact ⟨hle, by simpa only [dite_eq_left v.isLt] using hlt⟩
    · intro hv
      by_contra hne
      rcases lt_trichotomy j v.val with hlt_jv | h_eq | hgt_jv
      · have hmem : j ∈ Finset.range v.val := Finset.mem_range.mpr hlt_jv
        have hsub : Finset.range j ∪ {j} ⊆ Finset.range v.val := by
          intro t ht
          rcases Finset.mem_union.mp ht with ht' | ht'
          · exact Finset.mem_range.mpr ((Finset.mem_range.mp ht').trans hlt_jv)
          · rw [Finset.mem_singleton.mp ht']
            exact hmem
        have hsum_le := Finset.sum_le_sum_of_subset
          (f := fun t => if h : t < N then ⌊A u ⟨t, h⟩ * 2 ^ d⌋₊ else 0) hsub
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self),
          Finset.sum_singleton] at hsum_le
        omega
      · exact hne h_eq
      · have hmem : v.val ∈ Finset.range j := Finset.mem_range.mpr hgt_jv
        have hsub : Finset.range v.val ∪ {v.val} ⊆ Finset.range j := by
          intro t ht
          rcases Finset.mem_union.mp ht with ht' | ht'
          · exact Finset.mem_range.mpr ((Finset.mem_range.mp ht').trans hgt_jv)
          · rw [Finset.mem_singleton.mp ht']
            exact hmem
        have hsum_le := Finset.sum_le_sum_of_subset
          (f := fun t => if h : t < N then ⌊A u ⟨t, h⟩ * 2 ^ d⌋₊ else 0) hsub
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self),
          Finset.sum_singleton, dite_eq_left v.isLt, Fin.eta] at hsum_le
        omega

private theorem card_finWalkStep_eq {N b d : ℕ} (hdb : d ≤ b) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsDyadicSubstochastic d A) (u v : Fin N) :
    (#{x : BitString b | finWalkStep d A (some u) x = some v} : ℝ) =
      A u v * Fintype.card (BitString b) := by
  let w : ℕ → ℕ := fun j => if h : j < N then ⌊A u ⟨j, h⟩ * 2 ^ d⌋₊ else 0
  have hfloor_eq (z : Fin N) : (⌊A u z * 2 ^ d⌋₊ : ℝ) = A u z * 2 ^ d := by
    obtain ⟨k, hk⟩ := hA.dyadic u z
    have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hmul : A u z * 2 ^ d = k := by rw [hk, div_mul_cancel₀ _ h2]
    rw [hmul, Nat.floor_natCast]
  have htot : ∑ j ∈ Finset.range N, w j ≤ 2 ^ d := by
    have hlhs : (∑ j ∈ Finset.range N, w j : ℝ) = ∑ z : Fin N, (w z.val : ℝ) :=
      (Fin.sum_univ_eq_sum_range (fun j => (w j : ℝ)) N).symm
    have hsum_eq : (∑ j ∈ Finset.range N, w j : ℝ) = ∑ z : Fin N, A u z * 2 ^ d := by
      rw [hlhs]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [w, dite_eq_left z.isLt, Fin.eta, hfloor_eq z]
    have hle_real : (∑ j ∈ Finset.range N, w j : ℝ) ≤ (2 ^ d : ℕ) := by
      rw [hsum_eq, ← Finset.sum_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc (∑ z : Fin N, A u z) * 2 ^ d ≤ 1 * 2 ^ d :=
            mul_le_mul_of_nonneg_right (hA.sum_le_one u) (by positivity)
        _ = 2 ^ d := one_mul _
    exact_mod_cast hle_real
  set S := ∑ j ∈ Finset.range v.val, w j
  have hSW : S + ⌊A u v * 2 ^ d⌋₊ ≤ 2 ^ d := by
    have hsub : Finset.range v.val ∪ {v.val} ⊆ Finset.range N := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht' | ht'
      · exact Finset.mem_range.mpr ((Finset.mem_range.mp ht').trans v.isLt)
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.mem_range.mpr v.isLt
    have hle := (Finset.sum_le_sum_of_subset hsub).trans htot
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self),
      Finset.sum_singleton] at hle
    simpa only [S, w, dite_eq_left v.isLt] using hle
  have hpart : ({x : BitString b | finWalkStep d A (some u) x = some v} : Finset _) =
      (Finset.Ico S (S + ⌊A u v * 2 ^ d⌋₊)).biUnion fun r =>
        {x : BitString b | lowBitsToNat d x = r} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico,
      finWalkStep_some_eq_some_iff]
    exact ⟨fun h => ⟨lowBitsToNat d x, h, rfl⟩, fun ⟨r, hr, hrx⟩ => hrx ▸ hr⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico S (S + ⌊A u v * 2 ^ d⌋₊) : Set ℕ)
      fun r => ({x : BitString b | lowBitsToNat d x = r} : Finset _) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hx₁.symm.trans hx₂
  have hcard_nat : #{x : BitString b | finWalkStep d A (some u) x = some v} =
      ⌊A u v * 2 ^ d⌋₊ * 2 ^ (b - d) := by
    rw [hpart, Finset.card_biUnion hdisj]
    have hcongr : ∀ r ∈ Finset.Ico S (S + ⌊A u v * 2 ^ d⌋₊),
        #{x : BitString b | lowBitsToNat d x = r} = 2 ^ (b - d) := fun r hr =>
      card_filter_lowBitsToNat_eq hdb ((Finset.mem_Ico.mp hr).2.trans_le hSW)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, smul_eq_mul]
  have hb_card : (Fintype.card (BitString b) : ℝ) = (2 : ℝ) ^ d * 2 ^ (b - d) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_add, Nat.add_sub_of_le hdb]
  rw [hcard_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hfloor_eq v, hb_card]
  ring

private theorem card_foldl_finWalkStep_succ {N b : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (s t : Option (Fin N)) (m : ℕ) :
    #{u : Fin (m + 1) → BitString b | (List.ofFn u).foldl (finWalkStep d A) s = t} =
      ∑ s' : Option (Fin N), #{x : BitString b | finWalkStep d A s x = s'} *
        #{u : Fin m → BitString b | (List.ofFn u).foldl (finWalkStep d A) s' = t} := by
  have key (x : BitString b) (u : Fin m → BitString b) :
      (List.ofFn (Fin.consEquiv (fun _ => BitString b) (x, u))).foldl (finWalkStep d A) s =
        (List.ofFn u).foldl (finWalkStep d A) (finWalkStep d A s x) := by
    rw [Fin.consEquiv_apply, List.ofFn_succ, List.foldl_cons, Fin.cons_zero]
    simp only [Fin.cons_succ]
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => BitString b).sum_comp, Fintype.sum_prod_type]
  simp only [key, ← Finset.card_filter]
  refine (Finset.sum_fiberwise' Finset.univ (finWalkStep d A s) fun s' =>
    #{u : Fin m → BitString b | (List.ofFn u).foldl (finWalkStep d A) s' = t}).symm.trans ?_
  simp only [Finset.sum_const, smul_eq_mul]

private theorem dens_foldl_finWalkStep_eq {N b d : ℕ} (hdb : d ≤ b) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsDyadicSubstochastic d A) (m : ℕ) (u v : Fin N) :
    (Finset.dens {u_seq : Fin m → BitString b |
      (List.ofFn u_seq).foldl (finWalkStep d A) (some u) = some v} : ℝ) = (A ^ m) u v := by
  have hcard : ∀ t (i : Fin N),
      (#{u_seq : Fin t → BitString b |
        (List.ofFn u_seq).foldl (finWalkStep d A) (some i) = some v} : ℝ) =
        (A ^ t) i v * (Fintype.card (BitString b) : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro i
      simp [Matrix.one_apply, eq_comm, apply_ite]
    | succ t ih =>
      intro i
      have hnone : #{u_seq : Fin t → BitString b |
          (List.ofFn u_seq).foldl (finWalkStep d A) none = some v} = 0 := by
        simp [foldl_finWalkStep_none]
      rw [card_foldl_finWalkStep_succ, Nat.cast_sum, Fintype.sum_option, hnone, mul_zero,
        Nat.cast_zero, zero_add, pow_succ' A t, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.cast_mul, card_finWalkStep_eq hdb hA, ih l]
      ring
  have hX : (Fintype.card (BitString b) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcard_fn : (Fintype.card (Fin m → BitString b) : ℝ) =
      (Fintype.card (BitString b) : ℝ) ^ m := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcard m u, hcard_fn,
    mul_div_cancel_right₀ _ (pow_ne_zero m hX)]

/-- Approximate `(2 ^ k)`-th power of a matrix `A` on `Fin N` using Toeplitz-Nisan blocks on
`b`-bit strings and the explicit prefix-sum walk `finWalkStep d A`. -/
noncomputable def finBitNisanPow {N : ℕ} (b d k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (hs : Fin k → ToeplitzSeed b) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u v =>
    (Finset.dens {x : BitString b |
      (List.ofFn (Nisan.blocks toeplitzHash k x hs)).foldl (finWalkStep d A) (some u) =
        some v} : ℝ)

@[simp] theorem finBitNisanPow_apply {N : ℕ} (b d k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ)
    (hs : Fin k → ToeplitzSeed b) (u v : Fin N) :
    finBitNisanPow b d k A hs u v =
      (Finset.dens {x : BitString b |
        (List.ofFn (Nisan.blocks toeplitzHash k x hs)).foldl (finWalkStep d A) (some u) =
          some v} : ℝ) := by
  rw [finBitNisanPow, Matrix.of_apply]

private theorem foldlIdx_const_step {α β : Type*} (f : α → β → α) (l : List β) (s : α) (t : ℕ) :
    l.foldlIdx (fun _ => f) s t = l.foldl f s := by
  induction l generalizing s t with
  | nil => rfl
  | cons x l ih => simp only [List.foldlIdx_cons, List.foldl_cons, ih]

private theorem dens_entryFarSet_finBitNisanPow_le {N b d : ℕ} (hdb : d ≤ b) (k : ℕ)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsDyadicSubstochastic d A) {ε : ℝ} (hε : 0 < ε) :
    ((entryFarSet ε (finBitNisanPow b d k A) (A ^ 2 ^ k)).dens : ℝ) ≤
      (N + 1) * ((2 ^ k - 1) * (N + 1) / √(Fintype.card (BitString b))) / ε := by
  let δ : ℕ → Option (Fin N) → BitString b → Option (Fin N) := fun _ => finWalkStep d A
  let bad : Finset (Fin k → ToeplitzSeed b) :=
    {hs : Fin k → ToeplitzSeed b | ∃ s : Option (Fin N), ε < ∑ s' : Option (Fin N),
      |(Finset.dens {x : BitString b |
          (List.ofFn (Nisan.blocks toeplitzHash k x hs)).foldlIdx δ s = s'} : ℝ) -
        Finset.dens {u : Fin (2 ^ k) → BitString b | (List.ofFn u).foldlIdx δ s = s'}|}
  have hsub : entryFarSet ε (finBitNisanPow b d k A) (A ^ 2 ^ k) ⊆ bad := fun hs hhs => by
    obtain ⟨u, v, huv⟩ := mem_entryFarSet.1 hhs
    rw [finBitNisanPow_apply, ← dens_foldl_finWalkStep_eq hdb hA (2 ^ k) u v] at huv
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, some u, huv.trans_le ?_⟩
    refine (le_of_eq ?_).trans (Finset.single_le_sum (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (some v)))
    simp only [δ, foldlIdx_const_step]
  calc ((entryFarSet ε (finBitNisanPow b d k A) (A ^ 2 ^ k)).dens : ℝ)
      ≤ (bad.dens : ℝ) := NNRat.cast_le.2 (Finset.dens_le_dens hsub)
    _ ≤ Fintype.card (Option (Fin N)) *
          ((2 ^ k - 1) * Fintype.card (Option (Fin N)) / √(Fintype.card (BitString b))) / ε :=
        Nisan.dens_hashSeeds_far_le isPairwiseIndependentHash_toeplitzHash_bool δ k hε
    _ = (N + 1) * ((2 ^ k - 1) * (N + 1) / √(Fintype.card (BitString b))) / ε := by
        rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- **Saks–Zhou iteration with `finBitNisanPow`**: for a `d`-bit dyadic substochastic matrix `M` on
`Fin N` with `d ≤ 2 * m` and `1 ≤ k`, when `(N + 1) * ((2 ^ k - 1) * (N + 1) / 2 ^ m) ≤ ε ^ 2`, all
but an `n₂ * (ε + N ^ 2 * (2 ^ d * ε + 2 ^ (-d)))` fraction of `NisanShiftSeed (2 * m) k n₂ d`
pairs produce a matrix whose every row sums within `2 ^ (k * n₂) * N * 2 ^ (1 - d)` of
`M ^ (2 ^ (k * n₂))`. -/
theorem dens_snapIter_finBitNisanPow_far_le {N : ℕ} (d m k n₂ : ℕ) (hk : 1 ≤ k) (hdm : d ≤ 2 * m)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsDyadicSubstochastic d M) {ε : ℝ} (hε : 0 < ε)
    (herr : (N + 1 : ℝ) * ((2 ^ k - 1) * (N + 1) / 2 ^ m) ≤ ε ^ 2) :
    ((rowFarSet ((2 : ℝ) ^ (k * n₂) * (N * (2 / 2 ^ d)))
        (fun p : NisanShiftSeed (2 * m) k n₂ d =>
          snapIter d (fun A => finBitNisanPow (2 * m) d k A p.1) M n₂ p.2)
        (M ^ 2 ^ (k * n₂))).dens : ℝ) ≤
      n₂ * (ε + N ^ 2 * (2 ^ d * ε + (2 ^ d)⁻¹)) := by
  have hn₁ : 2 ≤ 2 ^ k := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) hk)
  have hsqrt : √(Fintype.card (BitString (2 * m)) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm, pow_mul]
    exact Real.sqrt_sq (by positivity)
  have hpow (A : Matrix (Fin N) (Fin N) ℝ) (hA : A = M ∨ IsDyadicSubstochastic d A) :
      ((entryFarSet ε (finBitNisanPow (2 * m) d k A) (A ^ 2 ^ k)).dens : ℝ) ≤ ε := by
    have hdy : IsDyadicSubstochastic d A := hA.elim (fun h => h ▸ hM) id
    refine (dens_entryFarSet_finBitNisanPow_le hdm k hdy hε).trans ?_
    rw [hsqrt]
    exact (div_le_iff₀ hε).2 (by simpa only [sq] using herr)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using
    dens_snapIter_far_le_of_two_le d n₂ hn₁ (finBitNisanPow (2 * m) d k) hM.nonneg hM.sum_le_one
      hε.le hpow

/-! ### Exact integer evaluator of `snapIter` -/

/-- The natural below `2 ^ d` formed from the low `d` bits of block `idx` of Nisan's generator on
packed seed `z` (`Nisan.bitGeneratorNat b k z (idx * b + i)` for `i < d`). -/
private def blockLowNat (b k d z idx : ℕ) : ℕ :=
  (List.range d).foldr
    (fun i acc => 2 * acc + (Nisan.bitGeneratorNat b k z (idx * b + i)).toNat) 0

private theorem blockLowNat_lt (b k d z idx : ℕ) : blockLowNat b k d z idx < 2 ^ d :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    simp [blockLowNat, testBit_foldr_range, Nat.not_lt.mpr hi]

private theorem testBit_blockLowNat_of_lt {d i : ℕ} (b k z idx : ℕ) (hi : i < d) :
    (blockLowNat b k d z idx).testBit i = Nisan.bitGeneratorNat b k z (idx * b + i) := by
  simp [blockLowNat, testBit_foldr_range, hi]

private theorem blockLowNat_eq_lowBitsToNat {b k n₂ d pNat x₀ idx : ℕ} (hdb : d ≤ b)
    (hx₀ : x₀ < 2 ^ b) (hidx : idx < 2 ^ k) :
    blockLowNat b k d (x₀ + 2 ^ b * (pNat / 2 ^ (n₂ * d))) idx =
      lowBitsToNat d (Nisan.blocks toeplitzHash k (fun i => x₀.testBit i)
        (shiftSeedOfNat b k n₂ d pNat).1 ⟨idx, hidx⟩) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < d
  · have hib : i < b := hi.trans_le hdb
    have hj : idx * b + i < 2 ^ k * b := by
      calc idx * b + i < idx * b + b := Nat.add_lt_add_left hib _
        _ = (idx + 1) * b := by ring
        _ ≤ 2 ^ k * b := Nat.mul_le_mul_right b hidx
    have hsymm : finProdFinEquiv.symm (⟨idx * b + i, hj⟩ : Fin (2 ^ k * b)) =
        (⟨idx, hidx⟩, ⟨i, hib⟩) := by
      rw [Equiv.symm_apply_eq, Fin.ext_iff, finProdFinEquiv_apply_val]
      dsimp only
      ring
    rw [testBit_blockLowNat_of_lt b k _ idx hi, testBit_lowBitsToNat, decide_eq_true hi,
      Bool.true_and, dite_eq_left hib, Nisan.bitGeneratorNat_eq _ _ _ _ hj,
      seedOfNat_add_two_pow_mul b k n₂ d pNat x₀ hx₀, Nisan.bitGenerator_apply,
      blocksEquiv_symm_apply, hsymm]
  · rw [Nat.testBit_lt_two_pow
        ((blockLowNat_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow
        ((lowBitsToNat_lt _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]

/-- Walk of `2 ^ s` steps from `some u` driven by `blockLowNat b s d (x₀ + 2 ^ b * hsNat) idx`
under integer weight table `w`. -/
private def walkNat (w : ℕ → ℕ → ℕ) (N b s d hsNat x₀ u : ℕ) : Option ℕ :=
  (List.range (2 ^ s)).foldl (fun cur idx =>
    match cur with
    | none => none
    | some q => prefixStepAux (w q) N (blockLowNat b s d (x₀ + 2 ^ b * hsNat) idx) 0 0) (some u)

/-- Count of initial blocks `x₀ < 2 ^ b` for which `walkNat` moves `u` to `some v`. -/
private def powCountNat (w : ℕ → ℕ → ℕ) (N b s d hsNat u v : ℕ) : ℕ :=
  (List.range (2 ^ b)).countP fun x₀ => decide (walkNat w N b s d hsNat x₀ u = some v)

/-- Exact `2 ^ d`-scaled integer numerator of `snap d (count / 2 ^ (2 * m)) shift`. -/
private def snapNat (d m count shift : ℕ) : ℕ :=
  (count * 2 ^ d - shift * 2 ^ (2 * m - d)) / 2 ^ (2 * m)

/-- Recursive integer evaluator of the `(u, v)` entry of the `r`-th Saks–Zhou iterate, scaled by
`2 ^ d`. -/
def entryNat (w₀ : ℕ → ℕ → ℕ) (N d m s pNat : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, v => w₀ u v
  | r + 1, u, v =>
    snapNat d m
      (powCountNat (entryNat w₀ N d m s pNat r) N (2 * m) s d (pNat / 2 ^ (s * d)) u v)
      ((pNat / 2 ^ (r * d)) % 2 ^ d)

/-- Every `entryNat` value is bounded by `2 ^ d` whenever the base weights `w₀` are. -/
theorem entryNat_le_two_pow {w₀ : ℕ → ℕ → ℕ} {N d m s pNat : ℕ}
    (hw₀ : ∀ u v, w₀ u v ≤ 2 ^ d) :
    ∀ r u v, entryNat w₀ N d m s pNat r u v ≤ 2 ^ d
  | 0, u, v => hw₀ u v
  | r + 1, u, v => by
    dsimp only [entryNat, snapNat]
    have hc : powCountNat (entryNat w₀ N d m s pNat r) N (2 * m) s d (pNat / 2 ^ (s * d)) u v ≤
        2 ^ (2 * m) :=
      (List.countP_le_length).trans_eq (List.length_range)
    have hmul : (powCountNat (entryNat w₀ N d m s pNat r) N (2 * m) s d (pNat / 2 ^ (s * d)) u v *
          2 ^ d - (pNat / 2 ^ (r * d)) % 2 ^ d * 2 ^ (2 * m - d)) ≤ 2 ^ (2 * m) * 2 ^ d :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul_right (2 ^ d) hc)
    exact (Nat.div_le_div_right hmul).trans_eq
      (Nat.mul_div_right (2 ^ d) (Nat.two_pow_pos (2 * m)))

private theorem snapNat_div_eq_snap {d m : ℕ} (hdm : d ≤ 2 * m) (C : ℕ) (y : Fin (2 ^ d)) :
    (snapNat d m C y.val : ℝ) / 2 ^ d = snap d ((C : ℝ) / 2 ^ (2 * m)) y := by
  rw [snap_def, snapNat]
  have hpow : (2 : ℝ) ^ (2 * m) = 2 ^ d * 2 ^ (2 * m - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdm]
  have harg : (C : ℝ) / 2 ^ (2 * m) * 2 ^ d - (y : ℝ) / 2 ^ d =
      ((C * 2 ^ d : ℝ) - (y.val * 2 ^ (2 * m - d) : ℝ)) / 2 ^ (2 * m) := by
    rw [hpow]; field_simp
  rw [harg]
  rcases lt_or_ge (C * 2 ^ d) (y.val * 2 ^ (2 * m - d)) with hlt | hge
  · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.zero_div, Nat.cast_zero, zero_div]
    have hneg : ((C * 2 ^ d : ℝ) - (y.val * 2 ^ (2 * m - d) : ℝ)) / 2 ^ (2 * m) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.2 (by exact_mod_cast hlt)) (by positivity)
    have hfl : ⌊((C * 2 ^ d : ℝ) - (y.val * 2 ^ (2 * m - d) : ℝ)) / 2 ^ (2 * m)⌋ < 0 :=
      Int.floor_lt.2 (by simpa only [Int.cast_zero] using hneg)
    exact (max_eq_right
      (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hfl.le) (by positivity))).symm
  · set D : ℕ := C * 2 ^ d - y.val * 2 ^ (2 * m - d) with hD
    set Q : ℕ := 2 ^ (2 * m) with hQ_def
    have hsub_cast : (C * 2 ^ d : ℝ) - (y.val * 2 ^ (2 * m - d) : ℝ) = (D : ℝ) := by
      rw [hD, Nat.cast_sub hge]
      push_cast
      rfl
    have hQ_pos : 0 < Q := hQ_def ▸ Nat.two_pow_pos (2 * m)
    have hfl : ⌊(D : ℝ) / (Q : ℝ)⌋ = (D / Q : ℕ) := by
      refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
      · rw [Int.cast_natCast, le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self D Q
      · rw [Int.cast_natCast, div_lt_iff₀ (by positivity)]
        have hdm_mod := Nat.div_add_mod D Q
        have hlt_mod : D % Q < Q := Nat.mod_lt D hQ_pos
        have hlt_nat : D < (D / Q + 1) * Q := by
          calc D = Q * (D / Q) + D % Q := hdm_mod.symm
            _ < Q * (D / Q) + Q := Nat.add_lt_add_left hlt_mod _
            _ = (D / Q + 1) * Q := by ring
        exact_mod_cast hlt_nat
    have hQ : ((2 : ℝ) ^ (2 * m)) = (Q : ℝ) := by simp only [hQ_def, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsub_cast, hQ, hfl, Int.cast_natCast, max_eq_left (by positivity)]

private theorem bitsOfNat_injOn (b : ℕ) :
    Set.InjOn (fun x₀ : ℕ => (fun i : Fin b => x₀.testBit i)) (Finset.range (2 ^ b)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hx₁ hx₂
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < b
  · exact congrFun heq ⟨i, hi⟩
  · have hle : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (hx₁.trans_le hle), Nat.testBit_lt_two_pow (hx₂.trans_le hle)]

private theorem countP_range_bitsOfNat (b : ℕ) (pred : BitString b → Bool) :
    ((List.range (2 ^ b)).countP fun x₀ => pred (fun i => x₀.testBit i)) =
      (Finset.univ.filter fun x => pred x = true).card := by
  have himage : (Finset.range (2 ^ b)).image (fun x₀ : ℕ => (fun i : Fin b => x₀.testBit i)) =
      Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn (bitsOfNat_injOn b), Finset.card_range,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  rw [← himage, Finset.filter_image, Finset.card_image_of_injOn
    ((bitsOfNat_injOn b).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
    List.countP_eq_length_filter]
  simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range]

/-- **`entryNat` computes `snapIter` of `finBitNisanPow` exactly**: when `d ≤ 2 * m`, `r ≤ s`, and
`M u v = w₀ u v / 2 ^ d` is substochastic on `Fin N`, `entryNat w₀ N d m s pNat r u v / 2 ^ d` is
the `(u, v)` entry of the `r`-th Saks–Zhou iterate on `shiftSeedOfNat (2 * m) s s d pNat`. -/
theorem entryNat_div_eq_snapIter {N : ℕ} {w₀ : ℕ → ℕ → ℕ} {d m s pNat : ℕ} (hdm : d ≤ 2 * m)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ u v : Fin N, M u v = (w₀ u.val v.val : ℝ) / 2 ^ d)
    {r : ℕ} (hr : r ≤ s) (u v : Fin N) :
    (entryNat w₀ N d m s pNat r u.val v.val : ℝ) / 2 ^ d =
      snapIter d (fun A => finBitNisanPow (2 * m) d s A (shiftSeedOfNat (2 * m) s s d pNat).1) M
        r (fun i => (shiftSeedOfNat (2 * m) s s d pNat).2 ⟨i.val, i.isLt.trans_le hr⟩) u v := by
  induction r generalizing u v with
  | zero =>
    rw [entryNat, snapIter_zero]
    exact (hM u v).symm
  | succ r ih_r =>
    let p := shiftSeedOfNat (2 * m) s s d pNat
    let z_r : Fin r → Fin (2 ^ d) := fun i => p.2 ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le hr)⟩
    let A := snapIter d (fun B => finBitNisanPow (2 * m) d s B p.1) M r z_r
    have ih := fun q y : Fin N => ih_r (Nat.le_of_succ_le hr) q y
    have hfloor (q y : Fin N) : ⌊A q y * 2 ^ d⌋₊ = entryNat w₀ N d m s pNat r q.val y.val := by
      have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
      have heq : A q y * 2 ^ d = (entryNat w₀ N d m s pNat r q.val y.val : ℝ) := by
        dsimp only [A, p, z_r]
        rw [← ih q y, div_mul_cancel₀ _ h2]
      rw [heq, Nat.floor_natCast]
    have hwalk (x₀ : ℕ) (hx₀ : x₀ < 2 ^ (2 * m)) :
        walkNat (entryNat w₀ N d m s pNat r) N (2 * m) s d (pNat / 2 ^ (s * d)) x₀ u.val =
          Option.map Fin.val
            ((List.ofFn (Nisan.blocks toeplitzHash s (fun i => x₀.testBit i) p.1)).foldl
              (finWalkStep d A) (some u)) := by
      let blk := Nisan.blocks toeplitzHash s (fun i => x₀.testBit i) p.1
      have hrange : List.range (2 ^ s) = (List.finRange (2 ^ s)).map Fin.val :=
        (List.ext_getElem (by simp) fun _ _ _ => by simp).symm
      rw [walkNat, hrange, List.ofFn_eq_map, List.foldl_map, List.foldl_map]
      have hstep (st : Option (Fin N)) (idx : Fin (2 ^ s)) :
          (match Option.map Fin.val st with
            | none => none
            | some q =>
              prefixStepAux (entryNat w₀ N d m s pNat r q) N
                (blockLowNat (2 * m) s d (x₀ + 2 ^ (2 * m) * (pNat / 2 ^ (s * d))) idx.val) 0 0) =
            Option.map Fin.val (finWalkStep d A st (blk idx)) := by
        cases st with
        | none => rfl
        | some q =>
          dsimp only [Option.map, finWalkStep]
          rw [blockLowNat_eq_lowBitsToNat hdm hx₀ idx.isLt]
          have hfn : (fun j => if h : j < N then ⌊A q ⟨j, h⟩ * 2 ^ d⌋₊ else 0) =
              fun j => if h : j < N then entryNat w₀ N d m s pNat r q.val j else 0 :=
            funext fun j => by split_ifs with hj <;> [exact hfloor q ⟨j, hj⟩; rfl]
          have hpre : prefixStepAux (entryNat w₀ N d m s pNat r q.val) N
              (lowBitsToNat d (blk idx)) 0 0 =
              prefixStepAux (fun j => if h : j < N then entryNat w₀ N d m s pNat r q.val j else 0)
                N (lowBitsToNat d (blk idx)) 0 0 := by
            suffices ∀ v cum, v ≤ N →
                prefixStepAux (entryNat w₀ N d m s pNat r q.val) N (lowBitsToNat d (blk idx))
                  v cum =
                prefixStepAux (fun j => if h : j < N then entryNat w₀ N d m s pNat r q.val j else 0)
                  N (lowBitsToNat d (blk idx)) v cum from this 0 0 (Nat.zero_le N)
            intro v
            induction hrem : N - v using Nat.strong_induction_on generalizing v with
            | _ k ihp =>
              intro cum hvN
              by_cases hv : v < N
              · rw [prefixStepAux_of_lt _ hv, prefixStepAux_of_lt _ hv, dite_eq_left hv]
                split_ifs with hlt
                · rfl
                · exact ihp (N - (v + 1)) (by omega) (v + 1) rfl
                    (cum + entryNat w₀ N d m s pNat r q.val v) (by omega)
              · rw [prefixStepAux_of_ge _ (Nat.not_lt.mp hv),
                  prefixStepAux_of_ge _ (Nat.not_lt.mp hv)]
          rw [hfn, hpre]
          rcases hp : prefixStepAux
            (fun j => if h : j < N then entryNat w₀ N d m s pNat r q.val j else 0) N
            (lowBitsToNat d (blk idx)) 0 0 with _ | j
          · rfl
          · have hjN : j < N := ((prefixStepAux_zero_eq_some_iff _ _ _ _).mp hp).1
            dsimp only
            rw [dite_eq_left hjN]
      suffices ∀ (l : List (Fin (2 ^ s))) (st : Option (Fin N)),
          l.foldl (fun cur idx => match cur with
            | none => none
            | some q =>
              prefixStepAux (entryNat w₀ N d m s pNat r q) N
                (blockLowNat (2 * m) s d (x₀ + 2 ^ (2 * m) * (pNat / 2 ^ (s * d))) idx.val) 0 0)
            (Option.map Fin.val st) =
          Option.map Fin.val (l.foldl (fun cur idx => finWalkStep d A cur (blk idx)) st) from
        this (List.finRange (2 ^ s)) (some u)
      intro l
      induction l with
      | nil => intro _; rfl
      | cons idx l ihl => intro st; rw [List.foldl_cons, List.foldl_cons, hstep st idx, ihl]
    have hcount : (powCountNat (entryNat w₀ N d m s pNat r) N (2 * m) s d (pNat / 2 ^ (s * d))
          u.val v.val : ℝ) / 2 ^ (2 * m) = finBitNisanPow (2 * m) d s A p.1 u v := by
      have hpred : powCountNat (entryNat w₀ N d m s pNat r) N (2 * m) s d (pNat / 2 ^ (s * d))
            u.val v.val =
          ((List.range (2 ^ (2 * m))).countP fun x₀ => decide
            ((List.ofFn (Nisan.blocks toeplitzHash s (fun i => x₀.testBit i) p.1)).foldl
              (finWalkStep d A) (some u) = some v)) := by
        rw [powCountNat, List.countP_congr]
        intro x₀ hx₀
        rw [hwalk x₀ (List.mem_range.mp hx₀)]
        cases (List.ofFn (Nisan.blocks toeplitzHash s (fun i => x₀.testBit i) p.1)).foldl
            (finWalkStep d A) (some u) with
        | none => rfl
        | some y => simp only [Option.map, Option.some.injEq, Fin.ext_iff]
      rw [hpred, countP_range_bitsOfNat (2 * m) (fun x => decide
        ((List.ofFn (Nisan.blocks toeplitzHash s x p.1)).foldl (finWalkStep d A) (some u) =
          some v)), finBitNisanPow_apply, Finset.dens, NNRat.cast_div, NNRat.cast_natCast,
        NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      congr 2
    have hshift : (⟨(pNat / 2 ^ (r * d)) % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩ : Fin (2 ^ d)) =
        p.2 ⟨r, by omega⟩ := rfl
    rw [entryNat,
      snapNat_div_eq_snap hdm _ ⟨(pNat / 2 ^ (r * d)) % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩,
      hcount, hshift, snapIter_succ, snapMatrix_apply]
    rfl

/-! ### `MultiTapeTM` workspace certification via `ComputableInSpace.recWith` -/

section Space

open Turing Turing.MultiTapeTM ComputableInSpace

/-- Framed pair of binary natural vertex indices `(u, v)`. -/
abbrev encNatPair : ℕ × ℕ ↪ List Bool := encProd encNat encNat

private structure BlockLowArgs where
  b : ℕ
  k : ℕ
  d : ℕ
  z : ℕ
  idx : ℕ

private enc_structure encBlockLowArgs : BlockLowArgs logspace where
  b : encNat, k : encNat, d : encNat, z : encNat, idx : encNat

private structure LowLoopState where
  args : BlockLowArgs
  rem : ℕ
  acc : ℕ

private instance : Inhabited LowLoopState := ⟨⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩⟩

private enc_structure encLowLoopState : LowLoopState where
  args : encBlockLowArgs, rem : encNat, acc : encNat

private def lowLoopStep (s : LowLoopState) : LowLoopState :=
  ⟨s.args, s.rem - 1,
    if 0 < s.rem then
      2 * s.acc + (Nisan.bitGeneratorNat s.args.b s.args.k s.args.z
        (s.args.idx * s.args.b + (s.rem - 1))).toNat
    else s.acc⟩

private theorem div_two_pow_step (m k : ℕ) :
    m / 2 ^ k = 2 * (m / 2 ^ (k + 1)) + (m.testBit k).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize m / 2 ^ k = q
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h] <;> omega

private theorem iterate_lowLoopStep (q : BlockLowArgs) (j : ℕ) (hj : j ≤ q.d) :
    lowLoopStep^[j] ⟨q, q.d, 0⟩ =
      ⟨q, q.d - j, blockLowNat q.b q.k q.d q.z q.idx / 2 ^ (q.d - j)⟩ := by
  induction j with
  | zero =>
    simp [Nat.div_eq_of_lt (blockLowNat_lt _ _ _ _ _)]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
    have hpos : 0 < q.d - j := by omega
    simp only [lowLoopStep, hpos, ↓reduceIte, LowLoopState.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    rw [← testBit_blockLowNat_of_lt q.b q.k q.z q.idx (by omega : q.d - j - 1 < q.d),
      show q.d - (j + 1) = q.d - j - 1 by omega,
      div_two_pow_step _ (q.d - j - 1),
      show q.d - j - 1 + 1 = q.d - j by omega]

private theorem lowLoopStep_inSpace :
    ComputableInSpace lowLoopStep encLowLoopState encLowLoopState
      fun s => (encLowLoopState s).length := by
  have h := budget_id (BigOLe.refl fun s => (encLowLoopState s).length)
  have ha := encLowLoopState_args_budget h
  have hrem := encLowLoopState_rem_budget h
  have hacc := encLowLoopState_acc_budget h
  have hb := encBlockLowArgs_b_budget ha
  have hk := encBlockLowArgs_k_budget ha
  have hz := encBlockLowArgs_z_budget ha
  have hidx := encBlockLowArgs_idx_budget ha
  have hbit := budget_comp_linear Nisan.computableInSpace_bitGeneratorNat
    (Nisan.encNisanBitArgs_mk_budget hb hk hz
      (budget_natAdd (budget_natMul hidx hb) (budget_natPred hrem)))
  have hnext := budget_natAdd (budget_natMul (budget_const 2) hacc) (budget_finite Bool.toNat hbit)
  exact (encLowLoopState_mk_budget ha (budget_natPred hrem)
    (budget_ite (budget_natLt (budget_const 0) hrem) hnext hacc)).of_enc_eq fun s => by
      simp only [lowLoopStep, decide_eq_true_eq]

private theorem blockLowNat_inSpace :
    ComputableInSpace (fun q : BlockLowArgs => blockLowNat q.b q.k q.d q.z q.idx)
      encBlockLowArgs encNat fun q => q.d + (encBlockLowArgs q).length := by
  let B (q : BlockLowArgs) := q.d + (encBlockLowArgs q).length + 1
  have hin : (fun q : BlockLowArgs => (encBlockLowArgs q).length) ≼
      fun q => q.d + (encBlockLowArgs q).length :=
    .of_le fun _ => Nat.le_add_left _ _
  have hq := budget_id hin
  have hd := encBlockLowArgs_d_budget hq
  have hinit := encLowLoopState_mk_budget hq hd (budget_const (encB := encNat) 0)
  have hstate (q : BlockLowArgs) (j : ℕ) (hj : j ≤ q.d) :
      (encLowLoopState (lowLoopStep^[j] ⟨q, q.d, 0⟩)).length ≤ 8 * B q := by
    rw [iterate_lowLoopStep q j hj]
    have h1 := length_encNat_mono (Nat.sub_le q.d j)
    have h2 : (encNat (blockLowNat q.b q.k q.d q.z q.idx / 2 ^ (q.d - j))).length ≤ q.d :=
      (length_encNat_mono (Nat.div_le_self _ _)).trans
        (length_encNat_le_of_lt_two_pow (blockLowNat_lt _ _ _ _ _))
    have h3 := encBlockLowArgs_d_length_le q
    simp only [encLowLoopState_apply, encLowLoopStateFields, length_encProd, B]
    omega
  have hloop := budget_iterate hd hinit lowLoopStep_inSpace hstate
    (.of_le_linear 8 8 fun q => by dsimp only [B]; omega)
  exact (encLowLoopState_acc_budget hloop).of_enc_eq fun q => by
    rw [iterate_lowLoopStep q q.d le_rfl, Nat.sub_self, pow_zero, Nat.div_one]

private structure IterParams where
  vbound : ℕ
  d : ℕ
  m : ℕ
  s : ℕ

private enc_structure encIterParams : IterParams logspace where
  vbound : encNat, d : encNat, m : encNat, s : encNat

private structure IterFrame where
  params : IterParams
  lvl : ℕ
  u : ℕ
  v : ℕ
  x0 : ℕ
  count : ℕ
  idx : ℕ
  cur : ℕ
  y : ℕ
  cum : ℕ

private enc_structure encIterFrame : IterFrame logspace where
  params : encIterParams, lvl : encNat, u : encNat, v : encNat, x0 : encNat,
  count : encNat, idx : encNat, cur : encNat, y : encNat, cum : encNat

private abbrev encIterConfig : IterFrame × Option ℕ ↪ List Bool :=
  encProd encIterFrame (encOption encNat)

private def mkChildFrame (P : IterParams) (lvl u v : ℕ) : IterFrame :=
  ⟨P, lvl, u, v, 0, 0, 0, 0, 0, 0⟩

private def iterBody {γ : Type} (w₀ : (ℕ × ℕ) × γ → ℕ) (pNat : γ → ℕ)
    (inp : (IterFrame × Option ℕ) × γ) : (IterFrame × IterFrame) ⊕ ℕ :=
  let f := inp.1.1
  let o := inp.1.2
  let g := inp.2
  let P := f.params
  if decide (f.lvl = 0) then .inr (w₀ ((f.u, f.v), g))
  else if decide (P.vbound = 0) then .inr 0
  else
    let r := f.lvl - 1
    let b := 2 * P.m
    let pVal := pNat g
    let hsNat := pVal / 2 ^ (P.s * P.d)
    let shift := (pVal / 2 ^ (min r P.s * P.d)) % 2 ^ P.d
    if o.isSome then
      let w := o.getD 0
      let rem := blockLowNat b P.s P.d (f.x0 + 2 ^ b * hsNat) f.idx
      if decide (rem < f.cum + w) then
        if decide (f.idx + 1 < 2 ^ P.s) then
          .inl (⟨P, f.lvl, f.u, f.v, f.x0, f.count, f.idx + 1, f.y, 0, 0⟩,
            mkChildFrame P r f.y 0)
        else
          let count1 := f.count + if decide (f.y = f.v) then 1 else 0
          if decide (f.x0 + 1 < 2 ^ b) then
            .inl (⟨P, f.lvl, f.u, f.v, f.x0 + 1, count1, 0, f.u, 0, 0⟩,
              mkChildFrame P r f.u 0)
          else .inr (snapNat P.d P.m count1 shift)
      else
        if decide (f.y + 1 < P.vbound) then
          .inl (⟨P, f.lvl, f.u, f.v, f.x0, f.count, f.idx, f.cur, f.y + 1, f.cum + w⟩,
            mkChildFrame P r f.cur (f.y + 1))
        else if decide (f.x0 + 1 < 2 ^ b) then
          .inl (⟨P, f.lvl, f.u, f.v, f.x0 + 1, f.count, 0, f.u, 0, 0⟩,
            mkChildFrame P r f.u 0)
        else .inr (snapNat P.d P.m f.count shift)
    else
      .inl (⟨P, f.lvl, f.u, f.v, 0, 0, 0, f.u, 0, 0⟩, mkChildFrame P r f.u 0)

private def iterBodyBudget {γ : Type} (encG : γ ↪ List Bool) (S_seed S_base : γ → ℕ)
    (inp : (IterFrame × Option ℕ) × γ) : ℕ :=
  let P := inp.1.1.params
  (encIterConfig inp.1).length + S_seed inp.2 + S_base inp.2 + Nat.log2 (encG inp.2).length +
    P.d + 2 * P.m + P.s + P.s * P.d + 1

private theorem twoPow_inIterBudget {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {e : α → ℕ} (he : ComputableInSpace e encIn encNat Bs) (hle : ∀ x, e x ≤ Bs x) :
    ComputableInSpace (fun x => 2 ^ e x) encIn encNat Bs :=
  budget_natPow_variable (budget_const 2) he
    (.of_le_linear 4 4 fun x => by
      have h2 : (encNat 2).length = 2 := rfl
      have hlen := length_encNat_le_self (e x)
      have hx := hle x
      rw [h2]; omega)

private theorem iterBody_inSpace {γ : Type} {encG : γ ↪ List Bool}
    {w₀ : (ℕ × ℕ) × γ → ℕ} {pNat : γ → ℕ} {S_seed S_base : γ → ℕ}
    (hw₀ : ComputableInSpace w₀ (encProd encNatPair encG) encNat
      fun p => (encNatPair p.1).length + S_base p.2)
    (hpNat : ComputableInSpace pNat encG encNat S_seed) :
    ComputableInSpace (iterBody w₀ pNat) (encProd encIterConfig encG)
      (encSum (encProd encIterFrame encIterFrame) encNat)
      (iterBodyBudget encG S_seed S_base) := by
  let Bs := iterBodyBudget encG S_seed S_base
  have hc : ComputableInSpace (fun inp : (IterFrame × Option ℕ) × γ => inp.1)
      (encProd encIterConfig encG) encIterConfig Bs :=
    ((ComputableInLogSpace.fst encIterConfig encG).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun inp => by
        dsimp only [Bs, iterBodyBudget]; omega
  have hf := hc.fst'
  have ho := hc.snd'
  have hP := encIterFrame_params_budget hf
  have hN := encIterParams_vbound_budget hP
  have hd := encIterParams_d_budget hP
  have hm := encIterParams_m_budget hP
  have hs := encIterParams_s_budget hP
  have hlvl := encIterFrame_lvl_budget hf
  have hu := encIterFrame_u_budget hf
  have hv := encIterFrame_v_budget hf
  have hx0 := encIterFrame_x0_budget hf
  have hcount := encIterFrame_count_budget hf
  have hidx := encIterFrame_idx_budget hf
  have hcur := encIterFrame_cur_budget hf
  have hy := encIterFrame_y_budget hf
  have hcum := encIterFrame_cum_budget hf
  have hconst {β : Type} (encB : β ↪ List Bool) (b : β) :
      ComputableInSpace (fun _ : (IterFrame × Option ℕ) × γ => b)
        (encProd encIterConfig encG) encB Bs :=
    budget_const b
  have hzero := hconst encNat 0
  have hone := hconst encNat 1
  -- base weight `w₀ ((f.u, f.v), g)`
  have hw₀_proj : ComputableInLogSpace
      (fun inp : (IterFrame × Option ℕ) × γ => ((inp.1.1.u, inp.1.1.v), inp.2))
      (encProd encIterConfig encG) (encProd encNatPair encG) := by fun_prop
  have hw₀_call : ComputableInSpace
      (fun inp : (IterFrame × Option ℕ) × γ => w₀ ((inp.1.1.u, inp.1.1.v), inp.2))
      (encProd encIterConfig encG) encNat Bs :=
    (hw₀.comp_logSpace hw₀_proj).weaken ⟨6, fun inp => by
      have hlp := log2_length_encProd_le encIterConfig encG inp
      have hlog_c : Nat.log2 (encIterConfig inp.1).length ≤ (encIterConfig inp.1).length :=
        Nat.log2_le_self _
      have hu_le := encIterFrame_u_length_le inp.1.1
      have hv_le := encIterFrame_v_length_le inp.1.1
      have hf_le : (encIterFrame inp.1.1).length ≤ (encIterConfig inp.1).length := by
        simp only [encIterConfig, length_encProd]; omega
      dsimp only [encNatPair, Bs, iterBodyBudget] at hlp ⊢
      rw [length_encProd]
      dsimp only
      omega⟩
  -- seed `pNat g`
  have hpVal : ComputableInSpace (fun inp : (IterFrame × Option ℕ) × γ => pNat inp.2)
      (encProd encIterConfig encG) encNat Bs :=
    (hpNat.comp_logSpace (ComputableInLogSpace.snd encIterConfig encG)).weaken ⟨6, fun inp => by
      have hlp := log2_length_encProd_le encIterConfig encG inp
      have hlog_c : Nat.log2 (encIterConfig inp.1).length ≤ (encIterConfig inp.1).length :=
        Nat.log2_le_self _
      dsimp only [Bs, iterBodyBudget] at hlp ⊢
      omega⟩
  -- arithmetic pieces
  have hr := budget_natPred hlvl
  have hb := budget_natMul (hconst encNat 2) hm
  have hpow_sd := twoPow_inIterBudget (budget_natMul hs hd) fun inp => by
    dsimp only [Bs, iterBodyBudget]; omega
  have hpow_rd := twoPow_inIterBudget (budget_natMul (budget_natMin hr hs) hd) fun inp => by
    have hle : min (inp.1.1.lvl - 1) inp.1.1.params.s * inp.1.1.params.d ≤
        inp.1.1.params.s * inp.1.1.params.d :=
      Nat.mul_le_mul_right _ (min_le_right _ _)
    dsimp only [Bs, iterBodyBudget]; omega
  have hpow_d := twoPow_inIterBudget hd fun inp => by dsimp only [Bs, iterBodyBudget]; omega
  have hpow_b := twoPow_inIterBudget hb fun inp => by dsimp only [Bs, iterBodyBudget]; omega
  have hpow_s := twoPow_inIterBudget hs fun inp => by dsimp only [Bs, iterBodyBudget]; omega
  have hpow_bmd := twoPow_inIterBudget (budget_natSub hb hd) fun inp => by
    dsimp only [Bs, iterBodyBudget]; omega
  have hhsNat := budget_natDiv hpVal hpow_sd
  have hshift := budget_natMod (budget_natDiv hpVal hpow_rd) hpow_d
  have hw := budget_optionGetD 0 ho
  have hz_arg := budget_natAdd hx0 (budget_natMul hpow_b hhsNat)
  have hblkArgs := encBlockLowArgs_mk_budget hb hs hd hz_arg hidx
  obtain ⟨cBlk, hcBlk⟩ := hblkArgs.length_le
  have hrem := budget_comp blockLowNat_inSpace hblkArgs
    ⟨cBlk + 1, fun inp => by
      have hb_len := hcBlk inp
      have : (cBlk + 1) * (Bs inp + 1) = cBlk * (Bs inp + 1) + (Bs inp + 1) := by ring
      dsimp only [Bs, iterBodyBudget] at hb_len this ⊢
      omega⟩
  have hchild (u' v' : ((IterFrame × Option ℕ) × γ) → ℕ)
      (hu' : ComputableInSpace u' (encProd encIterConfig encG) encNat Bs)
      (hv' : ComputableInSpace v' (encProd encIterConfig encG) encNat Bs) :
      ComputableInSpace (fun inp => mkChildFrame inp.1.1.params (inp.1.1.lvl - 1) (u' inp)
          (v' inp))
        (encProd encIterConfig encG) encIterFrame Bs :=
    encIterFrame_mk_budget hP hr hu' hv' hzero hzero hzero hzero hzero hzero
  have hsnap (cnt : ((IterFrame × Option ℕ) × γ) → ℕ)
      (hcnt : ComputableInSpace cnt (encProd encIterConfig encG) encNat Bs) :
      ComputableInSpace (fun inp => snapNat inp.1.1.params.d inp.1.1.params.m (cnt inp)
          ((pNat inp.2 / 2 ^ (min (inp.1.1.lvl - 1) inp.1.1.params.s * inp.1.1.params.d)) %
            2 ^ inp.1.1.params.d))
        (encProd encIterConfig encG) encNat Bs :=
    budget_natDiv
      (budget_natSub (budget_natMul hcnt hpow_d) (budget_natMul hshift hpow_bmd))
      hpow_b
  have hcount1 := budget_natAdd hcount (budget_ite (budget_natEq hy hv) hone hzero)
  have hidx1 := budget_natAdd hidx hone
  have hx01 := budget_natAdd hx0 hone
  have hy1 := budget_natAdd hy hone
  have hcumw := budget_natAdd hcum hw
  have hcaseA := budget_ite (budget_natLt hidx1 hpow_s)
    (budget_sumInl (encC := encNat) (budget_prod
      (encIterFrame_mk_budget hP hlvl hu hv hx0 hcount hidx1 hy hzero hzero)
      (hchild (fun inp => inp.1.1.y) (fun _ => 0) hy hzero)))
    (budget_ite (budget_natLt hx01 hpow_b)
      (budget_sumInl (encC := encNat) (budget_prod
        (encIterFrame_mk_budget hP hlvl hu hv hx01 hcount1 hzero hu hzero hzero)
        (hchild (fun inp => inp.1.1.u) (fun _ => 0) hu hzero)))
      (budget_sumInr (encB := encProd encIterFrame encIterFrame) (hsnap _ hcount1)))
  have hcaseB := budget_ite (budget_natLt hy1 hN)
    (budget_sumInl (encC := encNat) (budget_prod
      (encIterFrame_mk_budget hP hlvl hu hv hx0 hcount hidx hcur hy1 hcumw)
      (hchild (fun inp => inp.1.1.cur) (fun inp => inp.1.1.y + 1) hcur hy1)))
    (budget_ite (budget_natLt hx01 hpow_b)
      (budget_sumInl (encC := encNat) (budget_prod
        (encIterFrame_mk_budget hP hlvl hu hv hx01 hcount hzero hu hzero hzero)
        (hchild (fun inp => inp.1.1.u) (fun _ => 0) hu hzero)))
      (budget_sumInr (encB := encProd encIterFrame encIterFrame) (hsnap _ hcount)))
  have hfresh := budget_sumInl (encC := encNat) (budget_prod
    (encIterFrame_mk_budget hP hlvl hu hv hzero hzero hzero hu hzero hzero)
    (hchild (fun inp => inp.1.1.u) (fun _ => 0) hu hzero))
  exact (budget_ite (budget_natIsZero hlvl)
    (budget_sumInr (encB := encProd encIterFrame encIterFrame) hw₀_call)
    (budget_ite (budget_natIsZero hN)
      (budget_sumInr (encB := encProd encIterFrame encIterFrame) hzero)
      (budget_ite (budget_optionIsSome ho)
        (budget_ite (budget_natLt hrem hcumw) hcaseA hcaseB)
        hfresh))).of_enc_eq fun _ => rfl

private def walkFrom (W : ℕ → ℕ → ℕ) (N b s d hsNat x0 idx : ℕ) (st : Option ℕ) : Option ℕ :=
  ((List.range (2 ^ s)).drop idx).foldl (fun cur i =>
    match cur with
    | none => none
    | some q => prefixStepAux (W q) N (blockLowNat b s d (x0 + 2 ^ b * hsNat) i) 0 0) st

private theorem walkFrom_none (W : ℕ → ℕ → ℕ) (N b s d hsNat x0 idx : ℕ) :
    walkFrom W N b s d hsNat x0 idx none = none := by
  unfold walkFrom
  generalize (List.range (2 ^ s)).drop idx = l
  induction l with
  | nil => rfl
  | cons _ l ih => exact ih

private theorem drop_range_cons {L i : ℕ} (hi : i < L) :
    (List.range L).drop i = i :: (List.range L).drop (i + 1) := by
  have hi' : i < (List.range L).length := by simpa only [List.length_range] using hi
  rw [List.drop_eq_getElem_cons hi', List.getElem_range]

private theorem walkFrom_of_lt (W : ℕ → ℕ → ℕ) (N b s d hsNat x0 idx q : ℕ) (hidx : idx < 2 ^ s) :
    walkFrom W N b s d hsNat x0 idx (some q) =
      walkFrom W N b s d hsNat x0 (idx + 1)
        (prefixStepAux (W q) N (blockLowNat b s d (x0 + 2 ^ b * hsNat) idx) 0 0) := by
  unfold walkFrom
  rw [drop_range_cons hidx, List.foldl_cons]

private theorem walkFrom_of_ge (W : ℕ → ℕ → ℕ) (N b s d hsNat x0 idx : ℕ) (st : Option ℕ)
    (hidx : 2 ^ s ≤ idx) : walkFrom W N b s d hsNat x0 idx st = st := by
  unfold walkFrom
  rw [List.drop_eq_nil_of_le (by simpa only [List.length_range] using hidx), List.foldl_nil]

private def countFrom (W : ℕ → ℕ → ℕ) (N b s d hsNat u v x0 count : ℕ) : ℕ :=
  count + ((List.range (2 ^ b)).drop x0).countP fun x =>
    decide (walkNat W N b s d hsNat x u = some v)

private theorem countFrom_of_lt (W : ℕ → ℕ → ℕ) (N b s d hsNat u v x0 count : ℕ)
    (hx0 : x0 < 2 ^ b) :
    countFrom W N b s d hsNat u v x0 count =
      countFrom W N b s d hsNat u v (x0 + 1)
        (count + if decide (walkNat W N b s d hsNat x0 u = some v) then 1 else 0) := by
  unfold countFrom
  rw [drop_range_cons hx0, List.countP_cons]
  cases decide (walkNat W N b s d hsNat x0 u = some v)
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

private theorem countFrom_zero (W : ℕ → ℕ → ℕ) (N b s d hsNat u v : ℕ) :
    countFrom W N b s d hsNat u v 0 0 = powCountNat W N b s d hsNat u v := by
  simp [countFrom, powCountNat]

private theorem walkFrom_zero (W : ℕ → ℕ → ℕ) (N b s d hsNat x0 q : ℕ) :
    walkFrom W N b s d hsNat x0 0 (some q) = walkNat W N b s d hsNat x0 q := by
  simp [walkFrom, walkNat]

private theorem countFrom_of_ge (W : ℕ → ℕ → ℕ) (N b s d hsNat u v x0 count : ℕ)
    (hx0 : 2 ^ b ≤ x0) : countFrom W N b s d hsNat u v x0 count = count := by
  unfold countFrom
  rw [List.drop_eq_nil_of_le (by simpa only [List.length_range] using hx0), List.countP_nil,
    Nat.add_zero]

private theorem powCountNat_of_vbound_zero (W : ℕ → ℕ → ℕ) (b s d hsNat u v : ℕ) :
    powCountNat W 0 b s d hsNat u v = 0 := by
  rw [powCountNat, List.countP_eq_zero]
  intro x₀ _
  have h1 : walkNat W 0 b s d hsNat x₀ u = none := by
    change walkFrom W 0 b s d hsNat x₀ 0 (some u) = none
    rw [walkFrom_of_lt _ _ _ _ _ _ _ _ _ (Nat.two_pow_pos s),
      prefixStepAux_of_ge _ (Nat.zero_le 0), walkFrom_none]
  simp [h1]

private def iterVal {γ : Type} (w₀ : (ℕ × ℕ) × γ → ℕ) (pNat : γ → ℕ) (g : γ)
    (c : IterFrame × Option ℕ) : ℕ :=
  let f := c.1
  let P := f.params
  match c.2 with
  | none =>
    entryNat (fun u' v' => w₀ ((u', v'), g)) P.vbound P.d P.m P.s (pNat g) f.lvl f.u f.v
  | some w =>
    let r := f.lvl - 1
    let b := 2 * P.m
    let hsNat := pNat g / 2 ^ (P.s * P.d)
    let shift := (pNat g / 2 ^ (r * P.d)) % 2 ^ P.d
    let W := entryNat (fun u' v' => w₀ ((u', v'), g)) P.vbound P.d P.m P.s (pNat g) r
    let rem := blockLowNat b P.s P.d (f.x0 + 2 ^ b * hsNat) f.idx
    let nextSt :=
      if rem < f.cum + w then some f.y
      else prefixStepAux (W f.cur) P.vbound rem (f.y + 1) (f.cum + w)
    let endWalk := walkFrom W P.vbound b P.s P.d hsNat f.x0 (f.idx + 1) nextSt
    let count1 := f.count + if decide (endWalk = some f.v) then 1 else 0
    let total := countFrom W P.vbound b P.s P.d hsNat f.u f.v (f.x0 + 1) count1
    snapNat P.d P.m total shift

private def iterStepsLeft (f : IterFrame) : ℕ :=
  let P := f.params
  ((2 ^ (2 * P.m) - 1 - f.x0) * 2 ^ P.s + (2 ^ P.s - 1 - f.idx)) * P.vbound +
    (P.vbound - 1 - f.y)

private def iterRank (c : IterFrame × Option ℕ) : ℕ :=
  let P := c.1.params
  let M := 2 ^ (2 * P.m) * 2 ^ P.s * P.vbound + 2
  c.1.lvl * M + match c.2 with
    | none => M - 1
    | some _ => iterStepsLeft c.1

private theorem iterStepsLeft_lt (f : IterFrame) (hx0 : f.x0 < 2 ^ (2 * f.params.m))
    (hidx : f.idx < 2 ^ f.params.s) (hy : f.y < f.params.vbound) :
    iterStepsLeft f < 2 ^ (2 * f.params.m) * 2 ^ f.params.s * f.params.vbound + 1 := by
  dsimp only [iterStepsLeft]
  have h1 : 2 ^ (2 * f.params.m) - 1 - f.x0 < 2 ^ (2 * f.params.m) := by omega
  have h2 : 2 ^ f.params.s - 1 - f.idx < 2 ^ f.params.s := by omega
  have h3 : f.params.vbound - 1 - f.y < f.params.vbound := by omega
  have h4 : (2 ^ (2 * f.params.m) - 1 - f.x0) * 2 ^ f.params.s + (2 ^ f.params.s - 1 - f.idx) <
      2 ^ (2 * f.params.m) * 2 ^ f.params.s := by
    calc (2 ^ (2 * f.params.m) - 1 - f.x0) * 2 ^ f.params.s + (2 ^ f.params.s - 1 - f.idx)
        < (2 ^ (2 * f.params.m) - 1 - f.x0) * 2 ^ f.params.s + 2 ^ f.params.s :=
          Nat.add_lt_add_left h2 _
      _ = (2 ^ (2 * f.params.m) - 1 - f.x0 + 1) * 2 ^ f.params.s := by ring
      _ ≤ 2 ^ (2 * f.params.m) * 2 ^ f.params.s := Nat.mul_le_mul_right _ h1
  calc ((2 ^ (2 * f.params.m) - 1 - f.x0) * 2 ^ f.params.s + (2 ^ f.params.s - 1 - f.idx)) *
          f.params.vbound + (f.params.vbound - 1 - f.y)
      < ((2 ^ (2 * f.params.m) - 1 - f.x0) * 2 ^ f.params.s + (2 ^ f.params.s - 1 - f.idx)) *
          f.params.vbound + f.params.vbound := Nat.add_lt_add_left h3 _
    _ = (((2 ^ (2 * f.params.m) - 1 - f.x0) * 2 ^ f.params.s +
          (2 ^ f.params.s - 1 - f.idx)) + 1) * f.params.vbound := by ring
    _ ≤ (2 ^ (2 * f.params.m) * 2 ^ f.params.s) * f.params.vbound :=
        Nat.mul_le_mul_right _ h4
    _ < 2 ^ (2 * f.params.m) * 2 ^ f.params.s * f.params.vbound + 1 := Nat.lt_succ_self _

private def iterReach (P : IterParams) (uTop vTop : ℕ) (c : IterFrame × Option ℕ) : Prop :=
  let f := c.1
  f.params = P ∧ f.lvl ≤ P.s ∧
    f.u ≤ max uTop P.vbound ∧ f.v ≤ max vTop P.vbound ∧
    match c.2 with
    | none => f.x0 = 0 ∧ f.count = 0 ∧ f.idx = 0 ∧ f.cur = 0 ∧ f.y = 0 ∧ f.cum = 0
    | some w =>
      1 ≤ f.lvl ∧ 0 < P.vbound ∧ f.x0 < 2 ^ (2 * P.m) ∧ f.count ≤ f.x0 ∧
        f.idx < 2 ^ P.s ∧ f.cur ≤ max uTop P.vbound ∧ f.y < P.vbound ∧ f.cum < 2 ^ P.d ∧
        w ≤ 2 ^ P.d

private theorem length_encIterFrame_le {P : IterParams} {uTop vTop F : ℕ}
    (hF : (encNat P.vbound).length + (encNat uTop).length + (encNat vTop).length +
      P.d + P.m + P.s + 1 ≤ F)
    {c : IterFrame × Option ℕ} (hc : iterReach P uTop vTop c) :
    (encIterFrame c.1).length ≤ 28 * F + 30 ∧
      (encIterConfig c).length ≤ 60 * F + 64 := by
  obtain ⟨hP, hlvl, hu, hv, hrest⟩ := hc
  have hu_len : (encNat c.1.u).length ≤ F := by
    rcases le_max_iff.mp hu with h1 | h1
    · exact (length_encNat_mono h1).trans (by omega)
    · exact (length_encNat_mono h1).trans (by omega)
  have hv_len : (encNat c.1.v).length ≤ F := by
    rcases le_max_iff.mp hv with h1 | h1
    · exact (length_encNat_mono h1).trans (by omega)
    · exact (length_encNat_mono h1).trans (by omega)
  have hlvl_len : (encNat c.1.lvl).length ≤ P.s :=
    (length_encNat_le_self c.1.lvl).trans hlvl
  have hd_len := length_encNat_le_self P.d
  have hm_len := length_encNat_le_self P.m
  have hs_len := length_encNat_le_self P.s
  have hzero_len : (encNat 0).length = 0 := rfl
  have hx0_count_idx_cur_y_cum :
      (encNat c.1.x0).length ≤ 2 * P.m ∧ (encNat c.1.count).length ≤ 2 * P.m ∧
      (encNat c.1.idx).length ≤ P.s ∧ (encNat c.1.cur).length ≤ F ∧
      (encNat c.1.y).length ≤ F ∧ (encNat c.1.cum).length ≤ P.d ∧
      (encOption encNat c.2).length ≤ P.d + 2 := by
    rcases ho : c.2 with _ | w
    · simp only [ho] at hrest
      obtain ⟨hx0, hcnt, hidx, hcur, hy, hcum⟩ := hrest
      refine ⟨by rw [hx0, hzero_len]; omega, by rw [hcnt, hzero_len]; omega,
        by rw [hidx, hzero_len]; omega, by rw [hcur, hzero_len]; omega,
        by rw [hy, hzero_len]; omega, by rw [hcum, hzero_len]; omega, by simp⟩
    · simp only [ho] at hrest
      obtain ⟨_, _, hx0, hcnt, hidx, hcur, hy, hcum, hw⟩ := hrest
      have hcur_len : (encNat c.1.cur).length ≤ F := by
        rcases le_max_iff.mp hcur with h1 | h1
        · exact (length_encNat_mono h1).trans (by omega)
        · exact (length_encNat_mono h1).trans (by omega)
      refine ⟨length_encNat_le_of_lt_two_pow hx0,
        (length_encNat_mono hcnt).trans (length_encNat_le_of_lt_two_pow hx0),
        length_encNat_le_of_lt_two_pow hidx, hcur_len,
        (length_encNat_mono hy.le).trans (by omega),
        length_encNat_le_of_lt_two_pow hcum, ?_⟩
      have hw' : (encNat w).length ≤ P.d + 1 :=
        length_encNat_le_of_lt_two_pow
          (lt_of_le_of_lt hw (pow_lt_pow_right₀ Nat.one_lt_two (Nat.lt_succ_self P.d)))
      simp only [encOption_some, List.length_cons]
      omega
  obtain ⟨hx0_l, hcnt_l, hidx_l, hcur_l, hy_l, hcum_l, ho_l⟩ := hx0_count_idx_cur_y_cum
  have hf_len : (encIterFrame c.1).length ≤ 28 * F + 30 := by
    simp only [encIterFrame_apply, encIterFrameFields, encIterParams_apply, encIterParamsFields,
      length_encProd, hP]
    omega
  refine ⟨hf_len, ?_⟩
  simp only [encIterConfig, length_encProd]
  omega

private theorem iterBody_call {γ : Type} {w₀ : (ℕ × ℕ) × γ → ℕ} {pNat : γ → ℕ} {g : γ}
    {P : IterParams} {uTop vTop : ℕ}
    (hw₀_le : ∀ u' v', w₀ ((u', v'), g) ≤ 2 ^ P.d)
    {c : IterFrame × Option ℕ} {saved child : IterFrame}
    (hc : iterReach P uTop vTop c)
    (hb : iterBody w₀ pNat (c, g) = .inl (saved, child)) :
    iterReach P uTop vTop (child, none) ∧
      iterReach P uTop vTop (saved, some (iterVal w₀ pNat g (child, none))) ∧
      iterRank (child, none) < iterRank c ∧
      iterRank (saved, some (iterVal w₀ pNat g (child, none))) < iterRank c ∧
      iterVal w₀ pNat g c = iterVal w₀ pNat g (saved, some (iterVal w₀ pNat g (child, none))) ∧
      saved.lvl = c.1.lvl ∧ child.lvl + 1 = c.1.lvl := by
  obtain ⟨f, o⟩ := c
  obtain ⟨hP, hlvl, hu, hv, hrest⟩ := hc
  dsimp only at hP hlvl hu hv hrest
  by_cases hl0 : f.lvl = 0
  · simp [iterBody, hl0] at hb
  have hlpos : 1 ≤ f.lvl := Nat.pos_of_ne_zero hl0
  by_cases hv0 : f.params.vbound = 0
  · simp [iterBody, hl0, hv0] at hb
  have hvP : P.vbound ≠ 0 := hP ▸ hv0
  have hvpos : 0 < P.vbound := Nat.pos_of_ne_zero hvP
  have hchild_val (u' v' : ℕ) :
      iterVal w₀ pNat g (mkChildFrame P (f.lvl - 1) u' v', none) ≤ 2 ^ P.d := by
    dsimp only [iterVal, mkChildFrame]
    exact entryNat_le_two_pow hw₀_le (f.lvl - 1) u' v'
  have hchild_reach {u' v' : ℕ} (hu' : u' ≤ max uTop P.vbound) (hv' : v' ≤ max vTop P.vbound) :
      iterReach P uTop vTop (mkChildFrame P (f.lvl - 1) u' v', none) :=
    ⟨rfl, by dsimp only [mkChildFrame]; omega, hu', hv', rfl, rfl, rfl, rfl, rfl, rfl⟩
  let M := 2 ^ (2 * P.m) * 2 ^ P.s * P.vbound + 2
  have hM_pos : 0 < M := by dsimp only [M]; omega
  rcases o with _ | w
  · simp only [iterBody, hl0, hP, hvP, decide_false, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_none, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have h0b : 0 ≤ max vTop P.vbound := Nat.zero_le _
    refine ⟨hchild_reach hu h0b,
      ⟨rfl, hlvl, hu, hv, hlpos, hvpos, Nat.two_pow_pos _, le_rfl, Nat.two_pow_pos _, hu, hvpos,
        Nat.two_pow_pos _, hchild_val f.u 0⟩, ?_, ?_, ?_, rfl, by dsimp only [mkChildFrame]; omega⟩
    · simp only [iterRank, mkChildFrame, hP]
      have : (f.lvl - 1) * M + (M - 1) < ((f.lvl - 1) + 1) * M + (M - 1) := by
        rw [Nat.succ_mul]; omega
      rwa [Nat.sub_add_cancel hlpos] at this
    · simp only [iterRank, hP]
      have hsl := iterStepsLeft_lt ⟨P, f.lvl, f.u, f.v, 0, 0, 0, f.u, 0, 0⟩
        (Nat.two_pow_pos _) (Nat.two_pow_pos _) hvpos
      dsimp only at hsl
      omega
    · dsimp only [iterVal, mkChildFrame]
      rw [hP]
      set r := f.lvl - 1
      have hfl : f.lvl = r + 1 := by omega
      rw [hfl, entryNat]
      set W := entryNat (fun u' v' => w₀ ((u', v'), g)) P.vbound P.d P.m P.s (pNat g) r
      set hsNat := pNat g / 2 ^ (P.s * P.d)
      set rem := blockLowNat (2 * P.m) P.s P.d (0 + 2 ^ (2 * P.m) * hsNat) 0
      have hpre : (if rem < 0 + W f.u 0 then some 0
          else prefixStepAux (W f.u) P.vbound rem (0 + 1) (0 + W f.u 0)) =
          prefixStepAux (W f.u) P.vbound rem 0 0 :=
        (prefixStepAux_of_lt (W f.u) hvpos).symm
      have hw0 : walkFrom W P.vbound (2 * P.m) P.s P.d hsNat 0 (0 + 1)
          (prefixStepAux (W f.u) P.vbound rem 0 0) =
          walkNat W P.vbound (2 * P.m) P.s P.d hsNat 0 f.u :=
        (walkFrom_of_lt W P.vbound (2 * P.m) P.s P.d hsNat 0 0 f.u (Nat.two_pow_pos P.s)).symm
      have hc0 : countFrom W P.vbound (2 * P.m) P.s P.d hsNat f.u f.v (0 + 1)
          (0 + if decide (walkNat W P.vbound (2 * P.m) P.s P.d hsNat 0 f.u = some f.v)
            then 1 else 0) =
          powCountNat W P.vbound (2 * P.m) P.s P.d hsNat f.u f.v :=
        (countFrom_of_lt W P.vbound (2 * P.m) P.s P.d hsNat f.u f.v 0 0
          (Nat.two_pow_pos (2 * P.m))).symm.trans
          (countFrom_zero W P.vbound (2 * P.m) P.s P.d hsNat f.u f.v)
      rw [hpre, hw0, hc0]
  · obtain ⟨_, _, hx0, hcnt, hidx, hcur, hy, hcum, hw⟩ := hrest
    let r := f.lvl - 1
    let b := 2 * P.m
    let hsNat := pNat g / 2 ^ (P.s * P.d)
    let rem := blockLowNat b P.s P.d (f.x0 + 2 ^ b * hsNat) f.idx
    let W := entryNat (fun u' v' => w₀ ((u', v'), g)) P.vbound P.d P.m P.s (pNat g) r
    have hchild_lt (child' : IterFrame) (hch : child'.params = P ∧ child'.lvl = r) :
        iterRank (child', none) < iterRank (f, some w) := by
      simp only [iterRank, hch.1, hch.2, hP]
      have : r * M + (M - 1) < (r + 1) * M + iterStepsLeft f := by
        rw [Nat.succ_mul]; omega
      rwa [show r + 1 = f.lvl by omega] at this
    have hx0_rank (cnt' : ℕ) (hx01 : f.x0 + 1 < 2 ^ (2 * P.m)) :
        iterRank (⟨P, f.lvl, f.u, f.v, f.x0 + 1, cnt', 0, f.u, 0, 0⟩,
          some (iterVal w₀ pNat g (mkChildFrame P r f.u 0, none))) <
        iterRank (f, some w) := by
      dsimp only [iterRank, iterStepsLeft]
      rw [hP]
      have hsub : 2 ^ (2 * P.m) - 1 - f.x0 = (2 ^ (2 * P.m) - 1 - (f.x0 + 1)) + 1 := by omega
      have hps : 1 ≤ 2 ^ P.s := Nat.one_le_two_pow
      have hmul : (2 ^ P.s - 1) * P.vbound + (P.vbound - 1) < 2 ^ P.s * P.vbound := by
        calc (2 ^ P.s - 1) * P.vbound + (P.vbound - 1)
            < (2 ^ P.s - 1) * P.vbound + P.vbound := Nat.add_lt_add_left (by omega) _
          _ = (2 ^ P.s - 1 + 1) * P.vbound := by ring
          _ = 2 ^ P.s * P.vbound := by rw [Nat.sub_add_cancel hps]
      rw [hsub]
      simp only [Nat.sub_zero]
      nlinarith
    simp only [iterBody, hl0, hP, hvP, decide_false, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_some, Option.getD_some] at hb
    have hrem_eq : blockLowNat (2 * P.m) P.s P.d
        (f.x0 + 2 ^ (2 * P.m) * (pNat g / 2 ^ (P.s * P.d))) f.idx = rem := rfl
    rw [hrem_eq] at hb
    by_cases hlt_rem : rem < f.cum + w
    · simp only [hlt_rem, decide_true, ↓reduceIte] at hb
      by_cases hidx1 : f.idx + 1 < 2 ^ P.s
      · simp only [hidx1, decide_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have hy_top : f.y ≤ max uTop P.vbound := le_trans hy.le (le_max_right _ _)
        refine ⟨hchild_reach hy_top (Nat.zero_le _),
          ⟨rfl, hlvl, hu, hv, hlpos, hvpos, hx0, hcnt, hidx1, hy_top, hvpos, Nat.two_pow_pos _,
            hchild_val f.y 0⟩,
          hchild_lt _ ⟨rfl, rfl⟩, ?_, ?_, rfl, by dsimp only [mkChildFrame]; omega⟩
        · dsimp only [iterRank, iterStepsLeft]
          rw [hP]
          have hsub : 2 ^ P.s - 1 - f.idx = (2 ^ P.s - 1 - (f.idx + 1)) + 1 := by omega
          have hlt_v : P.vbound - 1 < P.vbound := by omega
          rw [hsub]
          simp only [Nat.sub_zero, Nat.add_mul, one_mul]
          linarith
        · dsimp only [iterVal, mkChildFrame]
          simp only [hP, hrem_eq, hlt_rem, ↓reduceIte]
          have hpre : (if blockLowNat (2 * P.m) P.s P.d
                (f.x0 + 2 ^ (2 * P.m) * hsNat) (f.idx + 1) < 0 + W f.y 0 then some 0
              else prefixStepAux (W f.y) P.vbound
                (blockLowNat (2 * P.m) P.s P.d (f.x0 + 2 ^ (2 * P.m) * hsNat) (f.idx + 1))
                (0 + 1) (0 + W f.y 0)) =
              prefixStepAux (W f.y) P.vbound
                (blockLowNat (2 * P.m) P.s P.d (f.x0 + 2 ^ (2 * P.m) * hsNat) (f.idx + 1)) 0 0 :=
            (prefixStepAux_of_lt (W f.y) hvpos).symm
          rw [hpre, ← walkFrom_of_lt W P.vbound (2 * P.m) P.s P.d hsNat f.x0 (f.idx + 1) f.y hidx1]
      · simp only [hidx1, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
        by_cases hx01 : f.x0 + 1 < 2 ^ (2 * P.m)
        · simp only [hx01, decide_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have hcnt1 : f.count + (if decide (f.y = f.v) then 1 else 0) ≤ f.x0 + 1 := by
            split_ifs <;> omega
          refine ⟨hchild_reach hu (Nat.zero_le _),
            ⟨rfl, hlvl, hu, hv, hlpos, hvpos, hx01, hcnt1, Nat.two_pow_pos _, hu, hvpos,
              Nat.two_pow_pos _, hchild_val f.u 0⟩,
            hchild_lt _ ⟨rfl, rfl⟩, hx0_rank _ hx01, ?_, rfl, by dsimp only [mkChildFrame]; omega⟩
          · dsimp only [iterVal, mkChildFrame]
            simp only [hP, hrem_eq, hlt_rem, ↓reduceIte]
            have hge_idx : 2 ^ P.s ≤ f.idx + 1 := Nat.not_lt.mp hidx1
            rw [walkFrom_of_ge _ _ _ _ _ _ _ _ _ hge_idx]
            have heq_yv : decide (some f.y = some f.v) = decide (f.y = f.v) := by simp
            rw [heq_yv]
            have hpre : (if blockLowNat (2 * P.m) P.s P.d
                  ((f.x0 + 1) + 2 ^ (2 * P.m) * hsNat) 0 < 0 + W f.u 0 then some 0
                else prefixStepAux (W f.u) P.vbound
                  (blockLowNat (2 * P.m) P.s P.d ((f.x0 + 1) + 2 ^ (2 * P.m) * hsNat) 0)
                  (0 + 1) (0 + W f.u 0)) =
                prefixStepAux (W f.u) P.vbound
                  (blockLowNat (2 * P.m) P.s P.d ((f.x0 + 1) + 2 ^ (2 * P.m) * hsNat) 0) 0 0 :=
              (prefixStepAux_of_lt (W f.u) hvpos).symm
            rw [hpre,
              ← walkFrom_of_lt W P.vbound (2 * P.m) P.s P.d hsNat (f.x0 + 1) 0 f.u
                (Nat.two_pow_pos P.s),
              walkFrom_zero W P.vbound (2 * P.m) P.s P.d hsNat (f.x0 + 1) f.u,
              ← countFrom_of_lt W P.vbound (2 * P.m) P.s P.d hsNat f.u f.v (f.x0 + 1) _ hx01]
        · simp only [hx01, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hb
    · simp only [hlt_rem, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
      have hcumw_le : f.cum + w < 2 ^ P.d :=
        (Nat.not_lt.mp hlt_rem).trans_lt (blockLowNat_lt _ _ _ _ _)
      by_cases hy1 : f.y + 1 < P.vbound
      · simp only [hy1, decide_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have hy1_top : f.y + 1 ≤ max vTop P.vbound := le_trans hy1.le (le_max_right _ _)
        refine ⟨hchild_reach hcur hy1_top,
          ⟨rfl, hlvl, hu, hv, hlpos, hvpos, hx0, hcnt, hidx, hcur, hy1, hcumw_le,
            hchild_val f.cur (f.y + 1)⟩,
          hchild_lt _ ⟨rfl, rfl⟩, ?_, ?_, rfl, by dsimp only [mkChildFrame]; omega⟩
        · dsimp only [iterRank, iterStepsLeft]
          rw [hP]
          exact Nat.add_lt_add_left (Nat.add_lt_add_left (by omega) _) _
        · dsimp only [iterVal, mkChildFrame]
          simp only [hP, hrem_eq, hlt_rem, ↓reduceIte]
          rw [prefixStepAux_of_lt (W f.cur) hy1]
      · simp only [hy1, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
        by_cases hx01 : f.x0 + 1 < 2 ^ (2 * P.m)
        · simp only [hx01, decide_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          refine ⟨hchild_reach hu (Nat.zero_le _),
            ⟨rfl, hlvl, hu, hv, hlpos, hvpos, hx01, hcnt.trans (Nat.le_succ _),
              Nat.two_pow_pos _, hu, hvpos, Nat.two_pow_pos _, hchild_val f.u 0⟩,
            hchild_lt _ ⟨rfl, rfl⟩, hx0_rank _ hx01, ?_, rfl, by dsimp only [mkChildFrame]; omega⟩
          · dsimp only [iterVal, mkChildFrame]
            simp only [hP, hrem_eq, hlt_rem, ↓reduceIte]
            rw [prefixStepAux_of_ge (W f.cur) (Nat.not_lt.mp hy1), walkFrom_none]
            simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have hpre : (if blockLowNat (2 * P.m) P.s P.d
                  ((f.x0 + 1) + 2 ^ (2 * P.m) * hsNat) 0 < 0 + W f.u 0 then some 0
                else prefixStepAux (W f.u) P.vbound
                  (blockLowNat (2 * P.m) P.s P.d ((f.x0 + 1) + 2 ^ (2 * P.m) * hsNat) 0)
                  (0 + 1) (0 + W f.u 0)) =
                prefixStepAux (W f.u) P.vbound
                  (blockLowNat (2 * P.m) P.s P.d ((f.x0 + 1) + 2 ^ (2 * P.m) * hsNat) 0) 0 0 :=
              (prefixStepAux_of_lt (W f.u) hvpos).symm
            rw [hpre,
              ← walkFrom_of_lt W P.vbound (2 * P.m) P.s P.d hsNat (f.x0 + 1) 0 f.u
                (Nat.two_pow_pos P.s),
              walkFrom_zero W P.vbound (2 * P.m) P.s P.d hsNat (f.x0 + 1) f.u,
              ← countFrom_of_lt W P.vbound (2 * P.m) P.s P.d hsNat f.u f.v (f.x0 + 1) _ hx01]
        · simp only [hx01, decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hb

private theorem iterBody_ret {γ : Type} {w₀ : (ℕ × ℕ) × γ → ℕ} {pNat : γ → ℕ} {g : γ}
    {P : IterParams} {uTop vTop : ℕ} {c : IterFrame × Option ℕ} {valOut : ℕ}
    (hc : iterReach P uTop vTop c)
    (hb : iterBody w₀ pNat (c, g) = .inr valOut) :
    iterVal w₀ pNat g c = valOut := by
  obtain ⟨f, o⟩ := c
  obtain ⟨hP, hlvl, _, _, hrest⟩ := hc
  dsimp only at hP hlvl hrest
  by_cases hl0 : f.lvl = 0
  · simp only [iterBody, hl0, decide_true, ↓reduceIte, Sum.inr.injEq] at hb
    rcases o with _ | w
    · simpa only [iterVal, hl0, entryNat] using hb
    · simp only at hrest
      omega
  have hlpos : 1 ≤ f.lvl := Nat.pos_of_ne_zero hl0
  have hmin : min (f.lvl - 1) P.s = f.lvl - 1 := min_eq_left (by omega)
  by_cases hv0 : f.params.vbound = 0
  · simp only [iterBody, hl0, hv0, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      Sum.inr.injEq] at hb
    rcases o with _ | w
    · subst hb
      have hvP : P.vbound = 0 := hP ▸ hv0
      dsimp only [iterVal]
      obtain ⟨r, hr⟩ : ∃ r, f.lvl = r + 1 := ⟨f.lvl - 1, by omega⟩
      rw [hr, hP, hvP, entryNat, powCountNat_of_vbound_zero, snapNat]
      simp
    · simp only [hP] at hv0
      omega
  rcases o with _ | w
  · simp [iterBody, hl0, hv0] at hb
  have hvP : P.vbound ≠ 0 := hP ▸ hv0
  obtain ⟨_, _, hx0, _, hidx, _, hy, _, _⟩ := hrest
  simp only [iterBody, hl0, hP, hvP, hmin, decide_false, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_some, Option.getD_some] at hb
  let b := 2 * P.m
  let hsNat := pNat g / 2 ^ (P.s * P.d)
  let rem := blockLowNat b P.s P.d (f.x0 + 2 ^ b * hsNat) f.idx
  have hrem_eq : blockLowNat (2 * P.m) P.s P.d
      (f.x0 + 2 ^ (2 * P.m) * (pNat g / 2 ^ (P.s * P.d))) f.idx = rem := rfl
  rw [hrem_eq] at hb
  by_cases hlt_rem : rem < f.cum + w
  · simp only [hlt_rem, decide_true, ↓reduceIte] at hb
    by_cases hidx1 : f.idx + 1 < 2 ^ P.s
    · simp only [hidx1, decide_true, ↓reduceIte, reduceCtorEq] at hb
    by_cases hx01 : f.x0 + 1 < 2 ^ (2 * P.m)
    · simp only [hidx1, hx01, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        reduceCtorEq] at hb
    simp only [hidx1, hx01, decide_false, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hb
    subst hb
    dsimp only [iterVal]
    simp only [hP, hrem_eq, hlt_rem, ↓reduceIte]
    rw [walkFrom_of_ge _ _ _ _ _ _ _ _ _ (Nat.not_lt.mp hidx1),
      countFrom_of_ge _ _ _ _ _ _ _ _ _ _ (Nat.not_lt.mp hx01)]
    have heq_yv : decide (some f.y = some f.v) = decide (f.y = f.v) := by simp
    rw [heq_yv]
  · simp only [hlt_rem, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
    by_cases hy1 : f.y + 1 < P.vbound
    · simp only [hy1, decide_true, ↓reduceIte, reduceCtorEq] at hb
    by_cases hx01 : f.x0 + 1 < 2 ^ (2 * P.m)
    · simp only [hy1, hx01, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        reduceCtorEq] at hb
    simp only [hy1, hx01, decide_false, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at hb
    subst hb
    dsimp only [iterVal]
    simp only [hP, hrem_eq, hlt_rem, ↓reduceIte]
    rw [prefixStepAux_of_ge _ (Nat.not_lt.mp hy1), walkFrom_none,
      countFrom_of_ge _ _ _ _ _ _ _ _ _ _ (Nat.not_lt.mp hx01)]
    simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private def iterTmax {γ : Type} (encG : γ ↪ List Bool) (d m s S_seed S_base F : γ → ℕ)
    (g : γ) : ℕ :=
  60 * F g + 64 + S_seed g + S_base g + Nat.log2 (encG g).length +
    d g + 2 * m g + s g + s g * d g + 1

private def iterNeed {γ : Type} (encG : γ ↪ List Bool) (d m s S_seed S_base F : γ → ℕ)
    (g : γ) (c : IterFrame × Option ℕ) : ℕ :=
  iterTmax encG d m s S_seed S_base F g + c.1.lvl * (28 * F g + 31)

private theorem entryNat_weaken_bound {S₀ S_seed S_base d m s F L : ℕ}
    (hF : d + m + s + 1 ≤ F) :
    S₀ + (60 * F + 64 + S_seed + S_base + L + d + 2 * m + s + s * d + 1 + s * (28 * F + 31)) + L ≤
      160 * (S₀ + S_seed + S_base + (s + 1) * F + L + 1) := by
  have hsd : s * d ≤ s * F := Nat.mul_le_mul_left s (by omega)
  have h1 : 1 ≤ F := by omega
  nlinarith

/-- **Space-bounded recursive evaluation of `entryNat`**: if `N, d, m, s, lvl, u, v` are computable
within `S₀`, `pNat` within `S_seed`, and the base weight `w₀` (bounded by `2 ^ d`) in context form
with budget `S_base`, then for `lvl ≤ s` and any `F` covering the binary vertex lengths plus
`d + m + s + 1`, `entryNat` is computable on `MultiTapeTM` within
`S₀ + S_seed + S_base + (s + 1) * F + log₂ |encG g|`. -/
theorem entryNat_inSpace {γ : Type} {encG : γ ↪ List Bool}
    {w₀ : (ℕ × ℕ) × γ → ℕ} {N d m s pNat lvl u v : γ → ℕ}
    {S₀ S_seed S_base F : γ → ℕ}
    (hN : ComputableInSpace N encG encNat S₀)
    (hd : ComputableInSpace d encG encNat S₀)
    (hm : ComputableInSpace m encG encNat S₀)
    (hs : ComputableInSpace s encG encNat S₀)
    (hlvl : ComputableInSpace lvl encG encNat S₀)
    (hu : ComputableInSpace u encG encNat S₀)
    (hv : ComputableInSpace v encG encNat S₀)
    (hpNat : ComputableInSpace pNat encG encNat S_seed)
    (hw₀ : ComputableInSpace w₀ (encProd encNatPair encG) encNat
      fun p => (encNatPair p.1).length + S_base p.2)
    (hlvl_le : ∀ g, lvl g ≤ s g)
    (hw₀_le : ∀ g u' v', w₀ ((u', v'), g) ≤ 2 ^ d g)
    (hF : ∀ g, (encNat (N g)).length + (encNat (u g)).length + (encNat (v g)).length +
      d g + m g + s g + 1 ≤ F g) :
    ComputableInSpace
      (fun g => entryNat (fun u' v' => w₀ ((u', v'), g)) (N g) (d g) (m g) (s g) (pNat g)
        (lvl g) (u g) (v g))
      encG encNat
      fun g => S₀ g + S_seed g + S_base g + (s g + 1) * F g + Nat.log2 (encG g).length := by
  have hzero : ComputableInSpace (fun _ : γ => (0 : ℕ)) encG encNat S₀ := budget_const 0
  have hinit : ComputableInSpace
      (fun g => mkChildFrame ⟨N g, d g, m g, s g⟩ (lvl g) (u g) (v g)) encG encIterFrame S₀ :=
    encIterFrame_mk_budget (encIterParams_mk_budget hN hd hm hs) hlvl hu hv
      hzero hzero hzero hzero hzero hzero
  have hstart (g : γ) : iterReach ⟨N g, d g, m g, s g⟩ (u g) (v g)
      (mkChildFrame ⟨N g, d g, m g, s g⟩ (lvl g) (u g) (v g), none) :=
    ⟨rfl, hlvl_le g, le_max_left _ _, le_max_left _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcall (g : γ) (c : IterFrame × Option ℕ) (saved child : IterFrame)
      (hc : iterReach ⟨N g, d g, m g, s g⟩ (u g) (v g) c)
      (hb : iterBody w₀ pNat (c, g) = .inl (saved, child)) :
      iterReach ⟨N g, d g, m g, s g⟩ (u g) (v g) (child, none) ∧
      iterReach ⟨N g, d g, m g, s g⟩ (u g) (v g)
        (saved, some (iterVal w₀ pNat g (child, none))) ∧
      iterRank (child, none) < iterRank c ∧
      iterRank (saved, some (iterVal w₀ pNat g (child, none))) < iterRank c ∧
      iterVal w₀ pNat g c = iterVal w₀ pNat g (saved, some (iterVal w₀ pNat g (child, none))) := by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := iterBody_call (hw₀_le g) hc hb
    exact ⟨h1, h2, h3, h4, h5⟩
  have hspace (g : γ) (c : IterFrame × Option ℕ) (saved child : IterFrame)
      (hc : iterReach ⟨N g, d g, m g, s g⟩ (u g) (v g) c)
      (hb : iterBody w₀ pNat (c, g) = .inl (saved, child)) :
      (encIterFrame saved).length + 1 +
          iterNeed encG d m s S_seed S_base F g (child, none) ≤
        iterNeed encG d m s S_seed S_base F g c ∧
      iterNeed encG d m s S_seed S_base F g
          (saved, some (iterVal w₀ pNat g (child, none))) ≤
        iterNeed encG d m s S_seed S_base F g c := by
    obtain ⟨-, hsaved, -, -, -, hslvl, hclvl⟩ := iterBody_call (hw₀_le g) hc hb
    obtain ⟨hlen_saved, -⟩ :=
      length_encIterFrame_le (P := ⟨N g, d g, m g, s g⟩) (hF g) hsaved
    dsimp only [iterNeed]
    rw [hslvl, ← hclvl]
    constructor <;> nlinarith
  have hneed (g : γ) (c : IterFrame × Option ℕ)
      (hc : iterReach ⟨N g, d g, m g, s g⟩ (u g) (v g) c) :
      iterBodyBudget encG S_seed S_base (c, g) ≤ iterNeed encG d m s S_seed S_base F g c := by
    obtain ⟨-, hcfg_len⟩ :=
      length_encIterFrame_le (P := ⟨N g, d g, m g, s g⟩) (hF g) hc
    have hP : c.1.params = ⟨N g, d g, m g, s g⟩ := hc.1
    dsimp only [iterBodyBudget, iterNeed, iterTmax] at hP ⊢
    rw [hP]
    dsimp only
    omega
  have hB (g : γ) :
      iterNeed encG d m s S_seed S_base F g
        (mkChildFrame ⟨N g, d g, m g, s g⟩ (lvl g) (u g) (v g), none) ≤
      iterTmax encG d m s S_seed S_base F g + s g * (28 * F g + 31) := by
    dsimp only [iterNeed, mkChildFrame]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hlvl_le g)) _
  have hrec :=
    ComputableInSpace.recWith (encA := encG) (encF := encIterFrame) (encB := encNat)
      (body := iterBody w₀ pNat)
      (init := fun g => mkChildFrame ⟨N g, d g, m g, s g⟩ (lvl g) (u g) (v g))
      (S := S₀)
      (B := fun g => iterTmax encG d m s S_seed S_base F g + s g * (28 * F g + 31))
      (T := iterBodyBudget encG S_seed S_base)
      (iterVal w₀ pNat) (fun _ => iterRank)
      (iterNeed encG d m s S_seed S_base F)
      (fun g => iterReach ⟨N g, d g, m g, s g⟩ (u g) (v g))
      hinit (iterBody_inSpace hw₀ hpNat) hstart hcall hspace
      (fun _ _ _ hc hb => iterBody_ret hc hb) hneed hB
  exact (hrec.weaken ⟨160, fun g => entryNat_weaken_bound (by have := hF g; omega)⟩).of_enc_eq
    fun _ => rfl

end Space

end Cslib.Probability.SaksZhou
