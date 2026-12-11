/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Ensemble
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Compressing samples of a polynomial-time computable ensemble

[Bogdanov and Trevisan, Claim 20][BogdanovTrevisan2006]: for a polynomial-time computable ensemble
`D` there is a polynomial-time code `C`, injective on the words of each length, with
`|C(x)| ≤ 1 + min(|x|, log (1/D_n(x)))`. This is the step of Levin's completeness theorem that
makes samples of `D` almost uniform.

Let `a = D_n({y < x})` and `b = D_n({y ≤ x})`, so `D_n(x) = b - a`. A word with
`D_n(x) ≤ 2^{-n}` is coded as `0x`. Otherwise `C(x) = 1z`, where `z` is a binary word naming a
dyadic point strictly between `a` and `b` whose length `n - s` satisfies `2^{-(n-s)} ≥ b - a`; since
the intervals `(a, b]` of distinct words are disjoint, distinct heavy words get distinct codes.
The source takes `z` to be the longest common prefix of the infinite binary expansions of `a` and
`b`. Here `z` is the longest common prefix of the `n`-bit words of `A = ⌊a 2^n⌋` and
`B = ⌈b 2^n⌉ - 1`, computed exactly from the numerators and denominators of the cumulative
distribution (`Nat.lt_commonPrefix_mid_le`), so the code needs only finitely many bits.

## Main definitions

* `Cslib.Complexity.Compression.intervalCompress`, `Cslib.Complexity.Compression.dyadicMidpoint`:
  the rational-interval common-prefix code and its dyadic split point, shared with global
  peak-elimination compression.
* `Cslib.Complexity.Compression.compress`: the code `C`, from a numerator and a denominator of the
  cumulative distribution.

## Main results

* `Cslib.Complexity.Compression.compress_polyTime`: `C` is computable in polynomial time.
* `Cslib.Complexity.Compression.length_compress_le`: `|C(x)| ≤ |x| + 1`.
* `Cslib.Complexity.Compression.two_pow_length_compress_mul_le`: `2^{|C(x)|} D_n(x) ≤ 2`, that is
  `|C(x)| ≤ 1 + log (1/D_n(x))`.
* `Cslib.Complexity.Compression.compress_injective`: `C` is injective on the words of each length
  (on all of them, not only those in the support of `D_n`).

## References

* [A. Bogdanov, L. Trevisan, *Average-Case Complexity*][BogdanovTrevisan2006]
-/

public section

namespace Cslib.Complexity

open scoped ENNReal
open Turing.MultiTapeTM

namespace Compression

section Interval

variable (loN loD hiN hiD : List Bool → ℕ)

/-- The numerator of `a = loN x / loD x` over the common denominator `intervalQ`. -/
@[expose] def intervalP (x : List Bool) : ℕ := loN x * hiD x

/-- The numerator of `b = hiN x / hiD x` over the common denominator `intervalQ`. -/
@[expose] def intervalR (x : List Bool) : ℕ := hiN x * loD x

/-- The common denominator of `a = loN x / loD x` and `b = hiN x / hiD x`. -/
@[expose] def intervalQ (x : List Bool) : ℕ := loD x * hiD x

/-- `A = ⌊a 2^n⌋` for `a = loN x / loD x` and `n = |x|`. -/
@[expose] def intervalA (x : List Bool) : ℕ :=
  intervalP loN hiD x * 2 ^ x.length / intervalQ loD hiD x

/-- `B = ⌈b 2^n⌉ - 1` for `b = hiN x / hiD x > 0` and `n = |x|` (truncating to `0` at `b = 0`). -/
@[expose] def intervalB (x : List Bool) : ℕ :=
  (intervalR loD hiN x * 2 ^ x.length - 1) / intervalQ loD hiD x

/-- The number `s` of low bits after the longest common prefix of the `n`-bit words of `A`
and `B`. -/
@[expose] def intervalS (x : List Bool) : ℕ :=
  (intervalA loN loD hiD x ^^^ intervalB loD hiN hiD x).size

/-- `x` is *heavy* for the rational interval `(loN x / loD x, hiN x / hiD x]` when
`a 2^n + 1 < b 2^n`, i.e., `b - a > 2^{-n}`. -/
@[expose] def intervalHeavy (x : List Bool) : Bool :=
  decide (intervalP loN hiD x * 2 ^ x.length + intervalQ loD hiD x <
    intervalR loD hiN x * 2 ^ x.length)

/-- The heavy payload `z`: the longest common prefix of the `n`-bit words of `A` and `B`. -/
@[expose] def intervalPayload (x : List Bool) : List Bool :=
  BitString.binaryWord (x.length - intervalS loN loD hiN hiD x)
    (intervalA loN loD hiD x / 2 ^ intervalS loN loD hiN hiD x)

/-- The rational-interval common-prefix code: `1z` for a heavy word and `0x` otherwise. -/
@[expose] def intervalCompress (x : List Bool) : List Bool :=
  if intervalHeavy loN loD hiN hiD x then
    true :: intervalPayload loN loD hiN hiD x
  else false :: x

/-- The dyadic split point `(2 * binaryValue z + 1) / 2^{|z| + 1}` represented by a heavy code
payload `z` (i.e., `0.z1000...` in binary). -/
@[expose] noncomputable def dyadicMidpoint (z : List Bool) : ℝ :=
  ((2 * BitString.binaryValue z + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (z.length + 1)

variable {loN loD hiN hiD}

/-- The heavy-word predicate for a rational interval is computable in polynomial time when its
endpoints are. -/
theorem intervalHeavy_polyTime (hloN : ComputableInPolyTime loN encBits encNat)
    (hloD : ComputableInPolyTime loD encBits encNat)
    (hhiN : ComputableInPolyTime hiN encBits encNat)
    (hhiD : ComputableInPolyTime hiD encBits encNat) :
    ComputableInPolyTime (intervalHeavy loN loD hiN hiD) encBits encBool :=
  ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_add' (by polytime [intervalP]) (by polytime [intervalQ]))
    (by polytime [intervalR])

/-- The rational-interval common-prefix code is computable in polynomial time when the rational
endpoints are. -/
theorem intervalCompress_polyTime (hloN : ComputableInPolyTime loN encBits encNat)
    (hloD : ComputableInPolyTime loD encBits encNat)
    (hhiN : ComputableInPolyTime hiN encBits encNat)
    (hhiD : ComputableInPolyTime hiD encBits encNat) :
    ComputableInPolyTime (intervalCompress loN loD hiN hiD) encBits encBits := by
  have hQ : ComputableInPolyTime (intervalQ loD hiD) encBits encNat := by polytime [intervalQ]
  have hP2 : ComputableInPolyTime (fun x => intervalP loN hiD x * 2 ^ x.length) encBits encNat := by
    polytime [intervalP]
  have hR2 : ComputableInPolyTime (fun x => intervalR loD hiN x * 2 ^ x.length) encBits encNat := by
    polytime [intervalR]
  have hA : ComputableInPolyTime (intervalA loN loD hiD) encBits encNat :=
    ComputableInPolyTime.binary_div.comp (hP2.prod hQ)
  have hB : ComputableInPolyTime (intervalB loD hiN hiD) encBits encNat :=
    ComputableInPolyTime.binary_div.comp
      ((ComputableInPolyTime.binary_sub' hR2 (.const 1)).prod hQ)
  have _ : ComputableInPolyTime (intervalS loN loD hiN hiD) encBits encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_xor' hA hB)
  have hZ : ComputableInPolyTime
      (fun x => intervalA loN loD hiD x / 2 ^ intervalS loN loD hiN hiD x) encBits encNat :=
    ComputableInPolyTime.binary_div.comp
      (g := fun x => (intervalA loN loD hiD x, 2 ^ intervalS loN loD hiN hiD x)) (by polytime)
  have _ : ComputableInPolyTime (intervalPayload loN loD hiN hiD) encBits encBits :=
    binaryWord_polyTime
      (by polytime :
        ComputableInPolyTime (fun x => x.length - intervalS loN loD hiN hiD x) encBits encUnary) hZ
  have _ := intervalHeavy_polyTime hloN hloD hhiN hhiD
  polytime [intervalCompress]

/-- The arithmetic core of common-prefix compression: for `A = ⌊a 2^n⌋` and `B = ⌈b 2^n⌉ - 1`
with a gap `a 2^n + 1 < b 2^n`, the dyadic point `M = (2Z+1) 2^{s-1}` determined by the longest
common prefix of `A` and `B` lies strictly between `a 2^n` and `b 2^n`, and
`(b - a) 2^n ≤ 2^s`. -/
private theorem core {A B n : ℕ} {a b : ℝ}
    (hA : (A : ℝ) ≤ a * 2 ^ n) (hA' : a * 2 ^ n < A + 1)
    (hB : (B : ℝ) < b * 2 ^ n) (hB' : b * 2 ^ n ≤ B + 1)
    (hgap : a * 2 ^ n + 1 < b * 2 ^ n) (hb1 : b ≤ 1) :
    A < 2 ^ n ∧ 1 ≤ (A ^^^ B).size ∧ (A ^^^ B).size ≤ n ∧
      a * 2 ^ n < (((2 * (A / 2 ^ (A ^^^ B).size) + 1) * 2 ^ ((A ^^^ B).size - 1) : ℕ) : ℝ) ∧
      (((2 * (A / 2 ^ (A ^^^ B).size) + 1) * 2 ^ ((A ^^^ B).size - 1) : ℕ) : ℝ) < b * 2 ^ n ∧
      (b - a) * 2 ^ n ≤ 2 ^ (A ^^^ B).size := by
  have hAB : A < B := by cast_linarith
  have hBn : B < 2 ^ n := by
    cast_linarith [mul_le_mul_of_nonneg_right hb1 (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  have hAn : A < 2 ^ n := hAB.trans hBn
  obtain ⟨hs1, heq, hM1, hM2⟩ := Nat.lt_commonPrefix_mid_le hAB
  set s := (A ^^^ B).size
  set Z := A / 2 ^ s
  have hBZ : B < (Z + 1) * 2 ^ s := by
    simpa only [← heq, mul_comm] using Nat.lt_mul_div_succ B (show 0 < 2 ^ s by positivity)
  refine ⟨hAn, hs1, Nat.size_le.mpr (Nat.xor_lt_two_pow hAn hBn), by cast_linarith,
    by cast_linarith, by cast_nlinarith [Nat.div_mul_le_self A (2 ^ s)]⟩

private theorem intervalQ_pos {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0) :
    0 < intervalQ loD hiD x :=
  Nat.mul_pos (Nat.pos_of_ne_zero hlo) (Nat.pos_of_ne_zero hhi)

private theorem intervalAR_mul_eq {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0) :
    ((loN x : ℝ) / loD x) * 2 ^ x.length =
      ((intervalP loN hiD x * 2 ^ x.length : ℕ) : ℝ) / intervalQ loD hiD x := by
  unfold intervalP intervalQ
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hlo, Nat.cast_ne_zero.mpr hhi]

private theorem intervalBR_mul_eq {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0) :
    ((hiN x : ℝ) / hiD x) * 2 ^ x.length =
      ((intervalR loD hiN x * 2 ^ x.length : ℕ) : ℝ) / intervalQ loD hiD x := by
  unfold intervalR intervalQ
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hlo, Nat.cast_ne_zero.mpr hhi]

/-- A word is heavy for the rational interval `(a, b]` exactly when `a 2^n + 1 < b 2^n`. -/
theorem intervalHeavy_iff {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0) :
    intervalHeavy loN loD hiN hiD x = true ↔
      ((loN x : ℝ) / loD x) * 2 ^ x.length + 1 < ((hiN x : ℝ) / hiD x) * 2 ^ x.length := by
  have hQ : (0 : ℝ) < intervalQ loD hiD x := Nat.cast_pos.mpr (intervalQ_pos hlo hhi)
  rw [intervalAR_mul_eq hlo hhi, intervalBR_mul_eq hlo hhi, div_add_one hQ.ne',
    div_lt_div_iff_of_pos_right hQ, intervalHeavy, decide_eq_true_iff, ← Nat.cast_lt (α := ℝ)]
  push_cast
  rfl

/-- A heavy word has nonzero upper numerator. -/
theorem hiN_ne_zero_of_intervalHeavy {x : List Bool}
    (hh : intervalHeavy loN loD hiN hiD x = true) : hiN x ≠ 0 := by
  intro h0
  have := of_decide_eq_true hh
  simp [intervalR, h0] at this

/-- `A ≤ a 2^n < A + 1`. -/
theorem intervalA_bounds {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0) :
    (intervalA loN loD hiD x : ℝ) ≤ ((loN x : ℝ) / loD x) * 2 ^ x.length ∧
    ((loN x : ℝ) / loD x) * 2 ^ x.length < intervalA loN loD hiD x + 1 := by
  have hQ := intervalQ_pos hlo hhi
  have hQ' : (0 : ℝ) < intervalQ loD hiD x := Nat.cast_pos.mpr hQ
  have hlt : ((intervalP loN hiD x * 2 ^ x.length : ℕ) : ℝ) <
      intervalA loN loD hiD x * intervalQ loD hiD x + intervalQ loD hiD x :=
    mod_cast Nat.lt_div_mul_add hQ
  rw [intervalAR_mul_eq hlo hhi, le_div_iff₀ hQ', div_lt_iff₀ hQ']
  exact ⟨mod_cast Nat.div_mul_le_self _ _, by linarith⟩

/-- `B < b 2^n ≤ B + 1` whenever `hiN x ≠ 0` (so `b > 0`). -/
theorem intervalB_bounds {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0)
    (hhiN : hiN x ≠ 0) :
    (intervalB loD hiN hiD x : ℝ) < ((hiN x : ℝ) / hiD x) * 2 ^ x.length ∧
    ((hiN x : ℝ) / hiD x) * 2 ^ x.length ≤ intervalB loD hiN hiD x + 1 := by
  have hQ := intervalQ_pos hlo hhi
  have hRpos : 0 < intervalR loD hiN x * 2 ^ x.length :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hhiN) (Nat.pos_of_ne_zero hlo)) (Nat.two_pow_pos _)
  have h2 : intervalR loD hiN x * 2 ^ x.length - 1 <
      (intervalB loD hiN hiD x + 1) * intervalQ loD hiD x := by
    simpa [intervalB, add_mul] using
      Nat.lt_div_mul_add (a := intervalR loD hiN x * 2 ^ x.length - 1) hQ
  rw [intervalBR_mul_eq hlo hhi, lt_div_iff₀ (Nat.cast_pos.mpr hQ),
    div_le_iff₀ (Nat.cast_pos.mpr hQ)]
  exact ⟨mod_cast (Nat.div_mul_le_self _ _).trans_lt (by omega), mod_cast (by omega)⟩

/-- Core specification for a heavy rational interval `(a, b]` with `b ≤ 1`. -/
theorem intervalHeavy_spec {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0)
    (hb1 : (hiN x : ℝ) / hiD x ≤ 1) (hh : intervalHeavy loN loD hiN hiD x = true) :
    1 ≤ intervalS loN loD hiN hiD x ∧
    intervalS loN loD hiN hiD x ≤ x.length ∧
    intervalA loN loD hiD x / 2 ^ intervalS loN loD hiN hiD x <
      2 ^ (x.length - intervalS loN loD hiN hiD x) ∧
    ((loN x : ℝ) / loD x) * 2 ^ x.length <
      (((2 * (intervalA loN loD hiD x / 2 ^ intervalS loN loD hiN hiD x) + 1) *
        2 ^ (intervalS loN loD hiN hiD x - 1) : ℕ) : ℝ) ∧
    (((2 * (intervalA loN loD hiD x / 2 ^ intervalS loN loD hiN hiD x) + 1) *
      2 ^ (intervalS loN loD hiN hiD x - 1) : ℕ) : ℝ) <
      ((hiN x : ℝ) / hiD x) * 2 ^ x.length ∧
    ((hiN x : ℝ) / hiD x - (loN x : ℝ) / loD x) *
      2 ^ (x.length - intervalS loN loD hiN hiD x) ≤ 1 := by
  obtain ⟨hA, hA'⟩ := intervalA_bounds (loN := loN) hlo hhi
  obtain ⟨hB, hB'⟩ := intervalB_bounds hlo hhi (hiN_ne_zero_of_intervalHeavy hh)
  have hgap := (intervalHeavy_iff hlo hhi).mp hh
  obtain ⟨hAn, hs1, hsn, hM1, hM2, hlen⟩ := core hA hA' hB hB' hgap hb1
  have hS : intervalS loN loD hiN hiD x =
      (intervalA loN loD hiD x ^^^ intervalB loD hiN hiD x).size := rfl
  rw [← hS] at hs1 hsn hM1 hM2 hlen
  have hsplit : (2 : ℕ) ^ x.length =
      2 ^ (x.length - intervalS loN loD hiN hiD x) * 2 ^ intervalS loN loD hiN hiD x := by
    rw [← pow_add, Nat.sub_add_cancel hsn]
  refine ⟨hs1, hsn, ?_, hM1, hM2, ?_⟩
  · rwa [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hsplit]
  · have hsplit' : (2 : ℝ) ^ x.length =
        2 ^ (x.length - intervalS loN loD hiN hiD x) * 2 ^ intervalS loN loD hiN hiD x := by
      exact_mod_cast hsplit
    rw [hsplit', ← mul_assoc] at hlen
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hlen) (pow_pos zero_lt_two _)

/-- For a heavy word, the payload's dyadic split point lies strictly inside `(a, b)`. -/
theorem dyadicMidpoint_intervalPayload {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0)
    (hb1 : (hiN x : ℝ) / hiD x ≤ 1) (hh : intervalHeavy loN loD hiN hiD x = true) :
    (loN x : ℝ) / loD x < dyadicMidpoint (intervalPayload loN loD hiN hiD x) ∧
    dyadicMidpoint (intervalPayload loN loD hiN hiD x) < (hiN x : ℝ) / hiD x := by
  obtain ⟨hs1, hsn, hZ, hM1, hM2, -⟩ := intervalHeavy_spec hlo hhi hb1 hh
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ x.length := by positivity
  have hmid : dyadicMidpoint (intervalPayload loN loD hiN hiD x) * (2 : ℝ) ^ x.length =
      (((2 * (intervalA loN loD hiD x / 2 ^ intervalS loN loD hiN hiD x) + 1) *
        2 ^ (intervalS loN loD hiN hiD x - 1) : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ x.length =
        (2 : ℝ) ^ (x.length - intervalS loN loD hiN hiD x + 1) *
          (2 : ℝ) ^ (intervalS loN loD hiN hiD x - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [dyadicMidpoint, intervalPayload, BitString.length_binaryWord hZ,
      BitString.binaryValue_binaryWord, hpow, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    push_cast
    rfl
  exact ⟨lt_of_mul_lt_mul_right (hmid.symm ▸ hM1) h2pos.le,
    lt_of_mul_lt_mul_right (hmid ▸ hM2) h2pos.le⟩

/-- Length bound for the rational-interval code: `|C(x)| ≤ |x| + 1`. -/
theorem length_intervalCompress_le {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0)
    (hb1 : (hiN x : ℝ) / hiD x ≤ 1) :
    (intervalCompress loN loD hiN hiD x).length ≤ x.length + 1 := by
  unfold intervalCompress
  split
  · next hh =>
    obtain ⟨-, -, hZ, -⟩ := intervalHeavy_spec hlo hhi hb1 hh
    rw [List.length_cons, intervalPayload, BitString.length_binaryWord hZ]
    omega
  · rw [List.length_cons]

/-- Real mass bound for the rational-interval code: `2^{|C(x)|} (b - a) ≤ 2`. -/
theorem two_pow_length_intervalCompress_mul_le {x : List Bool} (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0)
    (hb1 : (hiN x : ℝ) / hiD x ≤ 1) :
    (2 : ℝ) ^ (intervalCompress loN loD hiN hiD x).length *
      ((hiN x : ℝ) / hiD x - (loN x : ℝ) / loD x) ≤ 2 := by
  unfold intervalCompress
  split
  · next hh =>
    obtain ⟨-, -, hZ, -, -, hlen⟩ := intervalHeavy_spec hlo hhi hb1 hh
    rw [List.length_cons, intervalPayload, BitString.length_binaryWord hZ, pow_succ]
    calc (2 : ℝ) ^ (x.length - intervalS loN loD hiN hiD x) * 2 *
          ((hiN x : ℝ) / hiD x - (loN x : ℝ) / loD x)
        = (((hiN x : ℝ) / hiD x - (loN x : ℝ) / loD x) *
            (2 : ℝ) ^ (x.length - intervalS loN loD hiN hiD x)) * 2 := by ring
      _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right hlen (by norm_num)
      _ = 2 := one_mul 2
  · next hh =>
    have hle : ((hiN x : ℝ) / hiD x) * 2 ^ x.length ≤ ((loN x : ℝ) / loD x) * 2 ^ x.length + 1 :=
      le_of_not_gt fun h => hh ((intervalHeavy_iff hlo hhi).mpr h)
    rw [List.length_cons, pow_succ]
    have hdiff : ((hiN x : ℝ) / hiD x - (loN x : ℝ) / loD x) * (2 : ℝ) ^ x.length ≤ 1 := by
      rw [sub_mul]
      linarith
    calc (2 : ℝ) ^ x.length * 2 * ((hiN x : ℝ) / hiD x - (loN x : ℝ) / loD x)
        = (((hiN x : ℝ) / hiD x - (loN x : ℝ) / loD x) * (2 : ℝ) ^ x.length) * 2 := by ring
      _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right hdiff (by norm_num)
      _ = 2 := one_mul 2

/-- Rational-interval compression separates any two words whose intervals `(a(x), b(x)]` and
`(a(x'), b(x')]` are disjoint whenever `x ≠ x'`. -/
theorem intervalCompress_injective {x x' : List Bool}
    (hlo : loD x ≠ 0) (hhi : hiD x ≠ 0) (hb1 : (hiN x : ℝ) / hiD x ≤ 1)
    (hlo' : loD x' ≠ 0) (hhi' : hiD x' ≠ 0) (hb1' : (hiN x' : ℝ) / hiD x' ≤ 1)
    (hdisj : x ≠ x' → (hiN x : ℝ) / hiD x ≤ (loN x' : ℝ) / loD x' ∨
      (hiN x' : ℝ) / hiD x' ≤ (loN x : ℝ) / loD x)
    (h : intervalCompress loN loD hiN hiD x = intervalCompress loN loD hiN hiD x') : x = x' := by
  cases hh : intervalHeavy loN loD hiN hiD x <;> cases hh' : intervalHeavy loN loD hiN hiD x'
  · simpa [intervalCompress, hh, hh'] using h
  · simp [intervalCompress, hh, hh'] at h
  · simp [intervalCompress, hh, hh'] at h
  · by_contra hne
    obtain ⟨hM1, hM2⟩ := dyadicMidpoint_intervalPayload hlo hhi hb1 hh
    obtain ⟨hM1', hM2'⟩ := dyadicMidpoint_intervalPayload hlo' hhi' hb1' hh'
    simp only [intervalCompress, hh, hh', ite_true, List.cons.injEq, true_and] at h
    rw [h] at hM1 hM2
    rcases hdisj hne with hba | hba' <;> linarith

end Interval

variable (num den : List Bool → ℕ)

/-- The numerator of `D_n({y < x})`: that of the cumulative distribution at the predecessor of `x`,
or `0` at the least word. -/
@[expose] def loNum (x : List Bool) : ℕ :=
  if decide (BitString.binaryValue x = 0) then 0 else num (BitString.predWord x)

/-- The denominator of `D_n({y < x})`, matching `Cslib.Complexity.Compression.loNum`. -/
@[expose] def loDen (x : List Bool) : ℕ :=
  if decide (BitString.binaryValue x = 0) then 1 else den (BitString.predWord x)

/-- The numerator of `a = D_n({y < x})` over the common denominator `cQ`. -/
def cP (x : List Bool) : ℕ := intervalP (loNum num) den x

/-- The numerator of `b = D_n({y ≤ x})` over the common denominator `cQ`. -/
def cR (x : List Bool) : ℕ := intervalR (loDen den) num x

/-- The common denominator of `a` and `b`. -/
def cQ (x : List Bool) : ℕ := intervalQ (loDen den) den x

/-- `A = ⌊a 2^n⌋`. -/
def cA (x : List Bool) : ℕ := intervalA (loNum num) (loDen den) den x

/-- `B = ⌈b 2^n⌉ - 1`. -/
def cB (x : List Bool) : ℕ := intervalB (loDen den) num den x

/-- The number `s` of low bits after the longest common prefix of the `n`-bit words of `A`
and `B`. -/
def cS (x : List Bool) : ℕ := intervalS (loNum num) (loDen den) num den x

/-- `x` is *heavy* when `a 2^n + 1 < b 2^n`, that is `D_n(x) > 2^{-n}`. -/
@[expose] def heavy (x : List Bool) : Bool := intervalHeavy (loNum num) (loDen den) num den x

/-- **The code of Claim 20**: `1z` for a heavy word, with `z` the common prefix of the `n`-bit words
of `A` and `B`, and `0x` otherwise. -/
@[expose] def compress (x : List Bool) : List Bool :=
  intervalCompress (loNum num) (loDen den) num den x

variable {num den}

/-- The predecessor of a word is computable in polynomial time. -/
theorem predWord_polyTime : ComputableInPolyTime BitString.predWord encBits encBits := by
  unfold BitString.predWord
  exact binaryWord_polyTime ComputableInPolyTime.length_bits
    (ComputableInPolyTime.binary_sub' ComputableInPolyTime.bitsBinaryValue
      (ComputableInPolyTime.const 1))

/-- **Claim 20, running time.** The code is computable in polynomial time when the cumulative
distribution is. -/
theorem compress_polyTime (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime (compress num den) encBits encBits := by
  have _ : ComputableInPolyTime (fun x => num (BitString.predWord x)) encBits encNat :=
    hnum.comp predWord_polyTime
  have _ : ComputableInPolyTime (fun x => den (BitString.predWord x)) encBits encNat :=
    hden.comp predWord_polyTime
  exact intervalCompress_polyTime (by polytime [loNum]) (by polytime [loDen]) hnum hden

private theorem natCast_div_eq_ofReal {p q : ℕ} (hq : q ≠ 0) :
    (p : ℝ≥0∞) / q = ENNReal.ofReal ((p : ℝ) / q) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

variable (num den) in
/-- The real lower cumulative value `D_n(\{y < x\})`. -/
noncomputable def aR (x : List Bool) : ℝ := (loNum num x : ℝ) / loDen den x

variable (num den) in
/-- The real cumulative value `D_n(\{y ≤ x\})`. -/
noncomputable def bR (x : List Bool) : ℝ := (num x : ℝ) / den x

/-- The lower denominator is nonzero. -/
theorem loDen_ne_zero (hden : ∀ x, den x ≠ 0) (x : List Bool) : loDen den x ≠ 0 := by
  by_cases h : BitString.binaryValue x = 0 <;> simp [loDen, h, hden]

section Spec

variable {D : Ensemble} (hcdf : ∀ x, D.cdf x = (num x : ℝ≥0∞) / den x) (hden : ∀ x, den x ≠ 0)
include hcdf hden

/-- `D_n({y < x}) = a`. -/
theorem cdfLo_eq (x : List Bool) : D.cdfLo x = ENNReal.ofReal (aR num den x) := by
  by_cases h : BitString.binaryValue x = 0 <;>
    simp [aR, loNum, loDen, h, D.cdfLo_of_binaryValue_eq_zero, D.cdfLo_eq_cdf_predWord, hcdf,
      natCast_div_eq_ofReal (hden _)]

/-- `D_n({y ≤ x}) = b`. -/
theorem cdf_eq (x : List Bool) : D.cdf x = ENNReal.ofReal (bR num den x) :=
  (hcdf x).trans (natCast_div_eq_ofReal (hden x))

omit hcdf hden in
theorem aR_nonneg (x : List Bool) : 0 ≤ aR num den x := by
  unfold aR
  positivity

omit hcdf hden in
theorem bR_nonneg (x : List Bool) : 0 ≤ bR num den x := by
  unfold bR
  positivity

theorem bR_le_one (x : List Bool) : bR num den x ≤ 1 :=
  ENNReal.ofReal_le_one.mp (cdf_eq hcdf hden x ▸ D.cdf_le_one x)

/-- `D_n(x) = b - a`. -/
theorem dist_eq (x : List Bool) :
    D.dist x.length x = ENNReal.ofReal (bR num den x - aR num den x) := by
  have h := D.cdf_eq_cdfLo_add x
  rw [cdf_eq hcdf hden, cdfLo_eq hcdf hden] at h
  rw [ENNReal.ofReal_sub _ (aR_nonneg x), h, add_comm,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem aR_le_bR (x : List Bool) : aR num den x ≤ bR num den x := by
  refine (ENNReal.ofReal_le_ofReal_iff (bR_nonneg x)).mp ?_
  rw [← cdfLo_eq hcdf hden, ← cdf_eq hcdf hden, D.cdf_eq_cdfLo_add]
  exact le_self_add

omit hcdf in
theorem aR_mul_eq (x : List Bool) : aR num den x * 2 ^ x.length =
    ((cP num den x * 2 ^ x.length : ℕ) : ℝ) / cQ den x :=
  intervalAR_mul_eq (loDen_ne_zero hden x) (hden x)

omit hcdf in
theorem bR_mul_eq (x : List Bool) : bR num den x * 2 ^ x.length =
    ((cR num den x * 2 ^ x.length : ℕ) : ℝ) / cQ den x :=
  intervalBR_mul_eq (loDen_ne_zero hden x) (hden x)

omit hcdf in
theorem cQ_pos (x : List Bool) : 0 < cQ den x :=
  intervalQ_pos (loDen_ne_zero hden x) (hden x)

omit hcdf in
/-- A word is heavy exactly when `a 2^n + 1 < b 2^n`. -/
theorem heavy_iff (x : List Bool) : heavy num den x = true ↔
    aR num den x * 2 ^ x.length + 1 < bR num den x * 2 ^ x.length :=
  intervalHeavy_iff (loDen_ne_zero hden x) (hden x)

omit hcdf in
/-- `A ≤ a 2^n < A + 1`. -/
theorem cA_bounds (x : List Bool) : (cA num den x : ℝ) ≤ aR num den x * 2 ^ x.length ∧
    aR num den x * 2 ^ x.length < cA num den x + 1 :=
  intervalA_bounds (loDen_ne_zero hden x) (hden x)

omit hcdf in
/-- `B < b 2^n ≤ B + 1` for a heavy word. -/
theorem cB_bounds (x : List Bool) (hh : heavy num den x = true) :
    (cB num den x : ℝ) < bR num den x * 2 ^ x.length ∧
    bR num den x * 2 ^ x.length ≤ cB num den x + 1 :=
  intervalB_bounds (loDen_ne_zero hden x) (hden x) (hiN_ne_zero_of_intervalHeavy hh)

/-- The facts about a word of large probability used by Claim 20. -/
theorem heavy_spec (x : List Bool) (hh : heavy num den x = true) :
    cS num den x ≤ x.length ∧
    cA num den x / 2 ^ cS num den x < 2 ^ (x.length - cS num den x) ∧
    aR num den x * 2 ^ x.length <
      (((2 * (cA num den x / 2 ^ cS num den x) + 1) * 2 ^ (cS num den x - 1) : ℕ) : ℝ) ∧
    (((2 * (cA num den x / 2 ^ cS num den x) + 1) * 2 ^ (cS num den x - 1) : ℕ) : ℝ) <
      bR num den x * 2 ^ x.length ∧
    (bR num den x - aR num den x) * 2 ^ (x.length - cS num den x) ≤ 1 :=
  (intervalHeavy_spec (loDen_ne_zero hden x) (hden x) (bR_le_one hcdf hden x) hh).2

end Spec

section Claim

variable {D : Ensemble} (hcdf : ∀ x, D.cdf x = (num x : ℝ≥0∞) / den x) (hden : ∀ x, den x ≠ 0)
include hcdf hden

/-- **Claim 20, length.** `|C(x)| ≤ |x| + 1`. -/
theorem length_compress_le (x : List Bool) : (compress num den x).length ≤ x.length + 1 :=
  length_intervalCompress_le (loDen_ne_zero hden x) (hden x) (bR_le_one hcdf hden x)

/-- **Claim 20, compression.** `2^{|C(x)|} D_{|x|}(x) ≤ 2`, that is `|C(x)| ≤ 1 + log (1/D(x))`. -/
theorem two_pow_length_compress_mul_le (x : List Bool) :
    (2 : ℝ≥0∞) ^ (compress num den x).length * D.dist x.length x ≤ 2 := by
  rw [dist_eq hcdf hden, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (two_pow_length_intervalCompress_mul_le (loDen_ne_zero hden x) (hden x)
      (bR_le_one hcdf hden x))

/-- **Claim 20, injectivity.** The code is injective on words of each length (on all of them,
not only on the support of `D_n`). -/
theorem compress_injective {x x' : List Bool} (hlen : x.length = x'.length)
    (h : compress num den x = compress num den x') : x = x' := by
  refine intervalCompress_injective (loDen_ne_zero hden x) (hden x) (bR_le_one hcdf hden x)
    (loDen_ne_zero hden x') (hden x') (bR_le_one hcdf hden x') (fun hne => ?_) h
  have hba {u v : List Bool} (hl : u.length = v.length)
      (hlt : BitString.binaryValue u < BitString.binaryValue v) : bR num den u ≤ aR num den v :=
    (ENNReal.ofReal_le_ofReal_iff (aR_nonneg v)).mp
      (by simpa only [cdf_eq hcdf hden, cdfLo_eq hcdf hden] using D.cdf_le_cdfLo hl hlt)
  rcases lt_trichotomy (BitString.binaryValue x) (BitString.binaryValue x') with hlt | heq | hgt
  · exact Or.inl (hba hlen hlt)
  · exact (hne (BitString.binaryValue_injective_of_length_eq hlen heq)).elim
  · exact Or.inr (hba hlen.symm hgt)

/-- Heavy words of the same length with distinct values have distinct codes. -/
theorem not_compress_eq_of_lt {x x' : List Bool} (hlen : x.length = x'.length)
    (_hh : heavy num den x = true) (_hh' : heavy num den x' = true)
    (hlt : BitString.binaryValue x < BitString.binaryValue x')
    (h : compress num den x = compress num den x') : False :=
  hlt.ne (congrArg BitString.binaryValue (compress_injective hcdf hden hlen h))

end Claim

end Compression

end Cslib.Complexity
