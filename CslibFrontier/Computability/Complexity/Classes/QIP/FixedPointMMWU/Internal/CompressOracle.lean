/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Params
public import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Nat.Sqrt

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal Arithmetic, Query Reduction, and Certificates for `QIP` Oracle Compression

Internal module imported privately by
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.CompressOracle`. It provides:

* exact integer floor rounding `floorMulTwoPowDivSqrt2 x p h = ⌊x / (√2) ^ h * 2 ^ p⌋` via
  `Nat.sqrt`, together with a polynomial-space certificate requiring no polynomial value bound on
  `h` (exponents at least the bit length of `(x.natAbs * 2 ^ p) ^ 2` collapse to `0` or `-1`);
* halving-depth and per-level register metadata (`halveDepth`, `LevelMeta`, `levelAt`,
  `compressedMeta`), their polynomial encoded-length bounds, and polynomial-time certificates;
* the sum-free syntactic query reduction (`ReducedQueryKind`, `ReducedQuery`, `unhalveEntry`,
  `unhalvePure`, `padOneQuery`, `padTwoQuery`, `compressStepQuery`), its recursion identity, and
  polynomial-time certificates;
* the inverse-gap bound `qip3FpGapInv_compressed_le` and polynomial-time certificate for the
  compressed soundness threshold `1 - (1 - s) / m ^ 2`.

## Main definitions

* `Cslib.Quantum.FixedPointMMWU.Internal.floorMulTwoPowDivSqrt2`: exact integer floor of
  `x / (√2) ^ h * 2 ^ p`.
* `Cslib.Quantum.FixedPointMMWU.Internal.halveDepth`,
  `Cslib.Quantum.FixedPointMMWU.Internal.LevelMeta`,
  `Cslib.Quantum.FixedPointMMWU.Internal.compressedMeta`: iterated halving depth and metadata.
* `Cslib.Quantum.FixedPointMMWU.Internal.ReducedQueryKind`,
  `Cslib.Quantum.FixedPointMMWU.Internal.ReducedQuery`,
  `Cslib.Quantum.FixedPointMMWU.Internal.compressStepQuery`: single-term compressed-query
  reduction.

## Main results

* `Cslib.Quantum.FixedPointMMWU.Internal.floorMulTwoPowDivSqrt2_eq_floor`,
  `Cslib.Quantum.FixedPointMMWU.Internal.floorMulTwoPowDivSqrt2_ps`: exactness and
  polynomial-space computability of `floorMulTwoPowDivSqrt2`.
* `Cslib.Quantum.FixedPointMMWU.Internal.compressedMeta_pt`,
  `Cslib.Quantum.FixedPointMMWU.Internal.unhalvePure_pt`,
  `Cslib.Quantum.FixedPointMMWU.Internal.padQuery_pt`,
  `Cslib.Quantum.FixedPointMMWU.Internal.finishUnhalve_pt`: polynomial-time certificates for
  metadata and sum-free query reduction.
* `Cslib.Quantum.FixedPointMMWU.Internal.qip3FpGapInv_compressed_le`: polynomial inverse-gap bound
  after `m`-to-`3` compression.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum.FixedPointMMWU.Internal

open Turing.MultiTapeTM

/-! ### Exact Floor Rounding of `x / (√2) ^ h * 2 ^ p` -/

/-- Exact integer floor `⌊(x : ℝ) / (√2) ^ h * 2 ^ p⌋`, computed uniformly for even and odd `h` via
integer square root and division. -/
@[expose] def floorMulTwoPowDivSqrt2 (x : ℤ) (p h : ℕ) : ℤ :=
  let s := x.natAbs * 2 ^ p
  let n := s * s
  let d := 2 ^ h
  let q := Nat.sqrt (n / d)
  if x < 0 then
    if q * q * d = n then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)
  else
    (q : ℤ)

private theorem sqrt_div_two_pow_bounds (a p h : ℕ) :
    let n := (a * 2 ^ p) * (a * 2 ^ p)
    let d := 2 ^ h
    let q := Nat.sqrt (n / d)
    let r : ℝ := (a : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p
    (q : ℝ) ≤ r ∧ r < (q : ℝ) + 1 ∧ (q * q * d = n → (q : ℝ) = r) ∧
      (q * q * d ≠ n → (q : ℝ) < r) := by
  intro n d q r
  have hd_pos : 0 < d := Nat.two_pow_pos h
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hr0 : 0 ≤ r := by positivity
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsq2 : ((Real.sqrt 2) ^ h) ^ 2 = (d : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
    simp [d]
  have hrsq : r ^ 2 = (n : ℝ) / (d : ℝ) := by
    have hpow : r ^ 2 = ((a : ℝ) * (2 : ℝ) ^ p) ^ 2 / ((Real.sqrt 2) ^ h) ^ 2 := by
      dsimp only [r]
      ring
    rw [hpow, hsq2]
    congr 1
    simp [n, sq]
  have hlo_nat : q * q * d ≤ n := (Nat.le_div_iff_mul_le hd_pos).mp (Nat.sqrt_le (n / d))
  have hhi_nat : n < (q + 1) * (q + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd_pos).mp (Nat.lt_succ_sqrt (n / d))
  have hlo_sq : (q : ℝ) ^ 2 ≤ r ^ 2 := by
    rw [hrsq, le_div_iff₀ hdR]
    exact_mod_cast (show q ^ 2 * d ≤ n by simpa only [sq] using hlo_nat)
  have hhi_sq : r ^ 2 < ((q : ℝ) + 1) ^ 2 := by
    rw [hrsq, div_lt_iff₀ hdR]
    have hc : (n : ℝ) < ((q + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) := by
      exact_mod_cast (show n < (q + 1) ^ 2 * d by simpa only [sq] using hhi_nat)
    simpa only [Nat.cast_add, Nat.cast_one] using hc
  refine ⟨by nlinarith, by nlinarith, fun heq => ?_, fun hne => ?_⟩
  · have hsq : (q : ℝ) ^ 2 = r ^ 2 := by
      rw [hrsq, eq_div_iff hdR.ne']
      exact_mod_cast (show q ^ 2 * d = n by simpa only [sq] using heq)
    nlinarith
  · have hsq : (q : ℝ) ^ 2 < r ^ 2 := by
      rw [hrsq, lt_div_iff₀ hdR]
      exact_mod_cast (show q ^ 2 * d < n by simpa only [sq] using lt_of_le_of_ne hlo_nat hne)
    nlinarith

/-- `floorMulTwoPowDivSqrt2` equals the exact real floor `⌊x / (√2) ^ h * 2 ^ p⌋`. -/
theorem floorMulTwoPowDivSqrt2_eq_floor (x : ℤ) (p h : ℕ) :
    floorMulTwoPowDivSqrt2 x p h = ⌊(x : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p⌋ := by
  set n := (x.natAbs * 2 ^ p) * (x.natAbs * 2 ^ p)
  set d := 2 ^ h
  set q := Nat.sqrt (n / d)
  set r : ℝ := (x.natAbs : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p
  obtain ⟨hlo, hhi, heq_imp, hne_imp⟩ := sqrt_div_two_pow_bounds x.natAbs p h
  have hdef : floorMulTwoPowDivSqrt2 x p h =
      if x < 0 then (if q * q * d = n then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)) else (q : ℤ) := rfl
  rw [hdef, eq_comm, Int.floor_eq_iff]
  by_cases hx : x < 0
  · have hxR : (x : ℝ) = -(x.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hx, Int.cast_neg, neg_neg]
    have hval : (x : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p = -r := by
      simp only [hxR, r, neg_div, neg_mul]
    rw [hval, ite_eq_left hx]
    by_cases heq : q * q * d = n
    · have hqr : (q : ℝ) = r := heq_imp heq
      rw [ite_eq_left heq, Int.cast_neg, Int.cast_natCast]
      constructor <;> linarith
    · have hqr : (q : ℝ) < r := hne_imp heq
      rw [ite_eq_right heq, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
  · have hxR : (x : ℝ) = (x.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hx)]
    rw [hxR, ite_eq_right hx, Int.cast_natCast]
    exact ⟨hlo, hhi⟩

private def floorSqrt2Core (x : ℤ) (n h d : ℕ) : ℤ :=
  if n.size ≤ h then
    if x < 0 then -1 else 0
  else
    let q := Nat.sqrt (n / d)
    if x < 0 then
      if q * q * d = n then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)
    else
      (q : ℤ)

private theorem floorMulTwoPowDivSqrt2_eq_core (x : ℤ) (p h : ℕ) :
    let n := (x.natAbs * 2 ^ p) * (x.natAbs * 2 ^ p)
    floorMulTwoPowDivSqrt2 x p h = floorSqrt2Core x n h (2 ^ (if n.size ≤ h then 0 else h)) := by
  intro n
  have hlhs : floorMulTwoPowDivSqrt2 x p h =
      if x < 0 then
        if Nat.sqrt (n / 2 ^ h) * Nat.sqrt (n / 2 ^ h) * 2 ^ h = n then
          -(Nat.sqrt (n / 2 ^ h) : ℤ)
        else -((Nat.sqrt (n / 2 ^ h) + 1 : ℕ) : ℤ)
      else (Nat.sqrt (n / 2 ^ h) : ℤ) := rfl
  rw [hlhs]
  dsimp only [floorSqrt2Core]
  by_cases hle : n.size ≤ h
  · have hlt : n < 2 ^ h :=
      (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    rw [ite_eq_left hle, Nat.div_eq_of_lt hlt, Nat.sqrt_zero]
    by_cases hx : x < 0
    · have hna : 0 < x.natAbs := Int.natAbs_pos.mpr (ne_of_lt hx)
      have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hna (Nat.two_pow_pos p))
        (Nat.mul_pos hna (Nat.two_pow_pos p))
      rw [ite_eq_left hx, ite_eq_left hx, zero_mul, zero_mul, ite_eq_right hn.ne, zero_add,
        Nat.cast_one]
    · rw [ite_eq_right hx, ite_eq_right hx, Nat.cast_zero]
  · rw [ite_eq_right hle, ite_eq_right hle]

/-! ### Halving Depth and Per-Level Metadata -/

/-- Strictly decreasing message count for `halveMessages` when `4 ≤ m`. -/
theorem halveMessages_lt_self {m : ℕ} (hm : 4 ≤ m) : halveMessages m < m := by
  unfold halveMessages
  omega

/-- `halveMessages m` stays at least `3` whenever `4 ≤ m`. -/
theorem three_le_halveMessages {m : ℕ} (hm : 4 ≤ m) : 3 ≤ halveMessages m := by
  unfold halveMessages
  omega

/-- Row-major pairing bound `a * d + b < c * d` for `a < c` and `b < d`. -/
theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  simpa only [mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt ha hb

/-- Number of `halveMessages` steps needed to reduce `m` below `4`. -/
@[expose] def halveDepth (m : ℕ) : ℕ :=
  if h : 4 ≤ m then halveDepth (halveMessages m) + 1 else 0
termination_by m
decreasing_by exact halveMessages_lt_self h

/-- `halveDepth m = 0` for `m < 4`. -/
theorem halveDepth_of_lt_four {m : ℕ} (hm : m < 4) : halveDepth m = 0 := by
  rw [halveDepth]
  simp [show ¬ 4 ≤ m by omega]

/-- One-step recursion for `halveDepth` when `4 ≤ m`. -/
theorem halveDepth_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    halveDepth m = halveDepth (halveMessages m) + 1 := by
  rw [halveDepth]
  simp [hm]

private theorem two_pow_halveDepth_le_sub :
    ∀ {m : ℕ}, 4 ≤ m → 2 ^ halveDepth m ≤ 2 * (m / 2 - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rw [halveDepth_of_four_le hm, pow_succ]
    by_cases h4 : 4 ≤ halveMessages m
    · have hih := ih (halveMessages m) (halveMessages_lt_self hm) h4
      have hdiv : halveMessages m / 2 = (m / 2 + 1) / 2 := by
        unfold halveMessages
        omega
      omega
    · rw [halveDepth_of_lt_four (by omega)]
      omega

/-- `2 ^ halveDepth m ≤ m` for every `1 ≤ m`. -/
private theorem two_pow_halveDepth_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ halveDepth m ≤ m := by
  by_cases h4 : 4 ≤ m
  · have h := two_pow_halveDepth_le_sub h4
    omega
  · rw [halveDepth_of_lt_four (by omega)]
    omega

/-- `halveDepth m` is bounded by the binary bit length `m.size` for every `m`. -/
private theorem halveDepth_le_size (m : ℕ) : halveDepth m ≤ m.size := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [halveDepth_of_lt_four]
  · have hlt : 2 ^ halveDepth m < 2 ^ m.size :=
      (two_pow_halveDepth_le hm).trans_lt (Nat.lt_size_self m)
    exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp hlt).le

/-- Message count, register dimensions, and initial basis indices at one halving level. -/
structure LevelMeta where
  /-- Message count at this level. -/
  msg : ℕ
  /-- Private-register dimension. -/
  dV : ℕ
  /-- Message-register dimension. -/
  dM : ℕ
  /-- Initial private-register index. -/
  v0 : ℕ
  /-- Initial message-register index. -/
  m0 : ℕ

/-- Right-nested framed binary encoding of `LevelMeta`. -/
enc_structure encLevelMeta : LevelMeta where
  msg : encNat, dV : encNat, dM : encNat, v0 : encNat, m0 : encNat

/-- Advance `LevelMeta` by one round-halving step (identity once `msg < 4`). -/
@[expose] def halveMetaStep (s : LevelMeta) : LevelMeta :=
  if 4 ≤ s.msg then
    ⟨halveMessages s.msg, 8 * s.dV, 2 * (s.dV * s.dM), 8 * s.v0, 2 * (s.m0 * s.dV + s.v0)⟩
  else
    s

/-- Metadata after `j` applications of `halveMetaStep`. -/
@[expose] def levelAt (s : LevelMeta) (j : ℕ) : LevelMeta :=
  halveMetaStep^[j] s

private theorem levelAt_zero (s : LevelMeta) : levelAt s 0 = s := rfl

private theorem levelAt_succ (s : LevelMeta) (j : ℕ) :
    levelAt s (j + 1) = levelAt (halveMetaStep s) j :=
  Function.iterate_succ_apply halveMetaStep j s

private theorem levelAt_msg_le (s : LevelMeta) (j : ℕ) : (levelAt s j).msg ≤ s.msg := by
  induction j generalizing s with
  | zero => exact le_rfl
  | succ j ih =>
    rw [levelAt_succ]
    refine (ih _).trans ?_
    dsimp only [halveMetaStep]
    split_ifs with h
    · exact (halveMessages_lt_self h).le
    · exact le_rfl

private theorem levelAt_eq_of_lt_four {s : LevelMeta} (hs : s.msg < 4) (j : ℕ) :
    levelAt s j = s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [levelAt_succ, show halveMetaStep s = s by simp [halveMetaStep, show ¬ 4 ≤ s.msg by omega],
      ih]

private theorem levelAt_eq_of_depth_le (s : LevelMeta) {j : ℕ} (hj : halveDepth s.msg ≤ j) :
    levelAt s j = levelAt s (halveDepth s.msg) := by
  induction j generalizing s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj]
  | succ j ih =>
    by_cases h4 : 4 ≤ s.msg
    · rw [halveDepth_of_four_le h4] at hj ⊢
      rw [levelAt_succ, levelAt_succ]
      have hmsg : (halveMetaStep s).msg = halveMessages s.msg := by simp [halveMetaStep, h4]
      rw [← hmsg] at hj ⊢
      exact ih (halveMetaStep s) (Nat.le_of_succ_le_succ hj)
    · rw [halveDepth_of_lt_four (by omega), levelAt_zero, levelAt_eq_of_lt_four (by omega)]

/-- Metadata of the `3`-message compressed verifier (leaving `m ∈ {0, 1, 3}` unchanged). -/
@[expose] def compressedMeta (m dV dM v0 m0 : ℕ) : LevelMeta :=
  if 4 ≤ m then
    levelAt ⟨m, dV, dM, v0, m0⟩ (halveDepth m)
  else if m = 2 then
    ⟨3, dV * dM, dM, v0 * dM + m0, m0⟩
  else
    ⟨m, dV, dM, v0, m0⟩

/-- One-step recursion equation for `compressedMeta` when `4 ≤ m`. -/
theorem compressedMeta_of_four_le {m : ℕ} (hm : 4 ≤ m) (dV dM v0 m0 : ℕ) :
    compressedMeta m dV dM v0 m0 =
      compressedMeta (halveMessages m) (8 * dV) (2 * (dV * dM)) (8 * v0)
        (2 * (m0 * dV + v0)) := by
  have hstep : halveMetaStep ⟨m, dV, dM, v0, m0⟩ =
      ⟨halveMessages m, 8 * dV, 2 * (dV * dM), 8 * v0, 2 * (m0 * dV + v0)⟩ := by
    simp [halveMetaStep, hm]
  have h3 := three_le_halveMessages hm
  dsimp only [compressedMeta]
  rw [ite_eq_left hm, halveDepth_of_four_le hm, levelAt_succ, hstep]
  by_cases h4 : 4 ≤ halveMessages m
  · rw [ite_eq_left h4]
  · rw [ite_eq_right h4, ite_eq_right (by omega), halveDepth_of_lt_four (by omega), levelAt_zero]

/-- The `ok` bit (bit 1) of a low-bit-packed `HalveVReg` index. -/
@[expose] def halveOkBit (x : ℕ) : Bool :=
  decide (x / 2 % 2 = 1)

/-! ### Sum-Free Syntactic Query Reduction -/

/-- Outcome tag of reducing a compressed verifier-step entry query to the base verifier. -/
inductive ReducedQueryKind where
  /-- The matrix entry is identically `0`. -/
  | zero
  /-- The matrix entry is the real constant `(-1) ^ neg / (√2) ^ hPow`. -/
  | const
  /-- The matrix entry is `(-1) ^ neg / (√2) ^ hPow` times the (optionally conjugated)
  base entry. -/
  | base
  deriving @[expose] DecidableEq, Inhabited

private def ReducedQueryKind.toNat : ReducedQueryKind → ℕ
  | .zero => 0
  | .const => 1
  | .base => 2

private theorem ReducedQueryKind.toNat_injective : Function.Injective ReducedQueryKind.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [ReducedQueryKind.toNat]

/-- `ReducedQueryKind` has three constructors and is therefore finite. -/
instance : Finite ReducedQueryKind :=
  Finite.of_injective (fun k : ReducedQueryKind => (⟨k.toNat, by cases k <;> decide⟩ : Fin 3))
    fun _ _ h => ReducedQueryKind.toNat_injective (congrArg Fin.val h)

/-- Binary encoding of `ReducedQueryKind` via `0, 1, 2`. -/
def encReducedQueryKind : ReducedQueryKind ↪ List Bool :=
  ⟨fun k => encNat k.toNat,
    fun _ _ h => ReducedQueryKind.toNat_injective (encNat.injective h)⟩

private theorem length_encReducedQueryKind_le (k : ReducedQueryKind) :
    (encReducedQueryKind k).length ≤ 2 := by
  cases k <;> decide

/-- Single-term symbolic representation of a compressed verifier-step matrix entry in terms of at
most one base-verifier entry `(stepIdx, rowV, rowM, colV, colM)`. -/
structure ReducedQuery where
  /-- Whether the entry is zero, a constant `±1 / (√2) ^ hPow`, or a scaled base entry. -/
  kind : ReducedQueryKind
  /-- Sign flag: `true` multiplies by `-1`. -/
  neg : Bool
  /-- Accumulated denominator exponent of `√2`. -/
  hPow : ℕ
  /-- Conjugation flag applied to the base entry when `kind = .base`. -/
  conj : Bool
  /-- Base verifier step index. -/
  stepIdx : ℕ
  /-- Base row private-register index. -/
  rowV : ℕ
  /-- Base row message-register index. -/
  rowM : ℕ
  /-- Base column private-register index. -/
  colV : ℕ
  /-- Base column message-register index. -/
  colM : ℕ
  deriving @[expose] DecidableEq, Inhabited

/-- Right-nested framed binary encoding of `ReducedQuery`. -/
enc_structure encReducedQuery : ReducedQuery where
  kind : encReducedQueryKind, neg : encBool, hPow : encNat, conj : encBool,
  stepIdx : encNat, rowV : encNat, rowM : encNat, colV : encNat, colM : encNat

/-- The identically zero `ReducedQuery`. -/
@[expose] def ReducedQuery.mkZero : ReducedQuery :=
  ⟨.zero, false, 0, false, 0, 0, 0, 0, 0⟩

/-- A constant `(-1) ^ neg / (√2) ^ hPow` `ReducedQuery`. -/
@[expose] def ReducedQuery.mkConst (neg : Bool) (hPow : ℕ) : ReducedQuery :=
  ⟨.const, neg, hPow, false, 0, 0, 0, 0, 0⟩

/-- An unscaled, unconjugated base `ReducedQuery` at `(t, rV, rM, cV, cM)`. -/
@[expose] def ReducedQuery.ofCoords (t rV rM cV cM : ℕ) : ReducedQuery :=
  ⟨.base, false, 0, false, t, rV, rM, cV, cM⟩

/-- In-bounds predicate for the base coordinates of a `ReducedQuery` (or raw query). -/
@[expose] def coordsInBounds (m dV dM t rV rM cV cM : ℕ) : Prop :=
  t < m / 2 + 1 ∧ rV < dV ∧ rM < dM ∧ cV < dV ∧ cM < dM

/-- Real scalar factor `(-1) ^ neg / (√2) ^ hPow` in `ℂ`. -/
@[expose] noncomputable def sqrt2Factor (neg : Bool) (hPow : ℕ) : ℂ :=
  (if neg then (-1 : ℂ) else 1) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hPow

/-- Evaluate a `ReducedQuery` against a base entry function `f t rV rM cV cM : ℂ`. -/
@[expose] noncomputable def ReducedQuery.eval (rq : ReducedQuery)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  match rq.kind with
  | .zero => 0
  | .const => sqrt2Factor rq.neg rq.hPow
  | .base =>
    let z := f rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM
    sqrt2Factor rq.neg rq.hPow * (if rq.conj then star z else z)

/-- Substitute `inner` for the base entry of `outer` when `outer.kind = .base`. -/
@[expose] def ReducedQuery.compose (outer inner : ReducedQuery) : ReducedQuery :=
  match outer.kind with
  | .zero => outer
  | .const => outer
  | .base =>
    match inner.kind with
    | .zero => .mkZero
    | .const => .mkConst (xor outer.neg inner.neg) (outer.hPow + inner.hPow)
    | .base => ⟨.base, xor outer.neg inner.neg, outer.hPow + inner.hPow,
        xor outer.conj inner.conj, inner.stepIdx, inner.rowV, inner.rowM, inner.colV, inner.colM⟩

private theorem star_sqrt2Factor (neg : Bool) (hPow : ℕ) :
    star (sqrt2Factor neg hPow) = sqrt2Factor neg hPow := by
  dsimp only [sqrt2Factor]
  rw [Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal]
  cases neg <;> simp

private theorem sqrt2Factor_mul (n₁ n₂ : Bool) (h₁ h₂ : ℕ) :
    sqrt2Factor n₁ h₁ * sqrt2Factor n₂ h₂ = sqrt2Factor (xor n₁ n₂) (h₁ + h₂) := by
  dsimp only [sqrt2Factor]
  rw [div_mul_div_comm, ← pow_add]
  cases n₁ <;> cases n₂ <;> simp

/-- Soundness of `ReducedQuery.compose`. -/
theorem ReducedQuery.eval_compose (outer inner : ReducedQuery)
    {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (h : outer.kind = .base →
      f outer.stepIdx outer.rowV outer.rowM outer.colV outer.colM = inner.eval g) :
    (outer.compose inner).eval g = outer.eval f := by
  rcases outer with ⟨ko, no, ho, co, t₀, rVo, rMo, cVo, cMo⟩
  cases ko with
  | zero => rfl
  | const => rfl
  | base =>
    have hf := h rfl
    rcases inner with ⟨ki, ni, hi, ci, ti, rVi, rMi, cVi, cMi⟩
    cases ki with
    | zero =>
      simp only [ReducedQuery.compose, ReducedQuery.mkZero, ReducedQuery.eval, hf]
      cases co <;> simp
    | const =>
      simp only [ReducedQuery.compose, ReducedQuery.mkConst, ReducedQuery.eval, hf,
        ← sqrt2Factor_mul]
      cases co <;> simp [star_sqrt2Factor]
    | base =>
      simp only [ReducedQuery.compose, ReducedQuery.eval, hf, ← sqrt2Factor_mul]
      cases co <;> cases ci <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, star_mul', star_sqrt2Factor, star_star, mul_assoc]

/-- Coordinate validity and `hPow` propagation through `ReducedQuery.compose`. -/
theorem ReducedQuery.compose_bounds (outer inner : ReducedQuery) {m dV dM h₁ h₂ : ℕ}
    (ho : outer.hPow ≤ h₁)
    (hi : outer.kind = .base →
      (inner.kind = .base →
        coordsInBounds m dV dM inner.stepIdx inner.rowV inner.rowM inner.colV inner.colM) ∧
      inner.hPow ≤ h₂) :
    ((outer.compose inner).kind = .base →
      coordsInBounds m dV dM (outer.compose inner).stepIdx (outer.compose inner).rowV
        (outer.compose inner).rowM (outer.compose inner).colV (outer.compose inner).colM) ∧
    (outer.compose inner).hPow ≤ h₁ + h₂ := by
  rcases outer with ⟨ko, no, ho', co, t₀, rVo, rMo, cVo, cMo⟩
  cases ko with
  | zero => exact ⟨(fun hb => nomatch hb), Nat.le_trans ho (Nat.le_add_right _ _)⟩
  | const => exact ⟨(fun hb => nomatch hb), Nat.le_trans ho (Nat.le_add_right _ _)⟩
  | base =>
    obtain ⟨hbd, hh⟩ := hi rfl
    rcases inner with ⟨ki, ni, hi', ci, ti, rVi, rMi, cVi, cMi⟩
    cases ki with
    | zero => exact ⟨(fun hb => nomatch hb), Nat.zero_le _⟩
    | const => exact ⟨(fun hb => nomatch hb), Nat.add_le_add ho hh⟩
    | base => exact ⟨fun _ => hbd rfl, Nat.add_le_add ho hh⟩

/-- One-step reduction for `step 0` of `halveVerifier`. -/
@[expose] def unhalveStepZero (s : LevelMeta) (rV rM cV cM : ℕ) : ReducedQuery :=
  let coin := decide (rV % 2 = 1)
  let ok := decide (rV / 2 % 2 = 1)
  let tb := decide (rV / 4 % 2 = 1)
  let v := rV / 8
  let mb := decide (rM % 2 = 1)
  let mv := rM / 2 % s.dV
  let mm := rM / 2 / s.dV
  let coin' := decide (cV % 2 = 1)
  let ok' := decide (cV / 2 % 2 = 1)
  let tb' := decide (cV / 4 % 2 = 1)
  let v' := cV / 8
  let mb' := decide (cM % 2 = 1)
  let mv' := cM / 2 % s.dV
  let mm' := cM / 2 / s.dV
  if (ok == ok') && (tb == mb') && (mb == xor tb' coin) && decide (mv = v') then
    if coin then
      ⟨.base, coin', 1, false, s.msg / 2 / 2, v, mm, mv', mm'⟩
    else if decide (v = mv') && decide (mm = mm') then
      .mkConst false 1
    else .mkZero
  else .mkZero

/-- One-step reduction for `step t` (`t ≠ 0`) of `halveVerifier`, given `accBit` for `rV / 8`. -/
@[expose] def unhalveStepSucc (s : LevelMeta) (accBit : Bool) (t rV rM cV cM : ℕ) : ReducedQuery :=
  let coin := decide (rV % 2 = 1)
  let ok := decide (rV / 2 % 2 = 1)
  let tb := decide (rV / 4 % 2 = 1)
  let v := rV / 8
  let mb := decide (rM % 2 = 1)
  let mv := rM / 2 % s.dV
  let mm := rM / 2 / s.dV
  let coin' := decide (cV % 2 = 1)
  let ok' := decide (cV / 2 % 2 = 1)
  let tb' := decide (cV / 4 % 2 = 1)
  let v' := cV / 8
  let mb' := decide (cM % 2 = 1)
  let mv' := cM / 2 % s.dV
  let mm' := cM / 2 / s.dV
  let mid := s.msg / 2 / 2
  let flip :=
    if coin then decide (t = halveMessages s.msg / 2) && accBit
    else decide (t = mid) && decide (v = s.v0) && (!decide (s.msg % 2 = 0) || decide (mm = s.m0))
  if (coin == coin') && (ok == xor ok' flip) && (tb == tb') && (mb == mb') && decide (mv = mv') then
    if coin then
      ⟨.base, false, 0, false, mid + t, v, mm, v', mm'⟩
    else if t ≤ mid then
      ⟨.base, false, 0, true, mid - t, v', mm', v, mm⟩
    else if decide (v = v') && decide (mm = mm') then
      .mkConst false 0
    else .mkZero
  else .mkZero

/-- One-step reduction for any step `t` of `halveVerifier`. -/
@[expose] def unhalveEntry (s : LevelMeta) (accBit : Bool) (t rV rM cV cM : ℕ) : ReducedQuery :=
  if t = 0 then unhalveStepZero s rV rM cV cM else unhalveStepSucc s accBit t rV rM cV cM

/-- Query reduction for the `m = 1` padding to `3` messages. -/
@[expose] def padOneQuery (t rV rM cV cM : ℕ) : ReducedQuery :=
  if t = 0 then .ofCoords 0 rV rM cV cM
  else if decide (rV = cV) && decide (rM = cM) then .mkConst false 0
  else .mkZero

/-- Query reduction for the `m = 2` padding to `3` messages. -/
@[expose] def padTwoQuery (dM t rV rM cV cM : ℕ) : ReducedQuery :=
  let v := rV / dM
  let tm := rV % dM
  let v' := cV / dM
  let tm' := cV % dM
  if t = 0 then
    if tm = cM then .ofCoords 0 v rM v' tm' else .mkZero
  else
    if tm = tm' then .ofCoords 1 v rM v' cM else .mkZero

/-- Loop state for the oracle-free upper halving layers (`lvl` descending to `1`). -/
structure UnhalveState where
  /-- Current halving level (stops at `≤ 1`). -/
  lvl : ℕ
  /-- Accumulated reduced query at level `lvl`. -/
  rq : ReducedQuery

private enc_structure encUnhalveState : UnhalveState where
  lvl : encNat, rq : encReducedQuery

/-- One oracle-free downward step from level `lvl ≥ 2` to `lvl - 1`. -/
@[expose] def unhalveLoopStep (s₀ : LevelMeta) (st : UnhalveState) : UnhalveState :=
  if st.lvl ≤ 1 then st
  else
    let j := st.lvl - 1
    let rq := st.rq
    let inner := unhalveEntry (levelAt s₀ j) (halveOkBit (rq.rowV / 8))
      rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM
    ⟨j, rq.compose inner⟩

/-- Oracle-free reduction from level `k` down to level `1` in `s₀.msg.size` iterations. -/
@[expose] def unhalvePure (s₀ : LevelMeta) (k : ℕ) (rq : ReducedQuery) : ReducedQuery :=
  ((unhalveLoopStep s₀)^[s₀.msg.size] ⟨k, rq⟩).rq

private def unhalvePureAux (s₀ : LevelMeta) : ℕ → ReducedQuery → ReducedQuery
  | 0, rq => rq
  | 1, rq => rq
  | j + 2, rq =>
    unhalvePureAux s₀ (j + 1) (rq.compose (unhalveEntry (levelAt s₀ (j + 1))
      (halveOkBit (rq.rowV / 8)) rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM))

private def unhalveDown (s₀ : LevelMeta) (accBase : ℕ → Bool) : ℕ → ReducedQuery → ReducedQuery
  | 0, rq => rq
  | 1, rq =>
    rq.compose (unhalveEntry s₀ (accBase (rq.rowV / 8))
      rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM)
  | j + 2, rq =>
    unhalveDown s₀ accBase (j + 1) (rq.compose (unhalveEntry (levelAt s₀ (j + 1))
      (halveOkBit (rq.rowV / 8)) rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM))

private theorem unhalveLoopStep_iterate_eq (s₀ : LevelMeta) :
    ∀ (n k : ℕ) (rq : ReducedQuery), k ≤ n + 1 →
      ((unhalveLoopStep s₀)^[n] ⟨k, rq⟩).rq = unhalvePureAux s₀ k rq
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, _ + 2, _, hk => by omega
  | n + 1, 0, rq, _ => by
    rw [Function.iterate_succ_apply]
    simpa [unhalveLoopStep, unhalvePureAux] using unhalveLoopStep_iterate_eq s₀ n 0 rq (by omega)
  | n + 1, 1, rq, _ => by
    rw [Function.iterate_succ_apply]
    simpa [unhalveLoopStep, unhalvePureAux] using unhalveLoopStep_iterate_eq s₀ n 1 rq (by omega)
  | n + 1, j + 2, rq, hk => by
    rw [Function.iterate_succ_apply]
    have hst : unhalveLoopStep s₀ ⟨j + 2, rq⟩ =
        ⟨j + 1, rq.compose (unhalveEntry (levelAt s₀ (j + 1)) (halveOkBit (rq.rowV / 8))
          rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM)⟩ := by
      simp [unhalveLoopStep]
    rw [hst, unhalveLoopStep_iterate_eq s₀ n (j + 1) _ (by omega)]
    rfl

private theorem unhalveDown_eq_pureAux (s₀ : LevelMeta) (accBase : ℕ → Bool) :
    ∀ (k : ℕ) (rq : ReducedQuery),
      unhalveDown s₀ accBase (k + 1) rq =
        let rq₁ := unhalvePureAux s₀ (k + 1) rq
        rq₁.compose (unhalveEntry s₀ (accBase (rq₁.rowV / 8))
          rq₁.stepIdx rq₁.rowV rq₁.rowM rq₁.colV rq₁.colM)
  | 0, _ => rfl
  | j + 1, _ => unhalveDown_eq_pureAux s₀ accBase j _

private theorem unhalveDown_succ (s₀ : LevelMeta) (accBase : ℕ → Bool) :
    ∀ (k : ℕ) (rq : ReducedQuery),
      unhalveDown s₀ accBase (k + 1) rq =
        let rq₁ := unhalveDown (halveMetaStep s₀) halveOkBit k rq
        rq₁.compose (unhalveEntry s₀ (accBase (rq₁.rowV / 8))
          rq₁.stepIdx rq₁.rowV rq₁.rowM rq₁.colV rq₁.colM)
  | 0, _ => rfl
  | 1, rq => by
    change unhalveDown s₀ accBase 1 (rq.compose (unhalveEntry (levelAt s₀ 1) _ _ _ _ _ _)) = _
    rw [levelAt_succ, levelAt_zero]
    rfl
  | j + 2, rq => by
    let rq' := rq.compose (unhalveEntry (levelAt (halveMetaStep s₀) (j + 1))
      (halveOkBit (rq.rowV / 8)) rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM)
    have hl : levelAt s₀ (j + 2) = levelAt (halveMetaStep s₀) (j + 1) := levelAt_succ s₀ (j + 1)
    change unhalveDown s₀ accBase (j + 1 + 1)
      (rq.compose (unhalveEntry (levelAt s₀ (j + 2))
        (halveOkBit (rq.rowV / 8)) rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM)) = _
    rw [hl]
    exact unhalveDown_succ s₀ accBase (j + 1) rq'

/-- Sum-free reduction of a `3`-message entry query `(t, rV, rM, cV, cM)` on
`compressToThreeVerifier` to a single `ReducedQuery` on the base verifier. For `m = 0`, returns
`ReducedQuery.ofCoords` unchanged. -/
@[expose] def compressStepQuery (m dV dM v0 m0 : ℕ) (accBase : ℕ → Bool)
    (t rV rM cV cM : ℕ) : ReducedQuery :=
  if 4 ≤ m then
    let s₀ : LevelMeta := ⟨m, dV, dM, v0, m0⟩
    let rq₁ := unhalvePure s₀ (halveDepth m) (.ofCoords t rV rM cV cM)
    rq₁.compose (unhalveEntry s₀ (accBase (rq₁.rowV / 8))
      rq₁.stepIdx rq₁.rowV rq₁.rowM rq₁.colV rq₁.colM)
  else if m = 1 then padOneQuery t rV rM cV cM
  else if m = 2 then padTwoQuery dM t rV rM cV cM
  else .ofCoords t rV rM cV cM

private theorem compressStepQuery_eq_unhalveDown {m : ℕ} (hm : 3 ≤ m) (dV dM v0 m0 : ℕ)
    (accBase : ℕ → Bool) (t rV rM cV cM : ℕ) :
    compressStepQuery m dV dM v0 m0 accBase t rV rM cV cM =
      unhalveDown ⟨m, dV, dM, v0, m0⟩ accBase (halveDepth m) (.ofCoords t rV rM cV cM) := by
  dsimp only [compressStepQuery]
  by_cases h4 : 4 ≤ m
  · rw [ite_eq_left h4]
    have hpure : unhalvePure ⟨m, dV, dM, v0, m0⟩ (halveDepth m) (.ofCoords t rV rM cV cM) =
        unhalvePureAux ⟨m, dV, dM, v0, m0⟩ (halveDepth m) (.ofCoords t rV rM cV cM) :=
      unhalveLoopStep_iterate_eq _ m.size (halveDepth m) _ ((halveDepth_le_size m).trans (by omega))
    rw [hpure, halveDepth_of_four_le h4, ← unhalveDown_eq_pureAux]
  · have hm3 : m = 3 := by omega
    subst hm3
    simp [halveDepth_of_lt_four, unhalveDown]

/-- One-step recursion equation for `compressStepQuery` when `4 ≤ m`. -/
theorem compressStepQuery_of_four_le {m : ℕ} (hm : 4 ≤ m) (dV dM v0 m0 : ℕ)
    (accBase : ℕ → Bool) (t rV rM cV cM : ℕ) :
    compressStepQuery m dV dM v0 m0 accBase t rV rM cV cM =
      let rq₁ := compressStepQuery (halveMessages m) (8 * dV) (2 * (dV * dM)) (8 * v0)
        (2 * (m0 * dV + v0)) halveOkBit t rV rM cV cM
      rq₁.compose (unhalveEntry ⟨m, dV, dM, v0, m0⟩ (accBase (rq₁.rowV / 8))
        rq₁.stepIdx rq₁.rowV rq₁.rowM rq₁.colV rq₁.colM) := by
  rw [compressStepQuery_eq_unhalveDown (by omega), halveDepth_of_four_le hm, unhalveDown_succ,
    show halveMetaStep ⟨m, dV, dM, v0, m0⟩ =
      ⟨halveMessages m, 8 * dV, 2 * (dV * dM), 8 * v0, 2 * (m0 * dV + v0)⟩ by
      simp [halveMetaStep, hm],
    ← compressStepQuery_eq_unhalveDown (three_le_halveMessages hm)]

/-! ### Encoded-Length Bounds -/

/-- Input bundle for the final (level `1 → 0`) halving step. -/
structure FinishIn where
  /-- Base-level metadata. -/
  lvlMeta : LevelMeta
  /-- Reduced query at level `1`. -/
  rq : ReducedQuery
  /-- Base accepting-predicate bit for `rq.rowV / 8`. -/
  accBit : Bool

/-- Right-nested framed binary encoding of `FinishIn`. -/
enc_structure encFinishIn : FinishIn where
  lvlMeta : encLevelMeta, rq : encReducedQuery, accBit : encBool

section SizeBounds

private structure FloorIn where
  x : ℤ
  n : ℕ
  h : ℕ

private enc_structure encFloorIn : FloorIn where
  x : encIntBin, n : encNat, h : encNat

private structure LevelAtState where
  rem : ℕ
  cur : LevelMeta

private enc_structure encLevelAtState : LevelAtState where
  rem : encNat, cur : encLevelMeta

private def depthStep (st : ℕ × ℕ) : ℕ × ℕ :=
  if 4 ≤ st.1 then (halveMessages st.1, st.2 + 1) else st

private theorem depthStep_iterate_eq :
    ∀ (n m c : ℕ), halveDepth m ≤ n → (depthStep^[n] (m, c)).2 = c + halveDepth m
  | 0, m, c, h => by
    simp [Nat.eq_zero_of_le_zero h]
  | n + 1, m, c, h => by
    rw [Function.iterate_succ_apply]
    by_cases h4 : 4 ≤ m
    · rw [halveDepth_of_four_le h4] at h ⊢
      simp only [depthStep, h4, ↓reduceIte]
      rw [depthStep_iterate_eq n (halveMessages m) (c + 1) (by omega)]
      omega
    · have hd : halveDepth m = 0 := halveDepth_of_lt_four (by omega)
      simp only [depthStep, h4, ↓reduceIte]
      rw [depthStep_iterate_eq n m c (by omega)]

private theorem depthStep_iterate_bounds (m : ℕ) :
    ∀ i, (depthStep^[i] (m, 0)).1 ≤ m ∧ (depthStep^[i] (m, 0)).2 ≤ i
  | 0 => ⟨le_rfl, le_rfl⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := depthStep_iterate_bounds m i
    rw [Function.iterate_succ_apply']
    dsimp only [depthStep]
    split_ifs with h4
    · exact ⟨(halveMessages_lt_self h4).le.trans h1, by omega⟩
    · exact ⟨h1, by omega⟩

private def levelAtStep (st : LevelAtState) : LevelAtState :=
  if 0 < st.rem then ⟨st.rem - 1, halveMetaStep st.cur⟩ else st

private theorem levelAtStep_iterate_eq :
    ∀ (n j : ℕ) (s : LevelMeta),
      (levelAtStep^[n] ⟨j, s⟩).rem ≤ j ∧ (levelAtStep^[n] ⟨j, s⟩).cur = levelAt s (min n j)
  | 0, _, _ => ⟨le_rfl, rfl⟩
  | n + 1, 0, s => by
    rw [Function.iterate_succ_apply]
    simpa [levelAtStep, levelAt_zero] using levelAtStep_iterate_eq n 0 s
  | n + 1, j + 1, s => by
    rw [Function.iterate_succ_apply,
      show levelAtStep ⟨j + 1, s⟩ = ⟨j, halveMetaStep s⟩ by simp [levelAtStep]]
    obtain ⟨hr, hc⟩ := levelAtStep_iterate_eq n j (halveMetaStep s)
    exact ⟨by omega, by rw [hc, ← levelAt_succ, Nat.succ_min_succ]⟩

private theorem levelAt_size_bounds (s : LevelMeta) (i : ℕ) :
    (levelAt s i).msg.size ≤ s.msg.size ∧
    (levelAt s i).dV.size ≤ s.dV.size + 4 * i ∧
    (levelAt s i).v0.size ≤ s.v0.size + 4 * i ∧
    (levelAt s i).dM.size ≤ s.dM.size + i * (s.dV.size + 4 * i + 2) ∧
    (levelAt s i).m0.size ≤ s.m0.size + i * (s.dV.size + s.v0.size + 8 * i + 3) := by
  have h8 : (8 : ℕ).size = 4 := by decide
  have h2 : (2 : ℕ).size = 2 := by decide
  induction i with
  | zero => simp [levelAt_zero]
  | succ i ih =>
    have hnext : levelAt s (i + 1) = halveMetaStep (levelAt s i) :=
      Function.iterate_succ_apply' halveMetaStep i s
    rw [hnext]
    set t := levelAt s i
    obtain ⟨hm, hdV, hv0, hdM, hm0⟩ := ih
    dsimp only [halveMetaStep]
    split_ifs with h4
    · dsimp only
      refine ⟨(Nat.size_le_size (halveMessages_lt_self h4).le).trans hm, ?_, ?_, ?_, ?_⟩
      · have := Nat.size_mul_le 8 t.dV
        omega
      · have := Nat.size_mul_le 8 t.v0
        omega
      · have h1 := Nat.size_mul_le 2 (t.dV * t.dM)
        have h3 := Nat.size_mul_le t.dV t.dM
        nlinarith
      · have h1 := Nat.size_mul_le 2 (t.m0 * t.dV + t.v0)
        have h3 := Nat.size_add_le (t.m0 * t.dV) t.v0
        have h5 := Nat.size_mul_le t.m0 t.dV
        nlinarith
    · exact ⟨hm, by omega, by omega, by nlinarith, by nlinarith⟩

private theorem length_encLevelAtState_le (s : LevelMeta) (j i : ℕ) (hi : i ≤ s.msg.size) :
    (encLevelAtState (levelAtStep^[i] ⟨j, s⟩)).length ≤
      20 * ((encProd encLevelMeta encNat (s, j)).length + 1) ^ 2 := by
  set L := (encProd encLevelMeta encNat (s, j)).length
  have hL : s.msg.size + s.dV.size + s.dM.size + s.v0.size + s.m0.size + j.size ≤ L := by
    enc_len [L, encLevelMeta_apply, encLevelMetaFields, length_encNat_eq_size]
  obtain ⟨hr, hc⟩ := levelAtStep_iterate_eq i j s
  obtain ⟨hm, hdV, hv0, hdM, hm0⟩ := levelAt_size_bounds s (min i j)
  have hmin : min i j ≤ s.msg.size := (Nat.min_le_left i j).trans hi
  have hrem : (levelAtStep^[i] ⟨j, s⟩).rem.size ≤ j.size := Nat.size_le_size hr
  simp only [encLevelAtState_apply, encLevelAtStateFields, encLevelMeta_apply,
    encLevelMetaFields, length_encProd, length_encNat_eq_size, hc]
  nlinarith

private def rqCoordMax (rq : ReducedQuery) : ℕ :=
  max (max rq.rowV rq.rowM) (max rq.colV rq.colM)

private theorem unhalveEntry_bounds (s : LevelMeta) (accBit : Bool) (t rV rM cV cM : ℕ) :
    let rq := unhalveEntry s accBit t rV rM cV cM
    rq.hPow ≤ 1 ∧ rq.stepIdx ≤ t + s.msg ∧
      rqCoordMax rq ≤ max (max rV rM) (max cV cM) := by
  have h1 : rM / 2 / s.dV ≤ rM := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have h2 : cM / 2 / s.dV ≤ cM := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have h3 : cM / 2 % s.dV ≤ cM := (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
  dsimp only [unhalveEntry, unhalveStepZero, unhalveStepSucc]
  repeat' split_ifs
  all_goals
    simp only [ReducedQuery.mkZero, ReducedQuery.mkConst, rqCoordMax]
    omega

private theorem unhalveLoopStep_bounds (s₀ : LevelMeta) (k : ℕ) (rq : ReducedQuery) :
    ∀ i, let st := (unhalveLoopStep s₀)^[i] ⟨k, rq⟩
      st.lvl ≤ k ∧ st.rq.hPow ≤ rq.hPow + i ∧
        st.rq.stepIdx ≤ rq.stepIdx + i * s₀.msg ∧ rqCoordMax st.rq ≤ rqCoordMax rq
  | 0 => by simp
  | i + 1 => by
    obtain ⟨hl, hh, ht, hc⟩ := unhalveLoopStep_bounds s₀ k rq i
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := (unhalveLoopStep s₀)^[i] ⟨k, rq⟩
    dsimp only [unhalveLoopStep]
    split_ifs with hle
    · exact ⟨hl, by omega, by nlinarith, hc⟩
    · have hmsg : (levelAt s₀ (st.lvl - 1)).msg ≤ s₀.msg := levelAt_msg_le s₀ _
      obtain ⟨eh, et, ec⟩ := unhalveEntry_bounds (levelAt s₀ (st.lvl - 1))
        (halveOkBit (st.rq.rowV / 8)) st.rq.stepIdx st.rq.rowV st.rq.rowM st.rq.colV st.rq.colM
      dsimp only [ReducedQuery.compose]
      cases st.rq.kind <;> dsimp only
      · exact ⟨by omega, by omega, by nlinarith, hc⟩
      · exact ⟨by omega, by omega, by nlinarith, hc⟩
      · set inn := unhalveEntry (levelAt s₀ (st.lvl - 1)) (halveOkBit (st.rq.rowV / 8))
          st.rq.stepIdx st.rq.rowV st.rq.rowM st.rq.colV st.rq.colM
        cases inn.kind <;>
          simp only [ReducedQuery.mkZero, ReducedQuery.mkConst, rqCoordMax] at ec ⊢
        · exact ⟨by omega, by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by nlinarith, ec.trans hc⟩

private theorem length_encUnhalveState_le (s₀ : LevelMeta) (rq : ReducedQuery) (i : ℕ)
    (hi : i ≤ s₀.msg.size) :
    (encUnhalveState ((unhalveLoopStep s₀)^[i] ⟨halveDepth s₀.msg, rq⟩)).length ≤
      24 * ((encProd encLevelMeta encReducedQuery (s₀, rq)).length + 1) := by
  set L := (encProd encLevelMeta encReducedQuery (s₀, rq)).length
  have hL : s₀.msg.size + rq.hPow.size + rq.stepIdx.size + rq.rowV.size + rq.rowM.size +
      rq.colV.size + rq.colM.size ≤ L := by
    simp only [L, length_encProd, encLevelMeta_apply, encLevelMetaFields, encReducedQuery_apply,
      encReducedQueryFields, length_encNat_eq_size]
    omega
  obtain ⟨hl, hh, ht, hc⟩ := unhalveLoopStep_bounds s₀ (halveDepth s₀.msg) rq i
  set st := (unhalveLoopStep s₀)^[i] ⟨halveDepth s₀.msg, rq⟩
  have hsz_self (n : ℕ) : n.size ≤ n := length_encNat_eq_size n ▸ length_encNat_le_self n
  have hmax (a b : ℕ) : (max a b).size ≤ a.size + b.size := by
    rcases le_total a b with h | h <;> simp [h]
  have hlvl : st.lvl.size ≤ s₀.msg.size :=
    (hsz_self _).trans (hl.trans (halveDepth_le_size s₀.msg))
  have hi_sz : i.size ≤ s₀.msg.size := (hsz_self i).trans hi
  have hhPow : st.rq.hPow.size ≤ rq.hPow.size + s₀.msg.size + 1 :=
    ((Nat.size_le_size hh).trans (Nat.size_add_le rq.hPow i)).trans (by omega)
  have hstep : st.rq.stepIdx.size ≤ rq.stepIdx.size + 2 * s₀.msg.size + 1 := by
    have h1 := (Nat.size_le_size ht).trans (Nat.size_add_le rq.stepIdx (i * s₀.msg))
    have h2 := Nat.size_mul_le i s₀.msg
    omega
  have hM : (rqCoordMax rq).size ≤ rq.rowV.size + rq.rowM.size + rq.colV.size + rq.colM.size := by
    have h1 := hmax (max rq.rowV rq.rowM) (max rq.colV rq.colM)
    have h2 := hmax rq.rowV rq.rowM
    have h3 := hmax rq.colV rq.colM
    dsimp only [rqCoordMax]
    omega
  have hrV : st.rq.rowV.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hrM : st.rq.rowM.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hcV : st.rq.colV.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hcM : st.rq.colM.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hkind := length_encReducedQueryKind_le st.rq.kind
  enc_len [encUnhalveState_apply, encUnhalveStateFields, encReducedQuery_apply,
    encReducedQueryFields, length_encNat_eq_size]

private theorem floorIn_n_size_le (u : FloorIn) : u.n.size ≤ (encFloorIn u).length := by
  enc_len [encFloorIn_apply, encFloorInFields, length_encNat_eq_size]

private theorem packLevelMeta_pt :
    ComputableInPolyTime
      (fun (m, dV, dM, v0, m0) => LevelMeta.mk m dV dM v0 m0)
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))) encLevelMeta :=
  ComputableInPolyTime.of_eq fun (_, _, _, _, _) => rfl

/-- Pack `(lvlMeta, rq, accBit)` into `FinishIn` in polynomial time (identical encoded word). -/
theorem packFinishIn_pt :
    ComputableInPolyTime
      (fun (s, rq, b) => FinishIn.mk s rq b)
      (encProd encLevelMeta (encProd encReducedQuery encBool)) encFinishIn :=
  ComputableInPolyTime.of_eq fun (_, _, _) => rfl

end SizeBounds

/-! ### Polynomial-Time and Polynomial-Space Certificates -/

section Certificates

open ComputableInPolyTime

attribute [local irreducible] encNat encIntBin encRat encReducedQueryKind encReducedQuery
  encLevelMeta encLevelAtState encUnhalveState encFinishIn encFloorIn

private theorem halveMessages_pt : ComputableInPolyTime halveMessages encNat encNat :=
  binary_add' (binary_mul' (const 2)
    (binary_div' (binary_add' (binary_div' .id' (const 2)) (const 1)) (const 2))) (const 1)

/-- `halveDepth` is computable in polynomial time on binary naturals. -/
private theorem halveDepth_pt : ComputableInPolyTime halveDepth encNat encNat := by
  have hstep : ComputableInPolyTime depthStep (encProd encNat encNat) (encProd encNat encNat) :=
    (binary_le' (const 4) (fst encNat encNat)).ite_decide
      ((halveMessages_pt.comp (fst encNat encNat)).prod
        (binary_add' (snd encNat encNat) (const 1))) .id'
  have hiter := ComputableInPolyTime.iterate (count := Nat.size)
    (init := fun m : ℕ => (m, 0)) binary_size (ComputableInPolyTime.id'.prod (const 0)) hstep
    (bound := fun m : ℕ => 3 * (encNat m).length + 1) (by growth_poly) fun m i hi => by
      obtain ⟨h1, h2⟩ := depthStep_iterate_bounds m i
      have hs1 := length_encNat_mono h1
      have hs2 : (encNat (depthStep^[i] (m, 0)).2).length ≤ (encNat m).length :=
        (length_encNat_le_self _).trans (h2.trans (by rwa [length_encNat_eq_size]))
      enc_len
  refine hiter.snd'.of_enc_eq fun m => congrArg encNat ?_
  simpa using (depthStep_iterate_eq m.size m 0 (halveDepth_le_size m)).symm

private theorem halveMetaStep_pt :
    ComputableInPolyTime halveMetaStep encLevelMeta encLevelMeta := by
  have hm := encLevelMeta_msg_polyTime .id'
  have hdV := encLevelMeta_dV_polyTime .id'
  have hdM := encLevelMeta_dM_polyTime .id'
  have hv0 := encLevelMeta_v0_polyTime .id'
  have hm0 := encLevelMeta_m0_polyTime .id'
  exact (binary_le' (const 4) hm).ite_decide
    (encLevelMeta_mk_polyTime (halveMessages_pt.comp hm) (binary_mul' (const 8) hdV)
      (binary_mul' (const 2) (binary_mul' hdV hdM)) (binary_mul' (const 8) hv0)
      (binary_mul' (const 2) (binary_add' (binary_mul' hm0 hdV) hv0))) .id'

private theorem levelAt_pt :
    ComputableInPolyTime (fun p : LevelMeta × ℕ => levelAt p.1 p.2)
      (encProd encLevelMeta encNat) encLevelMeta := by
  have hstep : ComputableInPolyTime levelAtStep encLevelAtState encLevelAtState := by
    have hrem := encLevelAtState_rem_polyTime .id'
    have hcur := encLevelAtState_cur_polyTime .id'
    exact (binary_lt' (const 0) hrem).ite_decide
      (encLevelAtState_mk_polyTime (binary_sub' hrem (const 1)) (halveMetaStep_pt.comp hcur)) .id'
  have hcount : ComputableInPolyTime (fun p : LevelMeta × ℕ => p.1.msg.size)
      (encProd encLevelMeta encNat) encUnary :=
    binary_size.comp (encLevelMeta_msg_polyTime (fst encLevelMeta encNat))
  have hinit := encLevelAtState_mk_polyTime (snd encLevelMeta encNat) (fst encLevelMeta encNat)
  have hiter := ComputableInPolyTime.iterate hcount hinit hstep
    (bound := fun p : LevelMeta × ℕ => 20 * ((encProd encLevelMeta encNat p).length + 1) ^ 2)
    (by growth_poly) fun ⟨s, j⟩ i hi => length_encLevelAtState_le s j i hi
  refine (encLevelAtState_cur_polyTime hiter).of_enc_eq fun ⟨s, j⟩ => congrArg encLevelMeta ?_
  rw [(levelAtStep_iterate_eq s.msg.size j s).2]
  by_cases hj : j ≤ s.msg.size
  · rw [Nat.min_eq_right hj]
  · rw [Nat.min_eq_left (by omega), levelAt_eq_of_depth_le s (halveDepth_le_size s.msg),
      levelAt_eq_of_depth_le s ((halveDepth_le_size s.msg).trans (by omega))]

/-- `compressedMeta` is computable in polynomial time on `encLevelMeta`. -/
theorem compressedMeta_pt :
    ComputableInPolyTime (fun s : LevelMeta => compressedMeta s.msg s.dV s.dM s.v0 s.m0)
      encLevelMeta encLevelMeta := by
  have hm := encLevelMeta_msg_polyTime .id'
  have hdV := encLevelMeta_dV_polyTime .id'
  have hdM := encLevelMeta_dM_polyTime .id'
  have hv0 := encLevelMeta_v0_polyTime .id'
  have hm0 := encLevelMeta_m0_polyTime .id'
  have htop := levelAt_pt.comp (ComputableInPolyTime.id'.prod (halveDepth_pt.comp hm))
  have htwo := encLevelMeta_mk_polyTime (const 3) (binary_mul' hdV hdM) hdM
    (binary_add' (binary_mul' hv0 hdM) hm0) hm0
  exact ((binary_le' (const 4) hm).ite_decide htop
    ((decide_eq' hm (const 2)).ite_decide htwo .id')).of_enc_eq fun ⟨_, _, _, _, _⟩ => rfl

/-- Assemble a `LevelMeta` from five polynomial-space binary naturals. -/
theorem mkLevelMeta_ps {α : Type} {enc : α ↪ List Bool} {m dV dM v0 m0 : α → ℕ}
    (hm : ComputableInPolySpace m enc encNat) (hdV : ComputableInPolySpace dV enc encNat)
    (hdM : ComputableInPolySpace dM enc encNat) (hv0 : ComputableInPolySpace v0 enc encNat)
    (hm0 : ComputableInPolySpace m0 enc encNat) :
    ComputableInPolySpace (fun a => LevelMeta.mk (m a) (dV a) (dM a) (v0 a) (m0 a))
      enc encLevelMeta :=
  (ComputableInPolySpace.of_polyTime packLevelMeta_pt).comp
    (hm.prod (hdV.prod (hdM.prod (hv0.prod hm0))))

private theorem compose_pt :
    ComputableInPolyTime (fun p : ReducedQuery × ReducedQuery => p.1.compose p.2)
      (encProd encReducedQuery encReducedQuery) encReducedQuery := by
  have h1 := fst encReducedQuery encReducedQuery
  have h2 := snd encReducedQuery encReducedQuery
  refine (ComputableInPolyTime.finite_cases (tag := fun p : ReducedQuery × ReducedQuery => p.1.kind)
    (branch := fun k₁ p => ({ p.1 with kind := k₁ } : ReducedQuery).compose p.2)
    (encReducedQuery_kind_polyTime h1) fun k₁ => ?_).of_enc_eq fun _ => rfl
  cases k₁ with
  | zero => polytime [ReducedQuery.compose]
  | const => polytime [ReducedQuery.compose]
  | base =>
    refine (ComputableInPolyTime.finite_cases
      (tag := fun p : ReducedQuery × ReducedQuery => p.2.kind)
      (branch := fun k₂ p =>
        ({ p.1 with kind := .base } : ReducedQuery).compose { p.2 with kind := k₂ })
      (encReducedQuery_kind_polyTime h2) fun k₂ => ?_).of_enc_eq fun _ => rfl
    cases k₂ <;> polytime [ReducedQuery.compose, ReducedQuery.mkZero, ReducedQuery.mkConst]

private theorem unhalveEntry_pt :
    ComputableInPolyTime
      (fun u : FinishIn =>
        unhalveEntry u.lvlMeta u.accBit u.rq.stepIdx u.rq.rowV u.rq.rowM u.rq.colV u.rq.colM)
      encFinishIn encReducedQuery := by
  have hm := encFinishIn_lvlMeta_polyTime .id'
  have hq := encFinishIn_rq_polyTime .id'
  have hmsg := encLevelMeta_msg_polyTime hm
  have hdV := encLevelMeta_dV_polyTime hm
  have ht := encReducedQuery_stepIdx_polyTime hq
  have hrV := encReducedQuery_rowV_polyTime hq
  have hrM := encReducedQuery_rowM_polyTime hq
  have hcV := encReducedQuery_colV_polyTime hq
  have hcM := encReducedQuery_colM_polyTime hq
  have hbit {f : FinishIn → ℕ} (hf : ComputableInPolyTime f encFinishIn encNat) :=
    decide_eq' (binary_mod' hf (const 2)) (const 1)
  have hxor {a b : FinishIn → Bool} (ha : ComputableInPolyTime a encFinishIn encBool)
      (hb : ComputableInPolyTime b encFinishIn encBool) := bool_xor.comp (ha.prod hb)
  have hunpack {x y : FinishIn → ℕ} (hx : ComputableInPolyTime x encFinishIn encNat)
      (hy : ComputableInPolyTime y encFinishIn encNat) :=
    And.intro (hbit hx) (And.intro (hbit (binary_div' hx (const 2)))
      (And.intro (hbit (binary_div' hx (const 4))) (And.intro (binary_div' hx (const 8))
        (And.intro (hbit hy) (And.intro (binary_mod' (binary_div' hy (const 2)) hdV)
          (binary_div' (binary_div' hy (const 2)) hdV))))))
  obtain ⟨hcoin, hok, htb, hv, hmb, hmv, hmm⟩ := hunpack hrV hrM
  obtain ⟨hcoin', hok', htb', hv', hmb', hmv', hmm'⟩ := hunpack hcV hcM
  have hmid := binary_div' (binary_div' hmsg (const 2)) (const 2)
  have hzero : ComputableInPolyTime (fun _ : FinishIn => ReducedQuery.mkZero)
      encFinishIn encReducedQuery := const ReducedQuery.mkZero
  have hz := (bool_and' (bool_and' (bool_and' (hok.beq hok') (htb.beq hmb'))
      (hmb.beq (hxor htb' hcoin))) (decide_eq' hmv hv')).ite'
    (hcoin.ite'
      (encReducedQuery_mk_polyTime (const .base) hcoin' (const 1) (const false)
        hmid hv hmm hmv' hmm')
      ((bool_and' (decide_eq' hv hmv') (decide_eq' hmm hmm')).ite'
        (const (ReducedQuery.mkConst false 1)) hzero)) hzero
  have hfl := hcoin.ite'
    (bool_and' (decide_eq' ht (binary_div' (halveMessages_pt.comp hmsg) (const 2)))
      (encFinishIn_accBit_polyTime .id'))
    (bool_and' (bool_and' (decide_eq' ht hmid) (decide_eq' hv (encLevelMeta_v0_polyTime hm)))
      (bool_or.comp ((bool_not.comp (decide_eq' (binary_mod' hmsg (const 2)) (const 0))).prod
        (decide_eq' hmm (encLevelMeta_m0_polyTime hm)))))
  have hs := (bool_and' (bool_and' (bool_and' (bool_and' (hcoin.beq hcoin')
      (hok.beq (hxor hok' hfl))) (htb.beq htb')) (hmb.beq hmb')) (decide_eq' hmv hmv')).ite'
    (hcoin.ite'
      (encReducedQuery_mk_polyTime (const .base) (const false) (const 0) (const false)
        (binary_add' hmid ht) hv hmm hv' hmm')
      ((binary_le' ht hmid).ite_decide
        (encReducedQuery_mk_polyTime (const .base) (const false) (const 0) (const true)
          (binary_sub' hmid ht) hv' hmm' hv hmm)
        ((bool_and' (decide_eq' hv hv') (decide_eq' hmm hmm')).ite'
          (const (ReducedQuery.mkConst false 0)) hzero))) hzero
  exact (decide_eq' ht (const 0)).ite_decide hz hs

/-- The oracle-free upper-layer reduction `unhalvePure` is computable in polynomial time. -/
theorem unhalvePure_pt :
    ComputableInPolyTime
      (fun p : LevelMeta × ReducedQuery => unhalvePure p.1 (halveDepth p.1.msg) p.2)
      (encProd encLevelMeta encReducedQuery) encReducedQuery := by
  have hstep : ComputableInPolyTime
      (fun p : LevelMeta × UnhalveState => unhalveLoopStep p.1 p.2)
      (encProd encLevelMeta encUnhalveState) encUnhalveState := by
    have hs := fst encLevelMeta encUnhalveState
    have hst := snd encLevelMeta encUnhalveState
    have hlvl := encUnhalveState_lvl_polyTime hst
    have hrq := encUnhalveState_rq_polyTime hst
    have hj := binary_sub' hlvl (const 1)
    have hok := decide_eq' (binary_mod' (binary_div' (binary_div'
      (encReducedQuery_rowV_polyTime hrq) (const 8)) (const 2)) (const 2)) (const 1)
    have hinner := unhalveEntry_pt.comp
      (encFinishIn_mk_polyTime (levelAt_pt.comp (hs.prod hj)) hrq hok)
    exact (binary_le' hlvl (const 1)).ite_decide hst
      (encUnhalveState_mk_polyTime hj (compose_pt.comp (hrq.prod hinner)))
  have hpar := fst encLevelMeta encReducedQuery
  have hcount := binary_size.comp (encLevelMeta_msg_polyTime hpar)
  have hinit := encUnhalveState_mk_polyTime (halveDepth_pt.comp (encLevelMeta_msg_polyTime hpar))
    (snd encLevelMeta encReducedQuery)
  have hiter := ComputableInPolyTime.iterateWith hpar hcount hinit hstep
    (bound := fun p : LevelMeta × ReducedQuery =>
      24 * ((encProd encLevelMeta encReducedQuery p).length + 1))
    (by growth_poly) fun ⟨s₀, rq⟩ i hi => length_encUnhalveState_le s₀ rq i hi
  exact encUnhalveState_rq_polyTime hiter

/-- The small-round (`m < 4`) query reduction is computable in polynomial time. -/
theorem padQuery_pt :
    ComputableInPolyTime
      (fun p : LevelMeta × ReducedQuery =>
        if p.1.msg = 1 then padOneQuery p.2.stepIdx p.2.rowV p.2.rowM p.2.colV p.2.colM
        else if p.1.msg = 2 then
          padTwoQuery p.1.dM p.2.stepIdx p.2.rowV p.2.rowM p.2.colV p.2.colM
        else .ofCoords p.2.stepIdx p.2.rowV p.2.rowM p.2.colV p.2.colM)
      (encProd encLevelMeta encReducedQuery) encReducedQuery := by
  have hs := fst encLevelMeta encReducedQuery
  have hq := snd encLevelMeta encReducedQuery
  have hmsg := encLevelMeta_msg_polyTime hs
  have hdM := encLevelMeta_dM_polyTime hs
  have ht := encReducedQuery_stepIdx_polyTime hq
  have hrV := encReducedQuery_rowV_polyTime hq
  have hrM := encReducedQuery_rowM_polyTime hq
  have hcV := encReducedQuery_colV_polyTime hq
  have hcM := encReducedQuery_colM_polyTime hq
  have hof {t a b c d : LevelMeta × ReducedQuery → ℕ}
      (pt : ComputableInPolyTime t (encProd encLevelMeta encReducedQuery) encNat)
      (pa : ComputableInPolyTime a (encProd encLevelMeta encReducedQuery) encNat)
      (pb : ComputableInPolyTime b (encProd encLevelMeta encReducedQuery) encNat)
      (pc : ComputableInPolyTime c (encProd encLevelMeta encReducedQuery) encNat)
      (pd : ComputableInPolyTime d (encProd encLevelMeta encReducedQuery) encNat) :=
    encReducedQuery_mk_polyTime (const .base) (const false) (const 0) (const false) pt pa pb pc pd
  have hzero : ComputableInPolyTime (fun _ : LevelMeta × ReducedQuery => ReducedQuery.mkZero)
      (encProd encLevelMeta encReducedQuery) encReducedQuery := const ReducedQuery.mkZero
  have hp1 := (decide_eq' ht (const 0)).ite_decide (hof (const 0) hrV hrM hcV hcM)
    ((bool_and' (decide_eq' hrV hcV) (decide_eq' hrM hcM)).ite'
      (const (ReducedQuery.mkConst false 0)) hzero)
  have hv := binary_div' hrV hdM
  have htm := binary_mod' hrV hdM
  have hv' := binary_div' hcV hdM
  have htm' := binary_mod' hcV hdM
  have hp2 := (decide_eq' ht (const 0)).ite_decide
    ((decide_eq' htm hcM).ite_decide (hof (const 0) hv hrM hv' htm') hzero)
    ((decide_eq' htm htm').ite_decide (hof (const 1) hv hrM hv' hcM) hzero)
  exact (decide_eq' hmsg (const 1)).ite_decide hp1
    ((decide_eq' hmsg (const 2)).ite_decide hp2 (hof ht hrV hrM hcV hcM))

/-- The final (level `1 → 0`) halving step is computable in polynomial time. -/
theorem finishUnhalve_pt :
    ComputableInPolyTime
      (fun u : FinishIn =>
        u.rq.compose (unhalveEntry u.lvlMeta u.accBit
          u.rq.stepIdx u.rq.rowV u.rq.rowM u.rq.colV u.rq.colM))
      encFinishIn encReducedQuery :=
  compose_pt.comp ((encFinishIn_rq_polyTime .id').prod unhalveEntry_pt)

private theorem floorSqrt2_ps :
    ComputableInPolySpace
      (fun u : FloorIn => floorSqrt2Core u.x u.n u.h (2 ^ (if u.n.size ≤ u.h then 0 else u.h)))
      encFloorIn encIntBin := by
  have hsz : ComputableInPolyTime (fun u : FloorIn => u.n.size) encFloorIn encNat :=
    unary_to_binary.comp (binary_size.comp (encFloorIn_n_polyTime .id'))
  have hclamp : ComputableInPolyTime
      (fun u : FloorIn => if u.n.size ≤ u.h then 0 else u.h) encFloorIn encNat :=
    (binary_le' hsz (encFloorIn_h_polyTime .id')).ite_decide (const 0) (encFloorIn_h_polyTime .id')
  have hclamp_bd : PolyBounded (fun u : FloorIn => (encFloorIn u).length)
      (fun u : FloorIn => if u.n.size ≤ u.h then 0 else u.h) :=
    PolyBounded.self.mono fun u => by
      have hn := floorIn_n_size_le u
      split_ifs <;> omega
  have hd := ComputableInPolySpace.twoPow (.of_polyTime hclamp) hclamp_bd
  have hcore : ComputableInPolyTime
      (fun p : FloorIn × ℕ => floorSqrt2Core p.1.x p.1.n p.1.h p.2)
      (encProd encFloorIn encNat) encIntBin := by
    have hu := fst encFloorIn encNat
    have hd' := snd encFloorIn encNat
    have hx := encFloorIn_x_polyTime hu
    have hn := encFloorIn_n_polyTime hu
    have hneg := intBin_isNeg.comp hx
    have hq := binary_sqrt' (binary_div' hn hd')
    have hqZ := intBin_natCast.comp hq
    have hq1Z := intBin_natCast.comp (binary_add' hq (const 1))
    have heq := decide_eq' (binary_mul' (binary_mul' hq hq) hd') hn
    exact (binary_le' (hsz.comp hu) (encFloorIn_h_polyTime hu)).ite_decide
      (hneg.ite_decide (const (-1)) (const 0))
      (hneg.ite_decide (heq.ite_decide (intBin_neg.comp hqZ) (intBin_neg.comp hq1Z)) hqZ)
  exact (ComputableInPolySpace.of_polyTime hcore).comp (ComputableInPolySpace.id'.prod hd)

/-- `floorMulTwoPowDivSqrt2` is computable in polynomial space from binary `x`, `2 ^ p`, and
arbitrary binary `h` (no polynomial value bound on `h` is required). -/
theorem floorMulTwoPowDivSqrt2_ps {α : Type} {enc : α ↪ List Bool}
    {x : α → ℤ} {p h : α → ℕ}
    (hx : ComputableInPolySpace x enc encIntBin)
    (htwoP : ComputableInPolySpace (fun a => 2 ^ p a) enc encNat)
    (hh : ComputableInPolySpace h enc encNat) :
    ComputableInPolySpace (fun a => floorMulTwoPowDivSqrt2 (x a) (p a) (h a)) enc encIntBin := by
  have hs := binary_mul' (intBin_natAbs.comp (fst encIntBin encNat)) (snd encIntBin encNat)
  have hn := (ComputableInPolySpace.of_polyTime (binary_mul' hs hs)).comp (hx.prod htwoP)
  have hpack : ComputableInPolyTime
      (fun (a, b, c) => FloorIn.mk a b c)
      (encProd encIntBin (encProd encNat encNat)) encFloorIn :=
    encFloorIn_mk_polyTime (fst encIntBin (encProd encNat encNat))
      ((fst encNat encNat).comp (snd encIntBin (encProd encNat encNat)))
      ((snd encNat encNat).comp (snd encIntBin (encProd encNat encNat)))
  have hin := (ComputableInPolySpace.of_polyTime hpack).comp (hx.prod (hn.prod hh))
  exact (floorSqrt2_ps.comp hin).congr fun a => (floorMulTwoPowDivSqrt2_eq_core _ _ _).symm

/-- The compressed soundness threshold `1 - (1 - s) / m ^ 2` is computable in polynomial time. -/
theorem compressedSoundness_pt :
    ComputableInPolyTime (fun q : ℚ × ℕ => 1 - (1 - q.1) / (q.2 : ℚ) ^ 2)
      (encProd encRat encNat) encRat := by
  have hq1 := fst encRat encNat
  have hmQ := rat_natCast.comp (snd encRat encNat)
  refine (rat_sub' (const 1)
    (rat_div' (rat_sub' (const 1) hq1) (rat_mul' hmQ hmQ))).of_enc_eq fun ⟨_, _⟩ => ?_
  simp only [sq, Function.comp_apply]

end Certificates

/-! ### Compressed Soundness Gap Bound -/

private theorem rat_inv_eq_den_div_natAbs {q : ℚ} (hq : 0 < q) :
    q⁻¹ = (q.den : ℚ) / (q.num.natAbs : ℚ) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hna : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hnum]
  conv_lhs => rw [← Rat.num_div_den q]
  rw [inv_div, hna]

/-- `m`-to-`3` round compression inflates `qip3FpGapInv 1 s` by at most a factor of `m ^ 2` (plus
`1`). -/
theorem qip3FpGapInv_compressed_le {s : ℚ} (hs : s < 1) {m : ℕ} (hm : 1 ≤ m) :
    qip3FpGapInv 1 (1 - (1 - s) / (m : ℚ) ^ 2) ≤ m ^ 2 * qip3FpGapInv 1 s + 1 := by
  set g : ℚ := 1 - s
  set g' : ℚ := 1 - (1 - g / (m : ℚ) ^ 2)
  have hg : 0 < g := sub_pos.mpr hs
  have hmQ : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  have hg'_eq : g' = g / (m : ℚ) ^ 2 := by
    dsimp only [g']
    ring
  have hg' : 0 < g' := hg'_eq ▸ div_pos hg hmQ
  have hna : 0 < g.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hg).ne'
  have hna' : 0 < g'.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hg').ne'
  have hlo : ((g'.den / g'.num.natAbs : ℕ) : ℚ) ≤ g'⁻¹ := by
    rw [rat_inv_eq_den_div_natAbs hg', le_div_iff₀ (Nat.cast_pos.mpr hna')]
    exact_mod_cast Nat.div_mul_le_self g'.den g'.num.natAbs
  have hhi : g⁻¹ ≤ (qip3FpGapInv 1 s : ℚ) := by
    rw [rat_inv_eq_den_div_natAbs hg, div_le_iff₀ (Nat.cast_pos.mpr hna)]
    have hlt : g.den ≤ g.num.natAbs * (g.den / g.num.natAbs + 1) :=
      (Nat.lt_mul_div_succ g.den hna).le
    rw [mul_comm] at hlt
    exact_mod_cast hlt
  have hinv : g'⁻¹ = (m : ℚ) ^ 2 * g⁻¹ := by
    rw [hg'_eq, inv_div, div_eq_mul_inv]
  have hcomb : ((g'.den / g'.num.natAbs : ℕ) : ℚ) ≤ ((m ^ 2 * qip3FpGapInv 1 s : ℕ) : ℚ) := by
    have h1 : (m : ℚ) ^ 2 * g⁻¹ ≤ (m : ℚ) ^ 2 * (qip3FpGapInv 1 s : ℚ) :=
      mul_le_mul_of_nonneg_left hhi hmQ.le
    have h2 : (m : ℚ) ^ 2 * (qip3FpGapInv 1 s : ℚ) = ((m ^ 2 * qip3FpGapInv 1 s : ℕ) : ℚ) := by
      push_cast
      rfl
    exact (hinv ▸ hlo).trans (h1.trans_eq h2)
  exact Nat.add_le_add_right (by exact_mod_cast hcomb) 1

/-- Range bounds for `1 - (1 - s) / m ^ 2` when `s < 1` and `1 ≤ m`. -/
theorem compressedSoundness_bounds {s : ℚ} (hs : s < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - (1 - s) / (m : ℚ) ^ 2 < 1 ∧ (0 ≤ s → 0 ≤ 1 - (1 - s) / (m : ℚ) ^ 2) := by
  have hm1 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 m hm
  have hmQ : (0 : ℚ) < (m : ℚ) ^ 2 := lt_of_lt_of_le one_pos hm1
  refine ⟨by linarith [div_pos (sub_pos.mpr hs) hmQ], fun h0 => ?_⟩
  linarith [div_le_self (show (0 : ℚ) ≤ 1 - s by linarith) hm1]

end Cslib.Quantum.FixedPointMMWU.Internal
