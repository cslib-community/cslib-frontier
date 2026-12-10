/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Multiword.Exact
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Languages.Probabilistic.QueryCount.Expected
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.Randomized.UniformLoopExit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Parameterized oversampling rejection sampler over the exact Word-RAM basis

This original module constructs a purely register-based (zero `load`/`store`) uniform sampler
`Cslib.WordRAM.WordSize.oversampleCode d a` over `Code .exact` at any runtime target word width
`2 ≤ w₂` and oversampling exponent `a`. Given a `d`-limb little-endian upper bound `b < β ^ d` in
radix `β = Multiword.radix w₂ = 2 ^ (w₂ / 2)`, let `K = oversampleDigits d a = d + 3 * a` and
`m = b + 1`. Setup computes `β - 1`, `m` via `Multiword.Exact.addCode (d + 1)`, and
`qMax = β ^ K / m` via `Multiword.Exact.divModCode (K + 1) (d + 1)`. Each loop trial draws `K`
independent uniform digits in `[0, β - 1]` via native `Code.rand`, divides the resulting uniform
integer `x ∈ Fin (β ^ K)` by `m` using `divModCode (K + 1) (d + 1)`, copies the low `d` limbs of
`x % m`, and accepts iff `x / m < qMax` via `Multiword.Exact.ltCode (K + 1)`.

Using `K + 1` dividend and quotient limbs avoids overflow at `b = 0` (`m = 1`, `qMax = β ^ K`), so
all bounds `0 ≤ b < β ^ d` (including `d = 0`) follow one uniform path.

## Main definitions

* `Cslib.WordRAM.WordSize.oversampleDigits`, `Cslib.WordRAM.WordSize.oversampleRegs`: drawn digit
  count `d + 3 * a` and total register count `13 * d + 18 * a + 23`.
* `Cslib.WordRAM.WordSize.oversampleIn`, `Cslib.WordRAM.WordSize.oversampleOut`,
  `Cslib.WordRAM.WordSize.oversampleDone`: public input, output, and acceptance-flag registers.
* `Cslib.WordRAM.WordSize.oversampleSetupSteps`, `Cslib.WordRAM.WordSize.oversampleTrialSteps`,
  `Cslib.WordRAM.WordSize.oversampleFirstTrySteps`,
  `Cslib.WordRAM.WordSize.oversampleExpectedSteps`: width-uniform instruction bounds.
* `Cslib.WordRAM.WordSize.oversampleRejectProb`: single-trial rejection probability
  `(β ^ K % m) / β ^ K` in `ℝ≥0∞`.
* `Cslib.WordRAM.WordSize.OversamplePost`, `Cslib.WordRAM.WordSize.oversampleOutFin`: support
  postcondition and residue observation in `Fin (b + 1)`.
* `Cslib.WordRAM.WordSize.expectedRandCalls`: total expected `Instr.rand` invocations of a flat
  program measured via `OracleComp.expectedCost`.
* `Cslib.WordRAM.WordSize.oversampleSingleAttemptCode`, `Cslib.WordRAM.WordSize.oversampleCode`:
  single-attempt and full looping register-only rejection samplers.

## Main results

* `Cslib.WordRAM.WordSize.oversampleRejectProb_eq_zero_of_two_pow`,
  `Cslib.WordRAM.WordSize.oversampleRejectProb_lt_two_pow`,
  `Cslib.WordRAM.WordSize.oversampleRejectProb_lt_pow_inv`,
  `Cslib.WordRAM.WordSize.oversampleRejectProb_lt_quarter`,
  `Cslib.WordRAM.WordSize.sum_oversampleRejectProb_lt`: single-trial and `k`-draw rejection bounds.
* `Cslib.WordRAM.WordSize.oversampleSingleAttemptCode_spec`: one-attempt `ExecRandBounded` law with
  exact rejection probability and uniform accepted residue weights.
* `Cslib.WordRAM.WordSize.oversampleCode_execRandBounded_two_pow`: zero-retry finite
  `ExecRandBounded` execution with exact uniform law whenever `b + 1` is a power of two.
* `Cslib.WordRAM.WordSize.oversampleCode_execCodeDist`: unconditional exact uniformity and `O(1)`
  expected target instruction bound for `1 ≤ a`.
* `Cslib.WordRAM.WordSize.oversampleCode_execRCodeDist`: frontier-preserving resizable lifting of
  `oversampleCode`.
* `Cslib.WordRAM.WordSize.oversampleCode_firstTry_halted_le`: lower bound on halting within
  `oversampleFirstTrySteps d a` steps inside any containing flat program.
* `Cslib.WordRAM.WordSize.expectedRandCalls_le_expectedTime`,
  `Cslib.WordRAM.WordSize.oversampleCode_expectedRandCalls_le`: expected `rand`-call bounds
  (`≤ 4 / 3 * (d + 3 * a)` per simulated draw).

## References

* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017]
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr one_lt_radix radix_fits)
open Cslib.WordRAM.Multiword.Exact
open Cslib.WordRAM.Resizable
open scoped ENNReal

/-! ## Section 1: Pure arithmetic and rejection-probability bounds -/

/-- Number of uniform half-word digits sampled per trial: `d + 3 * a`. -/
abbrev oversampleDigits (d a : ℕ) : ℕ := d + 3 * a

/-- Single-trial rejection probability `(β ^ K % m) / β ^ K` when dividing a uniform sample on
`Fin (β ^ K)` by `m`. -/
noncomputable abbrev oversampleRejectProb (β K m : ℕ) : ℝ≥0∞ :=
  ((β ^ K % m : ℕ) : ℝ≥0∞) / ((β ^ K : ℕ) : ℝ≥0∞)

private def acceptSet (β K m : ℕ) : Finset (Fin (β ^ K)) :=
  Finset.univ.filter fun x : Fin (β ^ K) => x.val / m < β ^ K / m

private theorem two_pow_le_radix_three_mul {w₂ a : ℕ} (hw₂ : 2 ≤ w₂) :
    2 ^ (a * w₂) ≤ radix w₂ ^ (3 * a) := by
  rw [radix, ← pow_mul]
  exact Nat.pow_le_pow_right Nat.two_pos (by
    have hw : w₂ ≤ 3 * (w₂ / 2) := by omega
    calc a * w₂ ≤ a * (3 * (w₂ / 2)) := Nat.mul_le_mul_left a hw
      _ = w₂ / 2 * (3 * a) := by ring)

private theorem mul_two_pow_le_radix_oversample {w₂ d a b : ℕ} (hw₂ : 2 ≤ w₂)
    (hb : b < radix w₂ ^ d) :
    (b + 1) * 2 ^ (a * w₂) ≤ radix w₂ ^ oversampleDigits d a := by
  rw [oversampleDigits, pow_add]
  exact Nat.mul_le_mul (Nat.succ_le_of_lt hb) (two_pow_le_radix_three_mul hw₂)

private theorem radix_oversample_mod_eq_zero_of_two_pow {w₂ d a b t : ℕ} (hm : b + 1 = 2 ^ t)
    (hle : 2 ^ t ≤ radix w₂ ^ oversampleDigits d a) :
    radix w₂ ^ oversampleDigits d a % (b + 1) = 0 := by
  rw [hm]
  rw [radix, ← pow_mul] at hle ⊢
  have ht : t ≤ w₂ / 2 * oversampleDigits d a :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hle
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 ht)

/-- When `b + 1 = 2 ^ t ≤ radix w₂ ^ oversampleDigits d a`, the modulus divides the sampling range
evenly, so the single-trial rejection probability is zero. -/
theorem oversampleRejectProb_eq_zero_of_two_pow {w₂ d a b t : ℕ} (hm : b + 1 = 2 ^ t)
    (hle : 2 ^ t ≤ radix w₂ ^ oversampleDigits d a) :
    oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1) = 0 := by
  simp [oversampleRejectProb, radix_oversample_mod_eq_zero_of_two_pow hm hle]

/-- For any `2 ≤ w₂` and `b < radix w₂ ^ d`, the single-trial rejection probability is strictly
below `1 / 2 ^ (a * w₂)`. -/
theorem oversampleRejectProb_lt_two_pow {w₂ d a b : ℕ} (hw₂ : 2 ≤ w₂)
    (hb : b < radix w₂ ^ d) :
    oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1) <
      1 / ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
  set N := radix w₂ ^ oversampleDigits d a
  set P := 2 ^ (a * w₂)
  have hNpos : 0 < N := pow_pos (Nat.two_pow_pos _) _
  have hPpos : 0 < P := Nat.two_pow_pos _
  have hlt : N % (b + 1) * P < N :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt N (Nat.succ_pos b)) hPpos)
      (mul_two_pow_le_radix_oversample hw₂ hb)
  rw [oversampleRejectProb, ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr hNpos.ne'))
    (Or.inl (ENNReal.natCast_ne_top _)), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr hPpos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hlt

/-- For any capacity parameter `M ≤ 2 ^ w₂`, the single-trial rejection probability is strictly
below `1 / M ^ a`. -/
theorem oversampleRejectProb_lt_pow_inv {w₂ d a b M : ℕ} (hw₂ : 2 ≤ w₂) (hM : M ≤ 2 ^ w₂)
    (hb : b < radix w₂ ^ d) :
    oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1) < 1 / (M : ℝ≥0∞) ^ a := by
  refine (oversampleRejectProb_lt_two_pow hw₂ hb).trans_le ?_
  have hpow : (M : ℝ≥0∞) ^ a ≤ ((2 ^ (a * w₂) : ℕ) : ℝ≥0∞) := by
    rw [mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hM a
  exact ENNReal.div_le_div_left hpow 1

/-- Every oversampling exponent `1 ≤ a` at width `2 ≤ w₂` keeps the rejection probability strictly
below `1 / 4`. -/
theorem oversampleRejectProb_lt_quarter {w₂ d a b : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    (hb : b < radix w₂ ^ d) :
    oversampleRejectProb (radix w₂) (oversampleDigits d a) (b + 1) < 1 / 4 := by
  refine (oversampleRejectProb_lt_two_pow hw₂ hb).trans_le ?_
  have h4 : (4 : ℕ) ≤ 2 ^ (a * w₂) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.two_pos (by nlinarith))
  exact ENNReal.div_le_div_left (by exact_mod_cast h4) 1

/-- Union bound over `k` oversampled draws (`0 < k`, `M ≤ 2 ^ w₂`): the sum of single-trial
rejection probabilities is strictly less than `k / M ^ a`. -/
theorem sum_oversampleRejectProb_lt {w₂ d a k M : ℕ} (hw₂ : 2 ≤ w₂) (hk : 0 < k) (hM : M ≤ 2 ^ w₂)
    {bs : Fin k → ℕ} (hbs : ∀ i, bs i < radix w₂ ^ d) :
    ∑ i : Fin k, oversampleRejectProb (radix w₂) (oversampleDigits d a) (bs i + 1) <
      (k : ℝ≥0∞) / (M : ℝ≥0∞) ^ a := by
  let p (i : Fin k) := oversampleRejectProb (radix w₂) (oversampleDigits d a) (bs i + 1)
  let q : ℝ≥0∞ := 1 / (M : ℝ≥0∞) ^ a
  have hq_lt (i : Fin k) : p i < q := oversampleRejectProb_lt_pow_inv hw₂ hM (hbs i)
  have hpi_top (i : Fin k) : p i ≠ ⊤ := (hq_lt i).ne_top
  have hsum_lt : ∀ s : Finset (Fin k), s.Nonempty → ∑ i ∈ s, p i < s.card • q := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using hq_lt i
    | cons i s hi hs ih =>
      rw [Finset.sum_cons, Finset.card_cons, add_smul, one_smul, add_comm]
      exact ENNReal.add_lt_add_of_le_of_lt (ENNReal.sum_ne_top.mpr fun j _ => hpi_top j) ih.le
        (hq_lt i)
  have hfin := hsum_lt Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  simpa [p, q, nsmul_eq_mul, div_eq_mul_inv] using hfin

private theorem acceptSet_fiber_card {β K m : ℕ} (hm : 0 < m) (r : Fin m) :
    ((acceptSet β K m).filter fun x : Fin (β ^ K) => x.val % m = r.val).card = β ^ K / m := by
  rw [← Finset.card_range (β ^ K / m)]
  refine Finset.card_bij (fun (x : Fin (β ^ K)) _ => x.val / m) (fun x hx => ?_)
    (fun x₁ hx₁ x₂ hx₂ hq => ?_) (fun q hq => ?_)
  · simp only [Finset.mem_filter, acceptSet, Finset.mem_univ, true_and] at hx
    exact Finset.mem_range.mpr hx.1
  · have hd₁ := Nat.div_add_mod x₁.val m
    have hd₂ := Nat.div_add_mod x₂.val m
    have hm₁ := (Finset.mem_filter.mp hx₁).2
    have hm₂ := (Finset.mem_filter.mp hx₂).2
    have hq' : x₁.val / m = x₂.val / m := hq
    exact Fin.ext (by rw [← hd₁, ← hd₂, hq', hm₁, hm₂])
  · have hqlt : q < β ^ K / m := Finset.mem_range.mp hq
    have hlt : m * q + r.val < β ^ K := by nlinarith [Nat.mul_div_le (β ^ K) m, r.isLt]
    refine ⟨⟨m * q + r.val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, acceptSet, Finset.mem_univ, true_and,
        Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero, hqlt,
        Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]

private theorem acceptSet_card {β K m : ℕ} (hm : 0 < m) :
    (acceptSet β K m).card = (β ^ K / m) * m := by
  have hpart := Finset.card_eq_sum_card_fiberwise (s := acceptSet β K m) (t := Finset.univ)
    (f := fun x : Fin (β ^ K) => (⟨x.val % m, Nat.mod_lt x.val hm⟩ : Fin m))
    (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  have hf (r : Fin m) :
      ((acceptSet β K m).filter fun x : Fin (β ^ K) =>
        (⟨x.val % m, Nat.mod_lt x.val hm⟩ : Fin m) = r).card = β ^ K / m := by
    simpa only [Fin.ext_iff] using acceptSet_fiber_card (β := β) (K := K) hm r
  simp [hf, mul_comm]

private theorem uniform_acceptSet_mod {β K m : ℕ} (hm : 0 < m) (hle : m ≤ β ^ K)
    (hE : (acceptSet β K m).Nonempty) :
    have : NeZero m := ⟨hm.ne'⟩
    (Cslib.Probability.PMF.uniformOfFinset (acceptSet β K m) hE).map
        (fun x : Fin (β ^ K) => (⟨x.val % m, Nat.mod_lt x.val hm⟩ : Fin m)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hqpos : 0 < β ^ K / m := Nat.div_pos hle hm
  ext r
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype]
  have hsum : ∑ x : Fin (β ^ K), (if r = ⟨x.val % m, Nat.mod_lt x.val hm⟩ then
      Cslib.Probability.PMF.uniformOfFinset (acceptSet β K m) hE x else 0) =
      ((β ^ K / m : ℕ) : ℝ≥0∞) * (((β ^ K / m) * m : ℕ) : ℝ≥0∞)⁻¹ := by
    have hfc := acceptSet_fiber_card (β := β) (K := K) hm r
    have hac := acceptSet_card (β := β) (K := K) hm
    have hsub : ((acceptSet β K m).filter fun x : Fin (β ^ K) => x.val % m = r.val) ⊆
        Finset.univ := Finset.subset_univ _
    rw [← hfc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_subset (f := fun x : Fin (β ^ K) =>
      if r = ⟨x.val % m, Nat.mod_lt x.val hm⟩ then
        Cslib.Probability.PMF.uniformOfFinset (acceptSet β K m) hE x else 0) hsub
      fun x _ hx => ?_).symm.trans ?_
    · by_cases hr : r = ⟨x.val % m, Nat.mod_lt x.val hm⟩
      · have hnot : x ∉ acceptSet β K m := fun hm' =>
          hx (Finset.mem_filter.mpr ⟨hm', (congrArg Fin.val hr).symm⟩)
        simp [Cslib.Probability.PMF.uniformOfFinset_apply, hnot]
      · simp only [hr, ↓reduceIte]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hacc, hmod⟩ := Finset.mem_filter.mp hx
      have hr_eq : r = ⟨x.val % m, Nat.mod_lt x.val hm⟩ := Fin.ext hmod.symm
      rw [hfc, ← hac]
      simp only [hr_eq, ↓reduceIte, Cslib.Probability.PMF.uniformOfFinset_apply, hacc]
  refine (Finset.sum_congr rfl fun _ _ => by congr).trans (hsum.trans ?_)
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hqpos.ne'))
    (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hqpos.ne') (ENNReal.natCast_ne_top _), one_mul]

private theorem three_quarters_le_accept_prob {w₂ d a b : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    (hb : b < radix w₂ ^ d) :
    (3 : ℝ≥0∞) / 4 ≤ ((acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card : ℝ≥0∞) /
      ((radix w₂ ^ oversampleDigits d a : ℕ) : ℝ≥0∞) := by
  set N := radix w₂ ^ oversampleDigits d a
  have hNpos : 0 < N := pow_pos (Nat.two_pow_pos _) _
  have h4 : 4 ≤ 2 ^ (a * w₂) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.two_pos (by nlinarith))
  have hrem : 4 * (N % (b + 1)) < N := by
    have hmul := mul_two_pow_le_radix_oversample (a := a) hw₂ hb
    have hmod := Nat.mod_lt N (Nat.succ_pos b)
    have h4b : (b + 1) * 4 ≤ N := (Nat.mul_le_mul_left (b + 1) h4).trans hmul
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmod (by decide)) (mul_comm 4 _ ▸ h4b)
  have hcard : (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card + N % (b + 1) = N := by
    rw [acceptSet_card (Nat.succ_pos b), mul_comm]
    exact Nat.div_add_mod N (b + 1)
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hNpos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast (by omega : 3 * N ≤ (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).card * 4)

/-! ## Section 2: Register layout and small register-only utilities -/

/-- Total physical registers used by `oversampleCode d a`. -/
abbrev oversampleRegs (d a : ℕ) : ℕ := 13 * d + 18 * a + 23

private abbrev osWorkSize (d a : ℕ) : ℕ := divModRegs (oversampleDigits d a + 1) (d + 1)

private abbrev regSlice {n : ℕ} (start len : ℕ) (h : start + len ≤ n) : List (Fin n) :=
  List.ofFn fun k : Fin len => ⟨start + k.val, by omega⟩

private abbrev osRadixPred (d a : ℕ) : Fin (oversampleRegs d a) :=
  ⟨divModRegs (oversampleDigits d a + 1) (d + 1), by
    dsimp [oversampleRegs, oversampleDigits, divModRegs]
    omega⟩

/-- Acceptance flag register of `oversampleSingleAttemptCode d a` (`1` iff accepted, `0` while
retrying). -/
abbrev oversampleDone (d a : ℕ) : Fin (oversampleRegs d a) :=
  ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 1, by
    dsimp [oversampleRegs, oversampleDigits, divModRegs]
    omega⟩

private abbrev osZero (d a : ℕ) : Fin (oversampleRegs d a) :=
  ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 2, by
    dsimp [oversampleRegs, oversampleDigits, divModRegs]
    omega⟩

/-- Little-endian `d`-limb input slice holding the inclusive upper bound `b` (preserved). -/
abbrev oversampleIn (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  List.ofFn fun k : Fin d => ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 3 + k.val, by
    dsimp [oversampleRegs, oversampleDigits, divModRegs]
    omega⟩

private abbrev osMod (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 3 + d) (d + 1) (by
    dsimp [osWorkSize, oversampleRegs, oversampleDigits, divModRegs]
    omega)

private abbrev osQMax (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 4 + 2 * d) (oversampleDigits d a + 1) (by
    dsimp [osWorkSize, oversampleRegs, oversampleDigits, divModRegs]
    omega)

private abbrev osDraw (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 5 + 3 * d + 3 * a) (oversampleDigits d a) (by
    dsimp [osWorkSize, oversampleRegs, oversampleDigits, divModRegs]
    omega)

private abbrev osQuot (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  regSlice (osWorkSize d a + 5 + 4 * d + 6 * a) (oversampleDigits d a + 1) (by
    dsimp [osWorkSize, oversampleRegs, oversampleDigits, divModRegs]
    omega)

/-- Little-endian `d`-limb output slice receiving the uniform remainder in `[0, b]`. -/
abbrev oversampleOut (d a : ℕ) : List (Fin (oversampleRegs d a)) :=
  List.ofFn fun k : Fin d =>
    ⟨divModRegs (oversampleDigits d a + 1) (d + 1) + 6 + 5 * d + 9 * a + k.val, by
      dsimp [oversampleRegs, oversampleDigits, divModRegs]
      omega⟩

private abbrev workEmbed (d a m : ℕ) (hm : m ≤ osWorkSize d a) (k : Fin m) :
    Fin (oversampleRegs d a) :=
  ⟨k.val, by
    have := k.isLt
    dsimp [osWorkSize, oversampleRegs, oversampleDigits, divModRegs] at hm ⊢
    omega⟩

private theorem workEmbed_injective (d a m : ℕ) (hm : m ≤ osWorkSize d a) :
    Function.Injective (workEmbed d a m hm) := fun _ _ h =>
  Fin.ext (by simpa [workEmbed] using congrArg Fin.val h)

private theorem regSlice_nodup {n start len : ℕ} (h : start + len ≤ n) :
    (regSlice start len h).Nodup :=
  List.nodup_ofFn.mpr fun _ _ he => Fin.ext (by simpa using congrArg Fin.val he)

private theorem regSlice_bounds {n start len : ℕ} {h : start + len ≤ n} {i : Fin n}
    (hi : i ∈ regSlice start len h) : start ≤ i.val ∧ i.val < start + len := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt start⟩

private theorem oversampleIn_eq (d a : ℕ) :
    oversampleIn d a = regSlice (osWorkSize d a + 3) d (by
      dsimp [osWorkSize, oversampleRegs, oversampleDigits, divModRegs]
      omega) := rfl

private theorem oversampleOut_eq (d a : ℕ) :
    oversampleOut d a = regSlice (osWorkSize d a + 6 + 5 * d + 9 * a) d (by
      dsimp [osWorkSize, oversampleRegs, oversampleDigits, divModRegs]
      omega) := rfl

private theorem not_mem_workMap {d a m : ℕ} (hm : m ≤ osWorkSize d a) (ws : List (Fin m))
    {i : Fin (oversampleRegs d a)} (hi : osWorkSize d a ≤ i.val) :
    i ∉ ws.map (workEmbed d a m hm) := fun hmem => by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hmem
  exact absurd (lt_of_lt_of_le k.isLt hm) (not_lt.mpr hi)

private theorem map_regs_bounds {n : ℕ} {ds : List (Fin n)} {x y : Data n} {lo hi : ℕ}
    (hds : ∀ i ∈ ds, lo ≤ i.val ∧ i.val < hi)
    (heq : ∀ i : Fin n, lo ≤ i.val → i.val < hi → y.regs i = x.regs i) :
    ds.map y.regs = ds.map x.regs :=
  List.map_congr_left fun i hmem => let ⟨h1, h2⟩ := hds i hmem; heq i h1 h2

private def clearRegs {n : ℕ} (ds : List (Fin n)) : Code .exact n :=
  ds.foldr (fun d acc => .seq (.op (.const d 0)) acc) .skip

private def copyRegs {n : ℕ} : List (Fin n) → List (Fin n) → Code .exact n
  | a :: as, d :: ds => .seq (.op (.copy d a)) (copyRegs as ds)
  | _, _ => .skip

private theorem clearRegs_isRegOnly {n : ℕ} (ds : List (Fin n)) : IsRegOnlyCode (clearRegs ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

private theorem copyRegs_isRegOnly {n : ℕ} (as ds : List (Fin n)) :
    IsRegOnlyCode (copyRegs as ds) := by
  induction as generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ ds => exact ⟨trivial, ih ds⟩

private theorem clearRegs_exec {n w : ℕ} (ds : List (Fin n)) (hnd : ds.Nodup) (x : Data n) :
    ∃ y, ExecWithin (B := .exact) w (clearRegs ds) x y ds.length ∧
      (∀ d ∈ ds, y.regs d = 0) ∧ y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil => exact ⟨x, Cslib.Program.ExecWithin.skip, by simp, rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨y, hy, hy0, hym, hyf⟩ := ih hnd' (x.set d 0)
    refine ⟨y, by simpa [clearRegs, Nat.add_comm] using
        (ExecWithin.const (B := .exact) (fits_zero w)).seq hy,
      fun i hi => ?_, hym, fun i hi => ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · rw [hyf i hdnot]
        simp
      · exact hy0 i hi
    · rw [hyf i (List.not_mem_of_not_mem_cons hi)]
      simp [List.ne_of_not_mem_cons hi]

private theorem copyRegs_exec {n w : ℕ} (as ds : List (Fin n)) (hlen : as.length = ds.length)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data n) :
    ∃ y, ExecWithin (B := .exact) w (copyRegs as ds) x y ds.length ∧
      ds.map y.regs = as.map x.regs ∧ y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction as generalizing ds x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, Cslib.Program.ExecWithin.skip, rfl, rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdis' : List.Disjoint ds as :=
      fun i hi hj => hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)
    obtain ⟨y, hy, hm, hmem, hf⟩ := ih ds (by simpa using hlen) hnd' hdis' (x.set d (x.regs a))
    refine ⟨y, by simpa [copyRegs, Nat.add_comm] using (ExecWithin.copy (B := .exact)).seq hy,
      congrArg₂ List.cons (by rw [hf d hdnot]; simp) (hm.trans (List.map_congr_left fun i hi => by
        have hne : i ≠ d := fun h => hdis (h ▸ List.mem_cons_self) (List.mem_cons_of_mem a hi)
        simp [hne])),
      hmem, fun i hi => (hf i (List.not_mem_of_not_mem_cons hi)).trans
        (by simp [List.ne_of_not_mem_cons hi])⟩

private theorem bounded_of_regs_map {m n β : ℕ} {x : Data m} {y : Data n}
    {as : List (Fin m)} {bs : List (Fin n)} (h : bs.map y.regs = as.map x.regs)
    (hb : Bounded β x as) : Bounded β y bs := fun i hi => by
  obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp (h ▸ List.mem_map_of_mem (f := y.regs) hi)
  exact hjeq ▸ hb j hj

private theorem value_of_regs_map {m n β : ℕ} {x : Data m} {y : Data n}
    {as : List (Fin m)} {bs : List (Fin n)} (h : bs.map y.regs = as.map x.regs) :
    value β y bs = value β x as :=
  congrArg (Nat.ofDigits β) h

private theorem value_oversampleIn_lt {d a w₂ : ℕ} {x : Data (oversampleRegs d a)}
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    value (radix w₂) x (oversampleIn d a) < radix w₂ ^ d := by
  have h := Nat.ofDigits_lt_base_pow_length_of_pos (Nat.two_pow_pos (w₂ / 2))
    ((oversampleIn d a).map x.regs) (List.forall_mem_map.mpr hin)
  simpa [value, List.length_map, List.length_ofFn, radix] using h

private theorem in_map_eq_of_val {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) {x y : Data (oversampleRegs d a)}
    (hx : Bounded (radix w₂) x (oversampleIn d a)) (hy : Bounded (radix w₂) y (oversampleIn d a))
    (hval : value (radix w₂) y (oversampleIn d a) = value (radix w₂) x (oversampleIn d a)) :
    (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs :=
  Nat.ofDigits_inj_of_len_eq (one_lt_radix hw₂) (by simp)
    (List.forall_mem_map.mpr hy) (List.forall_mem_map.mpr hx) hval

private theorem value_pad_snoc {n β : ℕ} {x : Data n} {ds : List (Fin n)} {k : ℕ}
    (hlen : ds.length = k + 1) :
    value β x ds = value β x (ds.take k) + β ^ k * x.regs ds[k] := by
  have hsp : ds.take k ++ [ds[k]] = ds := by
    rw [← List.take_succ_eq_append_getElem (by omega), ← hlen, List.take_length]
  conv_lhs => rw [← hsp]
  rw [value, List.map_append, List.map_singleton, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_map, List.length_take_of_le (by omega : k ≤ ds.length)]
  rfl

private theorem value_eq_zero_of_all {n β : ℕ} {x : Data n} {ds : List (Fin n)}
    (h : ∀ i ∈ ds, x.regs i = 0) : value β x ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [value_cons, h d List.mem_cons_self, ih fun i hi => h i (List.mem_cons_of_mem d hi)]
    simp

private theorem work_disjoint_slice {d a m start len : ℕ} (hm : m ≤ osWorkSize d a)
    (hs : osWorkSize d a ≤ start) (he : start + len ≤ oversampleRegs d a) (ws : List (Fin m)) :
    List.Disjoint (ws.map (workEmbed d a m hm)) (regSlice start len he) :=
  List.disjoint_left.mpr fun _ hi₁ hi₂ =>
    not_mem_workMap hm ws (hs.trans (regSlice_bounds hi₂).1) hi₁

private theorem isRegOnly_rename {m n : ℕ} (f : Fin m → Fin n) {c : Code .exact m}
    (h : IsRegOnlyCode c) : IsRegOnlyCode (c.rename f) := by
  induction c with
  | op o => cases o <;> exact h
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | skip => trivial
  | loop _ _ ih | loopUntil _ _ ih => exact ih h
  | rand => exact h

private theorem exec_work_sub {d a m w T : ℕ} (hm : m ≤ osWorkSize d a)
    {c : Code .exact m} {x : Data (oversampleRegs d a)} {z : Data m}
    (hz : ExecWithin w c (x.comap (workEmbed d a m hm)) z T) :
    let y := z.extend (workEmbed d a m hm) x
    ExecWithin w (c.rename (workEmbed d a m hm)) x y T ∧ y.mem = z.mem ∧
      (∀ k : Fin m, y.regs (workEmbed d a m hm k) = z.regs k) ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → y.regs i = x.regs i := by
  have hinj := workEmbed_injective d a m hm
  refine ⟨hz.rename hinj, rfl, fun k => hinj.extend_apply z.regs x.regs k, fun i hi => ?_⟩
  exact Function.extend_apply' z.regs x.regs i fun ⟨k, hk⟩ => by
    have hval := congrArg Fin.val hk
    have hklt := k.isLt
    dsimp [workEmbed] at hval
    omega

/-! ## Section 3: Gadget code definitions and deterministic specs -/

private theorem add_fits_work (d a : ℕ) : 3 * (d + 1) + 5 ≤ osWorkSize d a := by
  dsimp [osWorkSize, oversampleDigits, divModRegs]
  omega

private theorem lt_fits_work (d a : ℕ) : 2 * (oversampleDigits d a + 1) + 5 ≤ osWorkSize d a := by
  dsimp [osWorkSize, oversampleDigits, divModRegs]
  omega

private abbrev dmEmb (d a : ℕ) := workEmbed d a (osWorkSize d a) le_rfl
private abbrev addEmb (d a : ℕ) := workEmbed d a (3 * (d + 1) + 5) (add_fits_work d a)
private abbrev ltEmb (d a : ℕ) :=
  workEmbed d a (2 * (oversampleDigits d a + 1) + 5) (lt_fits_work d a)

private def radixPredSetup (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let r0 := dmEmb d a ⟨0, by dsimp [osWorkSize, divModRegs]; omega⟩
  let r1 := dmEmb d a ⟨1, by dsimp [osWorkSize, divModRegs]; omega⟩
  let r2 := dmEmb d a ⟨2, by dsimp [osWorkSize, divModRegs]; omega⟩
  let r3 := dmEmb d a ⟨3, by dsimp [osWorkSize, divModRegs]; omega⟩
  .seq (.op (.exactWidth r0)) <|
  .seq (.op (.const r1 2)) <|
  .seq (.op (.exactBin .div r2 r0 r1)) <|
  .seq (.op (.const r1 1)) <|
  .seq (.op (.exactBin .shiftLeft r3 r1 r2)) <|
  .seq (.op (.exactBin .sub (osRadixPred d a) r3 r1)) <|
  .seq (.op (.const (osZero d a) 0)) <|
  .op (.const (oversampleDone d a) 0)

private def computeModPrepCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let e := addEmb d a
  .seq (copyRegs (oversampleIn d a) (((binFlagLeft (d + 1)).map e).take d)) <|
  .seq (.op (.const (e ⟨4 + d, by omega⟩) 0)) <|
  .seq (.op (.const (e ⟨4 + (d + 1), by omega⟩) 1)) <|
  clearRegs (((binFlagRight (d + 1)).map e).drop 1)

private def computeModCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let e := addEmb d a
  .seq (computeModPrepCode d a) <|
  .seq ((addCode (d + 1)).rename e) <|
  copyRegs ((binFlagOut (d + 1)).map e) (osMod d a)

private def runDivModPrepCode (d a : ℕ) (topBit : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  let e := dmEmb d a
  let dvd := (divModDividend (K + 1) (d + 1)).map e
  .seq (if topBit = 1 then clearRegs (dvd.take K) else copyRegs (osDraw d a) (dvd.take K)) <|
  .seq (.op (.const (e ⟨4 + K, by dsimp [osWorkSize, divModRegs]; omega⟩) topBit)) <|
  copyRegs (osMod d a) ((divModDivisor (K + 1) (d + 1)).map e)

private def runDivModCode (d a : ℕ) (topBit : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  .seq (runDivModPrepCode d a topBit) ((divModCode (K + 1) (d + 1)).rename (dmEmb d a))

private def oversampleSetupCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  .seq (radixPredSetup d a) <|
  .seq (computeModCode d a) <|
  .seq (runDivModCode d a 1) <|
  copyRegs ((divModQuot (K + 1) (d + 1)).map (dmEmb d a)) (osQMax d a)

private def sampleDigitsCode {n : ℕ} (boundReg : Fin n) : List (Fin n) → Code .exact n
  | [] => .skip
  | r :: rs => .seq (.rand r boundReg) (sampleDigitsCode boundReg rs)

private def compareQuotCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  let el := ltEmb d a
  .seq (copyRegs (osQuot d a) ((cmpLeft (K + 1)).map el)) <|
  .seq (copyRegs (osQMax d a) ((cmpRight (K + 1)).map el)) <|
  .seq ((ltCode (K + 1)).rename el) <|
  .op (.copy (oversampleDone d a) (el (cmpOut (K + 1))))

private def oversampleCheckCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  let K := oversampleDigits d a
  let e := dmEmb d a
  .seq (runDivModCode d a 0) <|
  .seq (copyRegs (((divModRem (K + 1) (d + 1)).map e).take d) (oversampleOut d a)) <|
  .seq (copyRegs ((divModQuot (K + 1) (d + 1)).map e) (osQuot d a)) <|
  compareQuotCode d a

private def oversampleTrialCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  .seq (sampleDigitsCode (osRadixPred d a) (osDraw d a)) (oversampleCheckCode d a)

/-- Setup followed by exactly one rejection-sampling trial (`oversampleDone d a = 1` on success). -/
def oversampleSingleAttemptCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  .seq (oversampleSetupCode d a) (oversampleTrialCode d a)

/-- Full register-only oversampling rejection sampler looping until `oversampleDone d a ≠ 0`. -/
def oversampleCode (d a : ℕ) : Code .exact (oversampleRegs d a) :=
  .seq (oversampleSetupCode d a)
    (.loop (.eq (oversampleDone d a) (osZero d a)) (oversampleTrialCode d a))

/-- Worst-case instruction count of the setup phase of `oversampleCode d a`. -/
abbrev oversampleSetupSteps (d a : ℕ) : ℕ :=
  let K := oversampleDigits d a
  divModSteps (K + 1) (d + 1) + 2 * K + 8 * d + 25

/-- Worst-case instruction count of one trial of `oversampleCode d a`. -/
abbrev oversampleTrialSteps (d a : ℕ) : ℕ :=
  let K := oversampleDigits d a
  divModSteps (K + 1) (d + 1) + 9 * K + 2 * d + 11

/-- Worst-case instruction count when `oversampleCode d a` accepts on the first trial. -/
abbrev oversampleFirstTrySteps (d a : ℕ) : ℕ :=
  oversampleSetupSteps d a + oversampleTrialSteps d a + 4

/-- Unconditional upper bound on the expected instruction count of `oversampleCode d a` for
`1 ≤ a` (using acceptance probability `≥ 3 / 4`, hence `1 / p_acc ≤ 4 / 3 ≤ 2`). -/
abbrev oversampleExpectedSteps (d a : ℕ) : ℕ :=
  oversampleSetupSteps d a + 2 * (oversampleTrialSteps d a + 2) + 2

private structure OversampleInv (d a w₂ b : ℕ) (baseMem : ℕ → ℕ)
    (z : Data (oversampleRegs d a)) : Prop where
  bounded : z.Bounded w₂
  mem_eq : z.mem = baseMem
  radixPred_eq : z.regs (osRadixPred d a) = radix w₂ - 1
  zero_eq : z.regs (osZero d a) = 0
  in_bounded : Bounded (radix w₂) z (oversampleIn d a)
  in_val : value (radix w₂) z (oversampleIn d a) = b
  mod_bounded : Bounded (radix w₂) z (osMod d a)
  mod_val : value (radix w₂) z (osMod d a) = b + 1
  qMax_bounded : Bounded (radix w₂) z (osQMax d a)
  qMax_val : value (radix w₂) z (osQMax d a) = radix w₂ ^ oversampleDigits d a / (b + 1)

private theorem oversampleInv_of_eq {d a w₂ b : ℕ} {baseMem : ℕ → ℕ}
    {x y : Data (oversampleRegs d a)} (hinv : OversampleInv d a w₂ b baseMem x)
    (hyb : y.Bounded w₂) (hym : y.mem = x.mem)
    (heq : ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val →
      i.val < osWorkSize d a + 5 + 3 * d + 3 * a → i ≠ oversampleDone d a → y.regs i = x.regs i) :
    OversampleInv d a w₂ b baseMem y := by
  have hdone_v : (oversampleDone d a).val = osWorkSize d a + 1 := rfl
  have hrp_v : (osRadixPred d a).val = osWorkSize d a := rfl
  have hz_v : (osZero d a).val = osWorkSize d a + 2 := rfl
  have hslice {s len : ℕ} (hs : osWorkSize d a + 3 ≤ s)
      (he : s + len ≤ osWorkSize d a + 5 + 3 * d + 3 * a)
      (hb : s + len ≤ oversampleRegs d a) : (regSlice s len hb).map y.regs =
        (regSlice s len hb).map x.regs :=
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i h1 h2 =>
      heq i (by omega) (by omega) (Fin.ne_of_val_ne (by omega))
  have hin : (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs := by
    rw [oversampleIn_eq]
    exact hslice le_rfl (by omega) _
  have hmod : (osMod d a).map y.regs = (osMod d a).map x.regs :=
    hslice (by omega) (by omega) _
  have hqm : (osQMax d a).map y.regs = (osQMax d a).map x.regs :=
    hslice (by omega) (by dsimp [oversampleDigits]; omega) _
  exact ⟨hyb, hym.trans hinv.mem_eq,
    (heq _ (by omega) (by omega) (Fin.ne_of_val_ne (by omega))).trans hinv.radixPred_eq,
    (heq _ (by omega) (by omega) (Fin.ne_of_val_ne (by omega))).trans hinv.zero_eq,
    bounded_of_regs_map hin hinv.in_bounded, (value_of_regs_map hin).trans hinv.in_val,
    bounded_of_regs_map hmod hinv.mod_bounded, (value_of_regs_map hmod).trans hinv.mod_val,
    bounded_of_regs_map hqm hinv.qMax_bounded, (value_of_regs_map hqm).trans hinv.qMax_val⟩

private theorem oversampleSetupCode_isRegOnly (d a : ℕ) :
    IsRegOnlyCode (oversampleSetupCode d a) := by
  dsimp [oversampleSetupCode, radixPredSetup, computeModCode, computeModPrepCode, runDivModCode,
    runDivModPrepCode]
  exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    ⟨⟨copyRegs_isRegOnly _ _, trivial, trivial, clearRegs_isRegOnly _⟩,
      isRegOnly_rename _ (addCode_isRegOnlyCode _), copyRegs_isRegOnly _ _⟩,
    ⟨⟨clearRegs_isRegOnly _, trivial, copyRegs_isRegOnly _ _⟩,
      isRegOnly_rename _ (divModCode_isRegOnlyCode _ _)⟩,
    copyRegs_isRegOnly _ _⟩

private theorem oversampleCheckCode_isRegOnly (d a : ℕ) :
    IsRegOnlyCode (oversampleCheckCode d a) := by
  dsimp [oversampleCheckCode, runDivModCode, runDivModPrepCode, compareQuotCode]
  exact ⟨⟨⟨copyRegs_isRegOnly _ _, trivial, copyRegs_isRegOnly _ _⟩,
      isRegOnly_rename _ (divModCode_isRegOnlyCode _ _)⟩,
    copyRegs_isRegOnly _ _, copyRegs_isRegOnly _ _,
    ⟨copyRegs_isRegOnly _ _, copyRegs_isRegOnly _ _, isRegOnly_rename _ (ltCode_isRegOnlyCode _),
      trivial⟩⟩

private theorem radixPredSetup_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (oversampleRegs d a)) :
    ∃ y, ExecWithin w₂ (radixPredSetup d a) x y 8 ∧
      y.regs (osRadixPred d a) = radix w₂ - 1 ∧ y.regs (osZero d a) = 0 ∧
      y.regs (oversampleDone d a) = 0 ∧ y.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a + 3 ≤ i.val → y.regs i = x.regs i := by
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  have h2 : Fits w₂ 2 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right Nat.two_pos hw₂)
  have h1 : Fits w₂ 1 := fits_one (by omega)
  have hh : Fits w₂ (w₂ / 2) := (fits_self w₂).of_le (Nat.div_le_self w₂ 2)
  have hrf : Fits w₂ (radix w₂) := radix_fits hw₂
  have hsh : 1 <<< (w₂ / 2) = radix w₂ := by
    rw [Nat.shiftLeft_eq, one_mul]
    rfl
  have hne : ∀ (p q : ℕ) (hp : p < oversampleRegs d a) (hq : q < oversampleRegs d a),
      p ≠ q → (⟨p, hp⟩ : Fin (oversampleRegs d a)) ≠ ⟨q, hq⟩ := fun _ _ _ _ h he =>
    h (congrArg Fin.val he)
  have hW : 4 ≤ osWorkSize d a := by dsimp [osWorkSize, divModRegs]; omega
  let eop {f : BinOp} {p q r : Fin (oversampleRegs d a)} {s : Data (oversampleRegs d a)} {v : ℕ}
      (hf : f.evalExact (s.regs q) (s.regs r) = some v) (hv : Fits w₂ v) :
      ExecWithin (B := .exact) w₂ (.op (.exactBin f p q r)) s (s.set p v) 1 :=
    ExecWithin.op (by simp only [Op.eval_exactBin, hf, Option.bind_some]; exact Data.put_of_fits hv)
  let x1 := x.set (dmEmb d a ⟨0, by omega⟩) w₂
  let x2 := x1.set (dmEmb d a ⟨1, by omega⟩) 2
  let x3 := x2.set (dmEmb d a ⟨2, by omega⟩) (w₂ / 2)
  let x4 := x3.set (dmEmb d a ⟨1, by omega⟩) 1
  let x5 := x4.set (dmEmb d a ⟨3, by omega⟩) (radix w₂)
  let x6 := x5.set (osRadixPred d a) (radix w₂ - 1)
  let x7 := x6.set (osZero d a) 0
  have s1 : ExecWithin (B := .exact) w₂ (.op (.exactWidth (dmEmb d a ⟨0, by omega⟩))) x x1 1 :=
    ExecWithin.alu rfl (fits_self w₂)
  have s2 : ExecWithin (B := .exact) w₂ (.op (.const (dmEmb d a ⟨1, by omega⟩) 2)) x1 x2 1 :=
    ExecWithin.const h2
  have s3 : ExecWithin (B := .exact) w₂ (.op (.exactBin .div (dmEmb d a ⟨2, by omega⟩)
      (dmEmb d a ⟨0, by omega⟩) (dmEmb d a ⟨1, by omega⟩))) x2 x3 1 :=
    eop (by simp [x2, x1]) hh
  have s4 : ExecWithin (B := .exact) w₂ (.op (.const (dmEmb d a ⟨1, by omega⟩) 1)) x3 x4 1 :=
    ExecWithin.const h1
  have s5 : ExecWithin (B := .exact) w₂ (.op (.exactBin .shiftLeft (dmEmb d a ⟨3, by omega⟩)
      (dmEmb d a ⟨1, by omega⟩) (dmEmb d a ⟨2, by omega⟩))) x4 x5 1 :=
    eop (by simp [x4, x3, dmEmb, workEmbed, hne, hsh]) hrf
  have s6 : ExecWithin (B := .exact) w₂ (.op (.exactBin .sub (osRadixPred d a)
      (dmEmb d a ⟨3, by omega⟩) (dmEmb d a ⟨1, by omega⟩))) x5 x6 1 :=
    eop (by simp [x5, x4, dmEmb, hne]; omega) (hrf.of_le (Nat.sub_le _ _))
  have s7 : ExecWithin (B := .exact) w₂ (.op (.const (osZero d a) 0)) x6 x7 1 :=
    ExecWithin.const (fits_zero w₂)
  have s8 := ExecWithin.const (B := .exact) (d := oversampleDone d a) (x := x7) (fits_zero w₂)
  refine ⟨_, s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8)))))),
    by simp [x7, x6, osRadixPred, osZero, oversampleDone, hne],
    by simp [x7, osZero, oversampleDone, hne], by simp, rfl, fun i hi => ?_⟩
  simp only [x7, x6, x5, x4, x3, x2, x1, Data.set_regs, dmEmb, workEmbed, osRadixPred, osZero,
    oversampleDone]
  have hi' : divModRegs (oversampleDigits d a + 1) (d + 1) + 3 ≤ i.val := hi
  update_simp

private theorem computeMod_prepare {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (oversampleRegs d a))
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let e := addEmb d a
    ∃ u, ExecWithin w₂ (computeModPrepCode d a) x u (2 * d + 2) ∧
      Bounded (radix w₂) (u.comap e) (binFlagLeft (d + 1)) ∧
      Bounded (radix w₂) (u.comap e) (binFlagRight (d + 1)) ∧
      value (radix w₂) (u.comap e) (binFlagLeft (d + 1)) = value (radix w₂) x (oversampleIn d a) ∧
      value (radix w₂) (u.comap e) (binFlagRight (d + 1)) = 1 ∧
      u.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → u.regs i = x.regs i :=
  by
  let e := addEmb d a
  have hinj := workEmbed_injective d a _ (add_fits_work d a)
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  have hW := add_fits_work d a
  have hl_nd : ((binFlagLeft (d + 1)).map e).Nodup :=
    (Multiword.Schoolbook.nodup_registers 0 (d + 1) _).map hinj
  have hr_nd : ((binFlagRight (d + 1)).map e).Nodup :=
    (Multiword.Schoolbook.nodup_registers (d + 1) (d + 1) _).map hinj
  have hdis_l : List.Disjoint (((binFlagLeft (d + 1)).map e).take d) (oversampleIn d a) := by
    rw [oversampleIn_eq]
    exact fun i h1 h2 => work_disjoint_slice hW (by omega) _ _ (List.mem_of_mem_take h1) h2
  obtain ⟨u1, hu1, hu1m, hm1, hu1f⟩ := copyRegs_exec (w := w₂) (oversampleIn d a)
    (((binFlagLeft (d + 1)).map e).take d) (by simp [Multiword.Schoolbook.registers])
    hl_nd.take hdis_l x
  let pL := e ⟨4 + d, by omega⟩
  let pR := e ⟨4 + (d + 1), by omega⟩
  let u2 := (u1.set pL 0).set pR 1
  have hlv : pL.val = 4 + d := rfl
  have hrv : pR.val = 4 + (d + 1) := rfl
  obtain ⟨u3, hu3, hu3z, hm3, hu3f⟩ := clearRegs_exec (w := w₂)
    (((binFlagRight (d + 1)).map e).drop 1) hr_nd.drop u2
  have hnr_lt {p : Fin (oversampleRegs d a)} (hp : p.val < 4 + (d + 1) + 1) :
      p ∉ ((binFlagRight (d + 1)).map e).drop 1 := fun hm => by
    obtain ⟨k, _, hke⟩ := List.getElem_of_mem hm
    rw [List.getElem_drop, List.getElem_map] at hke
    have hv := congrArg Fin.val hke
    simp only [Multiword.Schoolbook.registers, List.getElem_ofFn, e] at hv
    omega
  have hllen : (binFlagLeft (d + 1)).length = d + 1 := by
    simp [binFlagLeft, Multiword.Schoolbook.registers]
  have hrlen : (binFlagRight (d + 1)).length = d + 1 := by
    simp [binFlagRight, Multiword.Schoolbook.registers]
  have hlm : ((binFlagLeft (d + 1)).take d).map (u3.comap e).regs = (oversampleIn d a).map x.regs :=
    by
    change ((binFlagLeft (d + 1)).take d).map (u3.regs ∘ e) = _
    rw [show ((binFlagLeft (d + 1)).take d).map (u3.regs ∘ e) =
        (((binFlagLeft (d + 1)).map e).take d).map u3.regs by simp [List.map_take, List.map_map],
      ← hu1m]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    rw [List.length_take_of_le (by simp [hllen])] at hk
    rw [List.getElem_take, List.getElem_map]
    have hkv : (e ((binFlagLeft (d + 1))[k]'(by omega))).val = 4 + k := by
      simp only [binFlagLeft, Multiword.Schoolbook.registers, List.getElem_ofFn, e]
    rw [hu3f _ (hnr_lt (by omega))]
    simp only [u2]
    update_simp
  have hltop : (u3.comap e).regs ((binFlagLeft (d + 1))[d]'(by omega)) = 0 := by
    have heq : e ((binFlagLeft (d + 1))[d]'(by omega)) = pL := Fin.ext (by
      simp only [binFlagLeft, Multiword.Schoolbook.registers, pL, e, List.getElem_ofFn])
    simp only [Data.comap_regs, heq]
    rw [hu3f _ (hnr_lt (by omega))]
    simp only [u2]
    update_simp
  have hr0 : (u3.comap e).regs ((binFlagRight (d + 1))[0]'(by omega)) = 1 := by
    have heq : e ((binFlagRight (d + 1))[0]'(by omega)) = pR := by
      simp [binFlagRight, Multiword.Schoolbook.registers, pR, e]
    simp only [Data.comap_regs, heq]
    rw [hu3f _ (hnr_lt (by omega))]
    simp [u2]
  have hrtail : ∀ i ∈ (binFlagRight (d + 1)).drop 1, (u3.comap e).regs i = 0 := fun i hi =>
    hu3z (e i) ((List.map_drop (f := e) (l := binFlagRight (d + 1)) (i := 1)) ▸
      List.mem_map_of_mem hi)
  have hspl : (binFlagLeft (d + 1)).take d ++ [(binFlagLeft (d + 1))[d]'(by omega)] =
      binFlagLeft (d + 1) := by
    rw [← List.take_succ_eq_append_getElem (by omega)]
    exact List.take_of_length_le hllen.le
  have hspr : (binFlagRight (d + 1))[0]'(by omega) :: (binFlagRight (d + 1)).drop 1 =
      binFlagRight (d + 1) :=
    List.cons_getElem_drop_succ (h := by omega)
  have hsteps : ExecWithin w₂ (computeModPrepCode d a) x u3 (2 * d + 2) :=
    (hu1.seq ((ExecWithin.const (fits_zero w₂)).seq ((ExecWithin.const (fits_one (by omega))).seq
      hu3))).mono (by simp [hllen, hrlen]; omega)
  refine ⟨u3, hsteps,
    fun i hi => by
      rcases List.mem_append.mp (hspl ▸ hi) with h | h
      · exact bounded_of_regs_map hlm hin i h
      · rw [List.mem_singleton.mp h, hltop]
        omega,
    fun i hi => by
      rcases List.mem_cons.mp (hspr ▸ hi) with rfl | h
      · rw [hr0]
        omega
      · rw [hrtail i h]
        omega,
    by rw [value_pad_snoc (k := d) hllen, hltop, mul_zero,
        add_zero, value_of_regs_map hlm],
    by rw [← hspr, value_cons, hr0, value_eq_zero_of_all hrtail, mul_zero, add_zero],
    hm3.trans hm1, fun i hi => ?_⟩
  rw [hu3f i fun hm => not_mem_workMap hW _ hi (List.mem_of_mem_drop hm)]
  simp only [u2]
  update_simp
  exact hu1f i fun hm => not_mem_workMap hW _ hi (List.mem_of_mem_take hm)

private theorem computeModCode_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (oversampleRegs d a))
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    ∃ y, ExecWithin w₂ (computeModCode d a) x y (7 * d + 14) ∧
      Bounded (radix w₂) y (osMod d a) ∧
      value (radix w₂) y (osMod d a) = value (radix w₂) x (oversampleIn d a) + 1 ∧
      y.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → i ∉ osMod d a →
        y.regs i = x.regs i := by
  let e := addEmb d a
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  obtain ⟨u3, hu3, hlb, hrb, hvl, hvr, hm3, hge3⟩ := computeMod_prepare hw₂ x hin
  obtain ⟨z, hz, hzb, _, hzeq, hzmem, _⟩ := addCode_exec hw₂ (d + 1) (u3.comap e) hlb hrb
  obtain ⟨hu4, hm4, hu4in, hu4out⟩ := exec_work_sub (add_fits_work d a) hz
  obtain ⟨y, hy, hym, hmy, hyf⟩ := copyRegs_exec (w := w₂) ((binFlagOut (d + 1)).map e) (osMod d a)
    (by simp [Multiword.Schoolbook.registers]) (regSlice_nodup _)
    (work_disjoint_slice (add_fits_work d a) (by omega) _ _).symm (z.extend e u3)
  have hmap_o : (osMod d a).map y.regs = (binFlagOut (d + 1)).map z.regs :=
    hym.trans (by rw [List.map_map]; exact List.map_congr_left fun k _ => hu4in k)
  have hbin_lt := value_oversampleIn_lt hin
  have hcarry0 : z.regs (binFlagBit (d + 1)) = 0 := by
    rw [hvl, hvr, pow_succ] at hzeq
    by_contra hne
    have h1c : 1 ≤ z.regs (binFlagBit (d + 1)) := Nat.pos_of_ne_zero hne
    have hpow := Nat.one_le_pow d (radix w₂) (by omega)
    have hmul : radix w₂ ^ d * 2 ≤ z.regs (binFlagBit (d + 1)) * (radix w₂ ^ d * radix w₂) := by
      have h2 := Nat.mul_le_mul_left (radix w₂ ^ d) hβ
      exact h2.trans (Nat.le_mul_of_pos_left _ h1c)
    omega
  rw [hvl, hvr, hcarry0, zero_mul, add_zero] at hzeq
  have hseq : ExecWithin w₂ (computeModCode d a) x y (7 * d + 14) :=
    (hu3.seq (hu4.seq hy)).mono (by simp; omega)
  exact ⟨y, hseq, bounded_of_regs_map hmap_o hzb, (value_of_regs_map hmap_o).trans hzeq,
    hmy.trans (hm4.trans (hzmem.trans hm3)),
    fun i hi hnot => (hyf i hnot).trans ((hu4out i hi).trans (hge3 i hi))⟩

private theorem runDivMod_prepare {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (topBit : ℕ) (htb : topBit ≤ 1)
    (x : Data (oversampleRegs d a)) (hmod : Bounded (radix w₂) x (osMod d a))
    (hsrc : topBit = 0 → Bounded (radix w₂) x (osDraw d a)) :
    let K := oversampleDigits d a
    let e := dmEmb d a
    ∃ u, ExecWithin w₂ (runDivModPrepCode d a topBit) x u (K + d + 2) ∧
      Bounded (radix w₂) (u.comap e) (divModDividend (K + 1) (d + 1)) ∧
      Bounded (radix w₂) (u.comap e) (divModDivisor (K + 1) (d + 1)) ∧
      value (radix w₂) (u.comap e) (divModDividend (K + 1) (d + 1)) =
        (if topBit = 1 then radix w₂ ^ K else value (radix w₂) x (osDraw d a)) ∧
      value (radix w₂) (u.comap e) (divModDivisor (K + 1) (d + 1)) =
        value (radix w₂) x (osMod d a) ∧
      u.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → u.regs i = x.regs i :=
  by
  set K := oversampleDigits d a
  let e := dmEmb d a
  have hinj := workEmbed_injective d a (osWorkSize d a) le_rfl
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  let dvd := (divModDividend (K + 1) (d + 1)).map e
  let dvs := (divModDivisor (K + 1) (d + 1)).map e
  have hdvd_nd : dvd.Nodup := (Multiword.Schoolbook.nodup_registers 0 (K + 1) _).map hinj
  have hdvs_nd : dvs.Nodup := (Multiword.Schoolbook.nodup_registers (K + 1) (d + 1) _).map hinj
  have hpre : ∃ u1, ExecWithin w₂
      (if topBit = 1 then clearRegs (dvd.take K) else copyRegs (osDraw d a) (dvd.take K)) x u1 K ∧
      Bounded (radix w₂) u1 (dvd.take K) ∧
      value (radix w₂) u1 (dvd.take K) = (if topBit = 1 then 0 else value (radix w₂) x (osDraw d a))
      ∧ u1.mem = x.mem ∧ ∀ i ∉ dvd.take K, u1.regs i = x.regs i := by
    split_ifs with ht
    · obtain ⟨u1, hu1, hz, hm, hf⟩ := clearRegs_exec (w := w₂) (dvd.take K) hdvd_nd.take x
      exact ⟨u1, hu1.mono (by simp [dvd, Multiword.Schoolbook.registers]),
        fun i hi => by rw [hz i hi]; omega, value_eq_zero_of_all hz, hm, hf⟩
    · have hdis : List.Disjoint (dvd.take K) (osDraw d a) := fun i h1 h2 =>
        work_disjoint_slice le_rfl (by omega) _ _ (List.mem_of_mem_take h1) h2
      obtain ⟨u1, hu1, hmap, hm, hf⟩ := copyRegs_exec (w := w₂) (osDraw d a) (dvd.take K)
        (by simp [dvd, Multiword.Schoolbook.registers, K]) hdvd_nd.take hdis x
      exact ⟨u1, hu1.mono (by simp [dvd, Multiword.Schoolbook.registers]),
        bounded_of_regs_map hmap (hsrc (by omega)), value_of_regs_map hmap, hm, hf⟩
  obtain ⟨u1, hu1, hu1b, hu1v, hm1, hu1f⟩ := hpre
  let pTop := e ⟨4 + K, by dsimp [osWorkSize, divModRegs]; omega⟩
  have hnv_lt {p : Fin (oversampleRegs d a)} (hp : p.val < 4 + (K + 1)) : p ∉ dvs := fun hm => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have := Multiword.Schoolbook.registers_bounds hj
    dsimp [e, dmEmb, workEmbed] at hp
    omega
  obtain ⟨u3, hu3, hu3m, hm3, hu3f⟩ := copyRegs_exec (w := w₂) (osMod d a) dvs
    (by simp [dvs, Multiword.Schoolbook.registers]) hdvs_nd
    (work_disjoint_slice le_rfl (by omega) _ _) (u1.set pTop topBit)
  have hdvd_len : (divModDividend (K + 1) (d + 1)).length = K + 1 := by
    simp [divModDividend, Multiword.Schoolbook.registers]
  have hdvd_map : ((divModDividend (K + 1) (d + 1)).take K).map (u3.comap e).regs =
      (dvd.take K).map u1.regs := by
    rw [show dvd.take K = ((divModDividend (K + 1) (d + 1)).take K).map e from List.map_take.symm,
      List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    rw [List.length_take_of_le (by omega)] at hk
    have hk_lt : (e ((divModDividend (K + 1) (d + 1))[k]'(by omega))).val < 4 + (K + 1) := by
      simp only [divModDividend, Multiword.Schoolbook.registers, List.getElem_ofFn, e]
      omega
    have hk_ne : e ((divModDividend (K + 1) (d + 1))[k]'(by omega)) ≠ pTop := Fin.ne_of_val_ne (by
      simp only [pTop, e, divModDividend, Multiword.Schoolbook.registers, List.getElem_ofFn]
      omega)
    rw [List.getElem_take, Data.comap_regs, Function.comp_apply, hu3f _ (hnv_lt hk_lt)]
    exact Function.update_of_ne hk_ne _ _
  have hdvd_top : (u3.comap e).regs ((divModDividend (K + 1) (d + 1))[K]'(by omega)) = topBit := by
    have heq : e ((divModDividend (K + 1) (d + 1))[K]'(by omega)) = pTop := by
      apply Fin.ext
      simp only [divModDividend, Multiword.Schoolbook.registers, pTop, e, List.getElem_ofFn]
    simp only [Data.comap_regs, heq]
    have hpt_lt : pTop.val < 4 + (K + 1) := by dsimp [pTop, e, dmEmb, workEmbed]; omega
    rw [hu3f _ (hnv_lt hpt_lt)]
    simp
  have hdvs_map : (divModDivisor (K + 1) (d + 1)).map (u3.comap e).regs = (osMod d a).map x.regs :=
    by
    change (divModDivisor (K + 1) (d + 1)).map (u3.regs ∘ e) = (osMod d a).map x.regs
    rw [← List.map_map, hu3m]
    refine List.map_congr_left fun i hi => ?_
    have hb := (regSlice_bounds hi).1
    have hne : i ≠ pTop := Fin.ne_of_val_ne (by
      dsimp [pTop, e, dmEmb, workEmbed, osWorkSize, divModRegs] at hb ⊢; omega)
    exact (Function.update_of_ne hne _ _).trans
      (hu1f i fun hm => not_mem_workMap le_rfl _ (by omega) (List.mem_of_mem_take hm))
  have hsp : (divModDividend (K + 1) (d + 1)).take K ++
      [(divModDividend (K + 1) (d + 1))[K]'(by omega)] = divModDividend (K + 1) (d + 1) := by
    rw [← List.take_succ_eq_append_getElem (by omega)]
    exact List.take_of_length_le hdvd_len.le
  refine ⟨u3, (hu1.seq ((ExecWithin.const ((fits_one (by omega)).of_le htb)).seq hu3)).mono
      (by simp [dvs, Multiword.Schoolbook.registers]; omega),
    fun i hi => by
      rcases List.mem_append.mp (hsp ▸ hi) with h | h
      · exact bounded_of_regs_map hdvd_map hu1b i h
      · rw [List.mem_singleton.mp h, hdvd_top]
        omega,
    bounded_of_regs_map hdvs_map hmod,
    by rw [value_pad_snoc (k := K) hdvd_len, hdvd_top, value_of_regs_map hdvd_map, hu1v]
       split_ifs with ht
       · simp [ht, K]
       · simp [show topBit = 0 by omega],
    value_of_regs_map hdvs_map, hm3.trans hm1, fun i hi => ?_⟩
  rw [hu3f i (not_mem_workMap le_rfl _ hi), Data.set_regs,
    Function.update_of_ne (Fin.ne_of_val_ne (by
      dsimp [pTop, e, dmEmb, workEmbed, osWorkSize, divModRegs] at hi ⊢; omega)),
    hu1f i fun hm => not_mem_workMap le_rfl _ hi (List.mem_of_mem_take hm)]

private theorem runDivModCode_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (topBit : ℕ) (htb : topBit ≤ 1)
    (x : Data (oversampleRegs d a)) (hmod : Bounded (radix w₂) x (osMod d a))
    (hmpos : 0 < value (radix w₂) x (osMod d a))
    (hsrc : topBit = 0 → Bounded (radix w₂) x (osDraw d a)) :
    let K := oversampleDigits d a
    let dvdVal := if topBit = 1 then radix w₂ ^ K else value (radix w₂) x (osDraw d a)
    let mVal := value (radix w₂) x (osMod d a)
    ∃ y, ExecWithin w₂ (runDivModCode d a topBit) x y (divModSteps (K + 1) (d + 1) + K + d + 2) ∧
      Bounded (radix w₂) y ((divModQuot (K + 1) (d + 1)).map (dmEmb d a)) ∧
      Bounded (radix w₂) y ((divModRem (K + 1) (d + 1)).map (dmEmb d a)) ∧
      value (radix w₂) y ((divModQuot (K + 1) (d + 1)).map (dmEmb d a)) = dvdVal / mVal ∧
      value (radix w₂) y ((divModRem (K + 1) (d + 1)).map (dmEmb d a)) = dvdVal % mVal ∧
      y.mem = x.mem ∧
      ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val → y.regs i = x.regs i := by
  set K := oversampleDigits d a
  let e := dmEmb d a
  obtain ⟨u3, hu3, hdb, hvb, hdv, hvv, hm3, hge3⟩ := runDivMod_prepare hw₂ topBit htb x hmod hsrc
  obtain ⟨z, hz, hzq, hzr, hzvq, hzvr, hzmem, _⟩ := divModCode_exec hw₂ (K + 1) (d + 1) (u3.comap e)
    hdb hvb (hvv ▸ hmpos)
  obtain ⟨hy, hmy, hyin, hyout⟩ := exec_work_sub le_rfl hz
  have hmq : ((divModQuot (K + 1) (d + 1)).map e).map (z.extend e u3).regs =
      (divModQuot (K + 1) (d + 1)).map z.regs := by
    rw [List.map_map]
    exact List.map_congr_left fun k _ => hyin k
  have hmr : ((divModRem (K + 1) (d + 1)).map e).map (z.extend e u3).regs =
      (divModRem (K + 1) (d + 1)).map z.regs := by
    rw [List.map_map]
    exact List.map_congr_left fun k _ => hyin k
  exact ⟨z.extend e u3, (hu3.seq hy).mono (by dsimp [K]; omega),
    bounded_of_regs_map hmq hzq, bounded_of_regs_map hmr hzr,
    (value_of_regs_map hmq).trans (by rw [hzvq, hdv, hvv]),
    (value_of_regs_map hmr).trans (by rw [hzvr, hdv, hvv]),
    hmy.trans (hzmem.trans hm3), fun i hi => (hyout i hi).trans (hge3 i hi)⟩

private theorem oversampleSetupCode_exec {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    ∃ y, ExecWithin w₂ (oversampleSetupCode d a) x y (oversampleSetupSteps d a) ∧
      OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem y ∧
      y.regs (oversampleDone d a) = 0 := by
  let K := oversampleDigits d a
  set b := value (radix w₂) x (oversampleIn d a)
  obtain ⟨u1, hu1, hrp, hz0, hd0, hm1, hf1⟩ := radixPredSetup_exec hw₂ x
  have hmap1 : (oversampleIn d a).map u1.regs = (oversampleIn d a).map x.regs := by
    rw [oversampleIn_eq]
    exact map_regs_bounds (fun _ h => regSlice_bounds h) fun i hlo _ => hf1 i hlo
  obtain ⟨u2, hu2, hmodb, hmodv, hm2, hf2⟩ := computeModCode_exec hw₂ u1
    (bounded_of_regs_map hmap1 hin)
  rw [value_of_regs_map hmap1] at hmodv
  have hnot_mod {p : Fin (oversampleRegs d a)} (hlt : p.val < osWorkSize d a + 3 + d) :
      p ∉ osMod d a := fun hm => by
    have := (regSlice_bounds hm).1
    omega
  obtain ⟨u3, hu3, hqb, _, hqv, _, hm3, hf3⟩ := runDivModCode_exec hw₂ 1 le_rfl u2 hmodb
    (by rw [hmodv]; exact Nat.succ_pos b) (by simp)
  rw [hmodv, ite_eq_left_iff.mpr fun h => (h rfl).elim] at hqv
  obtain ⟨y, hy, hym, hmy, hfy⟩ := copyRegs_exec (w := w₂)
    ((divModQuot (K + 1) (d + 1)).map (dmEmb d a)) (osQMax d a)
    (by simp [Multiword.Schoolbook.registers, K]) (regSlice_nodup _)
    (work_disjoint_slice le_rfl (by omega) _ _).symm u3
  have hall : ExecWithin w₂ (oversampleSetupCode d a) x y (oversampleSetupSteps d a) :=
    (hu1.seq (hu2.seq (hu3.seq hy))).mono (by simp [oversampleSetupSteps]; omega)
  have hpres (i : Fin (oversampleRegs d a)) (hlo : osWorkSize d a ≤ i.val)
      (hhi : i.val < osWorkSize d a + 4 + 2 * d) : y.regs i = u2.regs i :=
    (hfy i fun hm => by have := (regSlice_bounds hm).1; omega).trans (hf3 i hlo)
  have hmap_in : (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs := by
    rw [oversampleIn_eq] at hmap1 ⊢
    exact (map_regs_bounds (fun _ h => regSlice_bounds h) fun i hlo hhi =>
      (hpres i (by omega) (by omega)).trans (hf2 i (by omega) (hnot_mod hhi))).trans hmap1
  have hmap_mod : (osMod d a).map y.regs = (osMod d a).map u2.regs :=
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i hlo hhi => hpres i (by omega) (by omega)
  have hrp_v : (osRadixPred d a).val = osWorkSize d a := rfl
  have hz0_v : (osZero d a).val = osWorkSize d a + 2 := rfl
  have hd0_v : (oversampleDone d a).val = osWorkSize d a + 1 := rfl
  refine ⟨y, hall,
    ⟨hall.bounded hxb, hmy.trans (hm3.trans (hm2.trans hm1)),
      (hpres _ (by omega) (by omega)).trans ((hf2 _ (by omega) (hnot_mod (by omega))).trans hrp),
      (hpres _ (by omega) (by omega)).trans ((hf2 _ (by omega) (hnot_mod (by omega))).trans hz0),
      bounded_of_regs_map hmap_in hin, value_of_regs_map hmap_in,
      bounded_of_regs_map hmap_mod hmodb, (value_of_regs_map hmap_mod).trans hmodv,
      bounded_of_regs_map hym hqb, (value_of_regs_map hym).trans hqv⟩,
    (hpres _ (by omega) (by omega)).trans ((hf2 _ (by omega) (hnot_mod (by omega))).trans hd0)⟩

private theorem compareQuotCode_exec {d a w₂ : ℕ} (x : Data (oversampleRegs d a))
    (hq : Bounded (radix w₂) x (osQuot d a)) (hqm : Bounded (radix w₂) x (osQMax d a)) :
    let K := oversampleDigits d a
    ∃ y, ExecWithin w₂ (compareQuotCode d a) x y (6 * K + 8) ∧ y.regs (oversampleDone d a) ≤ 1 ∧
      (y.regs (oversampleDone d a) = 1 ↔
        value (radix w₂) x (osQuot d a) < value (radix w₂) x (osQMax d a)) ∧
      y.mem = x.mem ∧ ∀ i : Fin (oversampleRegs d a), osWorkSize d a ≤ i.val →
        i ≠ oversampleDone d a → y.regs i = x.regs i := by
  set K := oversampleDigits d a
  let el := ltEmb d a
  have hlinj := workEmbed_injective d a _ (lt_fits_work d a)
  have hltW := lt_fits_work d a
  obtain ⟨u1, hu1, hm1, hmem1, hf1⟩ := copyRegs_exec (w := w₂) (osQuot d a)
    ((cmpLeft (K + 1)).map el)
    (by simp [Multiword.Schoolbook.registers, K])
    ((Multiword.Schoolbook.nodup_registers 0 (K + 1) _).map hlinj)
    (work_disjoint_slice hltW (by omega) _ _) x
  obtain ⟨u2, hu2, hm2, hmem2, hf2⟩ := copyRegs_exec (w := w₂) (osQMax d a)
    ((cmpRight (K + 1)).map el) (by simp [Multiword.Schoolbook.registers, K])
    ((Multiword.Schoolbook.nodup_registers (K + 1) (K + 1) _).map hlinj)
    (work_disjoint_slice hltW (by omega) _ _) u1
  have hl2 : (cmpLeft (K + 1)).map (u2.comap el).regs = (osQuot d a).map x.regs := by
    change (cmpLeft (K + 1)).map (u2.regs ∘ el) = (osQuot d a).map x.regs
    rw [← List.map_map, ← hm1]
    refine List.map_congr_left fun i hi => hf2 i fun hm => ?_
    obtain ⟨j, hj, hje⟩ := List.mem_map.mp hi
    obtain ⟨k, hk, hke⟩ := List.mem_map.mp hm
    have := Multiword.Schoolbook.registers_bounds hj
    have := Multiword.Schoolbook.registers_bounds hk
    have := congrArg Fin.val (hlinj (hje.trans hke.symm))
    omega
  have hr2 : (cmpRight (K + 1)).map (u2.comap el).regs = (osQMax d a).map x.regs := by
    change (cmpRight (K + 1)).map (u2.regs ∘ el) = (osQMax d a).map x.regs
    rw [← List.map_map, hm2]
    exact List.map_congr_left fun i hi => hf1 i (not_mem_workMap hltW _ (by
      have := (regSlice_bounds hi).1; omega))
  obtain ⟨z, hz, hzle, hziff, hzm, _⟩ := ltCode_exec (w := w₂) (K + 1) (u2.comap el)
    (bounded_of_regs_map hl2 hq) (bounded_of_regs_map hr2 hqm)
  obtain ⟨hu3, hmem3, hu3in, hu3out⟩ := exec_work_sub hltW hz
  set y := (z.extend el u2).set (oversampleDone d a) (z.regs (cmpOut (K + 1)))
  have hu4 : ExecWithin (B := .exact) w₂ (.op (.copy (oversampleDone d a) (el (cmpOut (K + 1)))))
      (z.extend el u2) y 1 := by
    have hcopy := ExecWithin.copy (B := .exact) (w := w₂)
      (d := oversampleDone d a) (s := el (cmpOut (K + 1))) (x := z.extend el u2)
    rwa [hu3in (cmpOut (K + 1))] at hcopy
  exact ⟨y, (hu1.seq (hu2.seq (hu3.seq hu4))).mono
      (by simp [Multiword.Schoolbook.registers]; omega),
    by simpa [y] using hzle, by simpa [y, value_of_regs_map hl2, value_of_regs_map hr2] using hziff,
    hmem3.trans (hzm.trans (hmem2.trans hmem1)), fun i hi hne =>
      (Function.update_of_ne hne _ _).trans ((hu3out i hi).trans
        ((hf2 i (not_mem_workMap hltW _ hi)).trans (hf1 i (not_mem_workMap hltW _ hi))))⟩

private theorem oversampleCheckCode_exec {d a w₂ b : ℕ} {baseMem : ℕ → ℕ} (hw₂ : 2 ≤ w₂)
    (hb : b < radix w₂ ^ d) {x : Data (oversampleRegs d a)}
    (hinv : OversampleInv d a w₂ b baseMem x) (hdraw : Bounded (radix w₂) x (osDraw d a)) :
    let xVal := value (radix w₂) x (osDraw d a)
    ∃ y, ExecWithin w₂ (oversampleCheckCode d a) x y
        (divModSteps (oversampleDigits d a + 1) (d + 1) + 8 * oversampleDigits d a + 2 * d + 11) ∧
      OversampleInv d a w₂ b baseMem y ∧ (osDraw d a).map y.regs = (osDraw d a).map x.regs ∧
      Bounded (radix w₂) y (oversampleOut d a) ∧
      value (radix w₂) y (oversampleOut d a) = xVal % (b + 1) ∧
      y.regs (oversampleDone d a) ≤ 1 ∧
      (y.regs (oversampleDone d a) = 1 ↔
        xVal / (b + 1) < radix w₂ ^ oversampleDigits d a / (b + 1)) := by
  set K := oversampleDigits d a
  let e := dmEmb d a
  obtain ⟨u1, hu1, hqb, hrb, hqv, hrv, hm1, hf1⟩ := runDivModCode_exec hw₂ 0 (Nat.zero_le 1) x
    hinv.mod_bounded (by rw [hinv.mod_val]; exact Nat.succ_pos b) fun _ => hdraw
  rw [hinv.mod_val, ite_eq_right_iff.mpr fun h => absurd h Nat.zero_ne_one] at hqv hrv
  have hout_bounds {i : Fin (oversampleRegs d a)} (hi : i ∈ oversampleOut d a) :
      osWorkSize d a + 6 + 5 * d + 9 * a ≤ i.val ∧
        i.val < osWorkSize d a + 6 + 5 * d + 9 * a + d := by
    rw [oversampleOut_eq] at hi
    exact regSlice_bounds hi
  obtain ⟨u2, hu2, hm2, hmem2, hf2⟩ := copyRegs_exec (w := w₂)
    (((divModRem (K + 1) (d + 1)).map e).take d) (oversampleOut d a)
    (by simp [Multiword.Schoolbook.registers])
    (oversampleOut_eq d a ▸ regSlice_nodup _)
    (fun i h1 h2 => not_mem_workMap le_rfl _ (by have := (hout_bounds h1).1; omega)
      (List.mem_of_mem_take h2)) u1
  obtain ⟨u3, hu3, hm3, hmem3, hf3⟩ := copyRegs_exec (w := w₂)
    ((divModQuot (K + 1) (d + 1)).map e) (osQuot d a)
    (by simp [Multiword.Schoolbook.registers, K]) (regSlice_nodup _)
    (work_disjoint_slice le_rfl (by omega) _ _).symm u2
  have hq_u2 : ((divModQuot (K + 1) (d + 1)).map e).map u2.regs =
      ((divModQuot (K + 1) (d + 1)).map e).map u1.regs :=
    List.map_congr_left fun i hi => hf2 i fun hm =>
      not_mem_workMap le_rfl _ (by have := (hout_bounds hm).1; omega) hi
  have hq3 : (osQuot d a).map u3.regs = ((divModQuot (K + 1) (d + 1)).map e).map u1.regs :=
    hm3.trans hq_u2
  have hpre3 (i : Fin (oversampleRegs d a)) (hlo : osWorkSize d a ≤ i.val)
      (hhi : i.val < osWorkSize d a + 5 + 4 * d + 6 * a) : u3.regs i = x.regs i :=
    (hf3 i fun hm => by have := (regSlice_bounds hm).1; omega).trans
      ((hf2 i fun hm => by have := (hout_bounds hm).1; omega).trans (hf1 i hlo))
  have hqm3 : (osQMax d a).map u3.regs = (osQMax d a).map x.regs :=
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i h1 h2 =>
      hpre3 i (by omega) (by dsimp [K, oversampleDigits] at h2; omega)
  obtain ⟨y, hy, hyle, hyiff, hmemy, hfy⟩ := compareQuotCode_exec u3
    (bounded_of_regs_map hq3 hqb) (bounded_of_regs_map hqm3 hinv.qMax_bounded)
  have hdone_v : (oversampleDone d a).val = osWorkSize d a + 1 := rfl
  have hlen_out : (oversampleOut d a).length = d := by simp [oversampleOut]
  have hlen_quot : (osQuot d a).length = K + 1 := by simp [osQuot, K]
  have hall : ExecWithin w₂ (oversampleCheckCode d a) x y
      (divModSteps (K + 1) (d + 1) + 8 * K + 2 * d + 11) := by
    have hstep := hu1.seq (hu2.seq (hu3.seq hy))
    rw [hlen_out, hlen_quot] at hstep
    exact hstep.mono (by dsimp only [K]; omega)
  have hout_map : (oversampleOut d a).map y.regs =
      (((divModRem (K + 1) (d + 1)).map e).take d).map u1.regs :=
    (map_regs_bounds (fun _ h => hout_bounds h) fun i h1 _ =>
      (hfy i (by omega) (Fin.ne_of_val_ne (by omega))).trans (hf3 i fun hm => by
        have := (regSlice_bounds hm).2
        dsimp [K, oversampleDigits] at this
        omega)).trans hm2
  have hrem_len : ((divModRem (K + 1) (d + 1)).map e).length = d + 1 := by
    simp [divModRem, Multiword.Schoolbook.registers]
  have hsp := value_pad_snoc (β := radix w₂) (x := u1) (ds := (divModRem (K + 1) (d + 1)).map e)
    (k := d) hrem_len
  have hrem_top : u1.regs (((divModRem (K + 1) (d + 1)).map e)[d]'(by omega)) = 0 := by
    have hlt : value (radix w₂) x (osDraw d a) % (b + 1) < radix w₂ ^ d :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos b)) (Nat.succ_le_of_lt hb)
    by_contra hne
    have hge := Nat.le_mul_of_pos_right (radix w₂ ^ d) (Nat.pos_of_ne_zero hne)
    change value (radix w₂) u1 ((divModRem (K + 1) (d + 1)).map e) =
      value (radix w₂) x (osDraw d a) % (b + 1) at hrv
    omega
  rw [hrem_top, mul_zero, add_zero] at hsp
  refine ⟨y, hall, oversampleInv_of_eq hinv (hall.bounded hinv.bounded)
      (hmemy.trans (hmem3.trans (hmem2.trans hm1)))
      (fun i h1 h2 hne => (hfy i h1 hne).trans (hpre3 i h1 (by omega))),
    map_regs_bounds (fun _ h => regSlice_bounds h) fun i h1 h2 =>
      (hfy i (by omega) (Fin.ne_of_val_ne (by omega))).trans
        (hpre3 i (by omega) (by dsimp [oversampleDigits] at h2; omega)),
    bounded_of_regs_map hout_map (fun i hi => hrb i (List.mem_of_mem_take hi)),
    (value_of_regs_map hout_map).trans (hsp.symm.trans hrv), hyle,
    by rwa [value_of_regs_map hq3, value_of_regs_map hqm3, hqv, hinv.qMax_val] at hyiff⟩

/-! ## Section 4: Uniform multi-digit draw and single-trial specification -/

private def consDigitEquiv (β n : ℕ) : Fin β × Fin (β ^ n) ≃ Fin (β ^ (n + 1)) :=
  ((Equiv.prodComm (Fin β) (Fin (β ^ n))).trans finProdFinEquiv).trans
    (finCongr (pow_succ β n).symm)

@[simp] private theorem consDigitEquiv_val (β n : ℕ) (p : Fin β × Fin (β ^ n)) :
    (consDigitEquiv β n p).val = p.1.val + β * p.2.val := by
  simp [consDigitEquiv]

private theorem bind_uniform_consDigit (β n : ℕ) (hβ : 0 < β) :
    have : NeZero β := ⟨hβ.ne'⟩
    have : NeZero (β ^ n) := ⟨(pow_pos hβ n).ne'⟩
    have : NeZero (β ^ (n + 1)) := ⟨(pow_pos hβ (n + 1)).ne'⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin β)).bind (fun k =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ n))).map
        fun tail => consDigitEquiv β n (k, tail)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ (n + 1))) := by
  have : NeZero β := ⟨hβ.ne'⟩
  have : NeZero (β ^ n) := ⟨(pow_pos hβ n).ne'⟩
  have : NeZero (β ^ (n + 1)) := ⟨(pow_pos hβ (n + 1)).ne'⟩
  ext u
  rw [PMF.bind_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  let p := (consDigitEquiv β n).symm u
  rw [Finset.sum_eq_single p.1]
  · rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single p.2]
    · have hpu : consDigitEquiv β n (p.1, p.2) = u := (consDigitEquiv β n).apply_symm_apply u
      simp only [hpu, ↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply, pow_succ',
        Fintype.card_fin, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hβ.ne'))
          (Or.inl (ENNReal.natCast_ne_top _))]
    · intro b _ hb
      have hne : u ≠ consDigitEquiv β n (p.1, b) := fun h => hb (congrArg Prod.snd
        ((consDigitEquiv β n).injective
          (h.symm.trans ((consDigitEquiv β n).apply_symm_apply u).symm)))
      simp only [hne, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    suffices ((Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ n))).map
        (fun tail => consDigitEquiv β n (a, tail)) u) = 0 by simp [this]
    rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨b, -, hab⟩
    exact ha (congrArg Prod.fst ((consDigitEquiv β n).injective (hab.trans (by simp [p]))))
  · intro h
    exact absurd (Finset.mem_univ _) h

private def sampleDigitsObs {n : ℕ} (β : ℕ) (hβ : 0 < β) (ds : List (Fin n)) (y : Data n) :
    Fin (β ^ ds.length) :=
  ⟨value β y ds % β ^ ds.length, Nat.mod_lt _ (pow_pos hβ _)⟩

private theorem sampleDigitsCode_spec {n w L : ℕ} (hw : 2 ≤ w) (boundReg : Fin n)
    (ds : List (Fin n)) (hnd : ds.Nodup) (hbnot : boundReg ∉ ds) {x : Data n}
    (hbr : x.regs boundReg = radix w - 1) :
    let β := radix w
    have hβ : 0 < β := Nat.two_pow_pos _
    have : NeZero (β ^ ds.length) := ⟨(pow_pos hβ _).ne'⟩
    ∃ m, ExecRandBounded (B := .exact) w L (sampleDigitsCode boundReg ds) x m ∧
      m.IsQueryBounded ds.length ∧
      (∀ z ∈ m.support, z.2 = ds.length ∧ Bounded β z.1 ds ∧ z.1.mem = x.mem ∧
        ∀ i ∉ ds, z.1.regs i = x.regs i) ∧
      (Prod.fst <$> m).eval.map (sampleDigitsObs β hβ ds) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ ds.length)) := by
  set β := radix w
  have hβ : 0 < β := Nat.two_pow_pos _
  have : NeZero β := ⟨hβ.ne'⟩
  have hfit : Fits w (radix w - 1) := (radix_fits hw).of_le (Nat.sub_le _ _)
  induction ds generalizing x with
  | nil =>
    refine ⟨pure (x, 0), ExecRandBounded.skip, .pure _ 0, fun z hz => ?_, ?_⟩
    · supp_cases hz
      exact ⟨rfl, by simp [Bounded], rfl, fun _ _ => rfl⟩
    · ext u
      rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
        ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, tsum_eq_single x]
      · have hu0 : u.val = 0 := Nat.lt_one_iff.mp u.isLt
        have heq : u = sampleDigitsObs (radix w) (Nat.two_pow_pos _) [] x :=
          Fin.ext (by simp [sampleDigitsObs, hu0])
        simp only [heq, ↓reduceIte, PMF.pure_apply_self, List.length_nil, pow_zero, Nat.cast_one,
          inv_one]
      · intro y hy
        simp only [PMF.pure_apply, hy, ↓reduceIte, ite_self]
  | cons r rs ih =>
    obtain ⟨hrnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne : r ≠ boundReg := fun h => hbnot (h ▸ List.mem_cons_self)
    classical
    choose! mTail hmTail hqTail hsupTail hlawTail using fun k : Fin β =>
      ih hnd' (List.not_mem_of_not_mem_cons hbnot) (x := x.set r k.val) (by simp [hne.symm, hbr])
    let m₂ : Data n → ProbComp (Data n × ℕ) := fun d =>
      if h : d.regs r < β then mTail ⟨d.regs r, h⟩ else pure (d, 0)
    have hstep1 := ExecRandBounded.rand (B := .exact) (w := w) (L := L) (dst := r) (x := x)
      (hbr ▸ hfit)
    have hbr' : x.regs boundReg + 1 = β := by
      rw [hbr]
      exact Nat.sub_add_cancel hβ
    have hm₂_set (k : Fin (x.regs boundReg + 1)) :
        m₂ (x.set r k.val) = mTail ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hbr'⟩ := by
      have hlt : k.val < β := Nat.lt_of_lt_of_eq k.isLt hbr'
      simp [m₂, hlt]
    refine ⟨_, ExecRandBounded.seq hstep1 (m₂ := m₂) fun z hz => ?_, ?_, fun z hz => ?_, ?_⟩
    · supp_cases hz with ⟨k, rfl⟩
      rw [hm₂_set k]
      exact hmTail ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hbr'⟩
    · have hq1 : (ProbComp.unifFin (x.regs boundReg) >>=
          fun k => pure (x.set r k.val, 1)).IsQueryBounded 1 :=
        (OracleComp.IsCostBounded.bind_on_support
          (ProbComp.isQueryBounded_unifFin (x.regs boundReg))
          (m := 0) fun _ _ => .pure _ 0).mono (Nat.le_refl _)
      refine (OracleComp.IsCostBounded.bind_on_support hq1 (m := rs.length) fun z₁ hz₁ => ?_).mono
        (by rw [List.length_cons, Nat.add_comm])
      supp_cases hz₁ with ⟨k, rfl⟩
      rw [hm₂_set k]
      exact (OracleComp.IsCostBounded.bind_on_support
        (hqTail ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hbr'⟩)
        (m := 0) fun _ _ => .pure _ 0).mono (Nat.le_refl _)
    · supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      obtain ⟨k, rfl⟩ := hz₁
      have hlt : k.val < β := hbr' ▸ k.isLt
      rw [hm₂_set k] at hz₂
      obtain ⟨h2len, h2b, h2m, h2f⟩ := hsupTail ⟨k.val, hlt⟩ z₂ hz₂
      refine ⟨by simp [h2len, Nat.add_comm], fun i hi => ?_, h2m, fun i hi => ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · rw [h2f i hrnot]
          simpa using hlt
        · exact h2b i hi
      · rw [h2f i (List.not_mem_of_not_mem_cons hi)]
        simp [List.ne_of_not_mem_cons hi]
    · simp only [map_bind, map_pure, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_unifFin, PMF.map_bind, PMF.pure_map]
      have hbc := bind_uniform_consDigit β rs.length hβ
      change ((Cslib.Probability.PMF.uniformOfFintype (Fin (x.regs boundReg + 1))).bind _) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ (rs.length + 1)))
      rw [← hbc, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv (finCongr hbr'), PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun k => ?_)
      have hlt : k.val < β := hbr' ▸ k.isLt
      have hleft : (mTail ⟨k.val, hlt⟩).eval.bind
            (fun a => PMF.pure (sampleDigitsObs β hβ (r :: rs) a.1)) =
          (Prod.fst <$> mTail ⟨k.val, hlt⟩).eval.map (sampleDigitsObs β hβ (r :: rs)) := by
        rw [ProbComp.eval_map, PMF.map_comp]
        rfl
      rw [hm₂_set k, hleft, Function.comp_apply, ← hlawTail ⟨k.val, hlt⟩, PMF.map_comp]
      refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
      rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
      obtain ⟨z₂, hz₂, rfl⟩ := hy
      obtain ⟨_, h2b, _, h2f⟩ := hsupTail ⟨k.val, hlt⟩ z₂ hz₂
      have hyr : z₂.1.regs r = k.val := (h2f r hrnot).trans (by simp)
      have hlt_tail : value β z₂.1 rs < β ^ rs.length := by
        simpa [value] using Nat.ofDigits_lt_base_pow_length_of_pos hβ (rs.map z₂.1.regs)
          (List.forall_mem_map.mpr h2b)
      have hlt_all : k.val + β * value β z₂.1 rs < β ^ (rs.length + 1) := by
        rw [pow_succ']
        nlinarith
      ext
      dsimp only [sampleDigitsObs, Function.comp_apply]
      rw [consDigitEquiv_val, finCongr_apply, Fin.val_cast, value_cons, hyr, List.length_cons]
      have hmt := Nat.mod_eq_of_lt hlt_tail
      have hma := Nat.mod_eq_of_lt hlt_all
      dsimp only [β] at hmt hma ⊢
      rw [hmt, hma]

private def drawObs (d a w₂ : ℕ) (y : Data (oversampleRegs d a)) :
    Fin (radix w₂ ^ oversampleDigits d a) :=
  ⟨value (radix w₂) y (osDraw d a) % radix w₂ ^ oversampleDigits d a,
    Nat.mod_lt _ (pow_pos (Nat.two_pow_pos _) _)⟩

private theorem oversampleInv_after_draw {d a w₂ b : ℕ} {baseMem : ℕ → ℕ}
    {z u : Data (oversampleRegs d a)} (hinv : OversampleInv d a w₂ b baseMem z) (hub : u.Bounded w₂)
    (hm : u.mem = z.mem) (hfr : ∀ i ∉ osDraw d a, u.regs i = z.regs i) :
    OversampleInv d a w₂ b baseMem u :=
  oversampleInv_of_eq hinv hub hm fun i _ hhi _ =>
    hfr i fun hmem => by have := (regSlice_bounds hmem).1; omega

private theorem oversampleTrialCode_spec {d a w₂ b L : ℕ} {baseMem : ℕ → ℕ} (hw₂ : 2 ≤ w₂)
    (hb : b < radix w₂ ^ d) {z : Data (oversampleRegs d a)}
    (hinv : OversampleInv d a w₂ b baseMem z) :
    have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
    ∃ m, ExecRandBounded w₂ L (oversampleTrialCode d a) z m ∧
      m.IsQueryBounded (oversampleDigits d a) ∧
      (∀ u ∈ m.support, u.2 ≤ oversampleTrialSteps d a ∧
        OversampleInv d a w₂ b baseMem u.1 ∧
        Bounded (radix w₂) u.1 (osDraw d a) ∧
        Bounded (radix w₂) u.1 (oversampleOut d a) ∧
        value (radix w₂) u.1 (oversampleOut d a) = (drawObs d a w₂ u.1).val % (b + 1) ∧
        u.1.regs (oversampleDone d a) ≤ 1 ∧
        (u.1.regs (oversampleDone d a) = 1 ↔
          drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1))) ∧
      (Prod.fst <$> m).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a)) := by
  set β := radix w₂
  set K := oversampleDigits d a
  have hβ : 0 < β := Nat.two_pow_pos _
  have : NeZero (β ^ K) := ⟨(pow_pos hβ K).ne'⟩
  have hlen : (osDraw d a).length = K := by simp [K]
  have hnot_rp : osRadixPred d a ∉ osDraw d a := fun hm => by
    have := (regSlice_bounds hm).1
    dsimp [osRadixPred, osWorkSize] at this
    omega
  obtain ⟨m1, hm1, hq1, hsup1, hlaw1⟩ := sampleDigitsCode_spec (L := L) hw₂ (osRadixPred d a)
    (osDraw d a) (regSlice_nodup _) hnot_rp hinv.radixPred_eq
  have hkeep (u) (hu : u ∈ m1.support) : OversampleInv d a w₂ b baseMem u.1 ∧
      Bounded β u.1 (osDraw d a) :=
    let ⟨_, hdb, hmem, hfr⟩ := hsup1 u hu
    ⟨oversampleInv_after_draw hinv (hm1.toExecRand.bounded hinv.bounded hu) hmem hfr, hdb⟩
  classical
  have hchk (d0 : Data (oversampleRegs d a))
      (h : OversampleInv d a w₂ b baseMem d0 ∧ Bounded β d0 (osDraw d a)) :=
    oversampleCheckCode_exec hw₂ hb h.1 h.2
  let m₂ (d0 : Data (oversampleRegs d a)) : ProbComp (Data (oversampleRegs d a) × ℕ) :=
    if h : OversampleInv d a w₂ b baseMem d0 ∧ Bounded β d0 (osDraw d a) then
      pure ((hchk d0 h).choose, (hchk d0 h).choose_spec.1.choose)
    else pure (d0, 0)
  have hm₂_eq (d0) (h0 : OversampleInv d a w₂ b baseMem d0 ∧ Bounded β d0 (osDraw d a)) :
      m₂ d0 = pure ((hchk d0 h0).choose, (hchk d0 h0).choose_spec.1.choose) := by
    dsimp only [m₂]
    split_ifs
    rfl
  refine ⟨do let z₁ ← m1; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2),
    ExecRandBounded.seq hm1 fun u hu => ?_, ?_, fun u hu => ?_, ?_⟩
  · have hk := hkeep u hu
    rw [hm₂_eq u.1 hk]
    exact ExecRandBounded.of_execBoundedExact
      (.of_exec_regOnly (oversampleCheckCode_isRegOnly d a)
        (hchk u.1 hk).choose_spec.1.choose_spec.2)
  · have hq2 : (do let z₁ ← m1; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2)).IsQueryBounded
        (osDraw d a).length :=
      (OracleComp.IsCostBounded.bind_on_support hq1 (m := 0) fun u hu => by
        rw [hm₂_eq u.1 (hkeep u hu), pure_bind]
        exact .pure _ 0).mono (by omega)
    exact (congrArg _ hlen).mp hq2
  · supp_cases hu with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hk := hkeep z₁ hz₁
    rw [hm₂_eq z₁.1 hk] at hz₂
    supp_cases hz₂
    obtain ⟨hinv', hdmap, hob, hov, hdle, hdiff⟩ := (hchk z₁.1 hk).choose_spec.2
    have hlt : value β z₁.1 (osDraw d a) < β ^ K := by
      have h := Nat.ofDigits_lt_base_pow_length_of_pos hβ ((osDraw d a).map z₁.1.regs)
        (List.forall_mem_map.mpr hk.2)
      simpa [value, hlen] using h
    have hov_eq : (drawObs d a w₂ (hchk z₁.1 hk).choose).val = value β z₁.1 (osDraw d a) := by
      dsimp only [drawObs]
      rw [value_of_regs_map hdmap, Nat.mod_eq_of_lt hlt]
    exact ⟨by have := (hsup1 z₁ hz₁).1
              have := (hchk z₁.1 hk).choose_spec.1.choose_spec.1
              dsimp [oversampleTrialSteps]
              omega,
      hinv', bounded_of_regs_map hdmap hk.2, hob, by rw [hov_eq]; exact hov, hdle,
      by
        dsimp only [acceptSet]
        rw [Finset.mem_filter, hov_eq]
        exact hdiff.trans ⟨fun h => ⟨Finset.mem_univ _, h⟩, And.right⟩⟩
  · have : NeZero (β ^ (osDraw d a).length) := ⟨(pow_pos hβ _).ne'⟩
    have heq : drawObs d a w₂ =
        (finCongr (congrArg (β ^ ·) hlen)) ∘ sampleDigitsObs β hβ (osDraw d a) := by
      ext y
      simp [drawObs, sampleDigitsObs, β, K]
    rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (finCongr (congrArg (β ^ ·) hlen)),
      ← hlaw1, PMF.map_comp, ← heq]
    simp only [map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, ProbComp.eval_map, PMF.map_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z₁ hz₁ => ?_
    rw [ProbComp.support_eval] at hz₁
    have hk := hkeep z₁ hz₁
    rw [hm₂_eq z₁.1 hk, ProbComp.eval_pure, PMF.pure_bind]
    refine congrArg PMF.pure (Fin.ext ?_)
    have hm := value_of_regs_map (β := radix w₂) (hchk z₁.1 hk).choose_spec.2.2.1
    dsimp only [Function.comp_apply, drawObs]
    rw [hm]

/-! ## Section 5: One-attempt, dyadic worst-case, and full Las Vegas specifications -/

/-- Postcondition satisfied on every output state in the support of `oversampleCode d a`. -/
@[expose] def OversamplePost (d a w₂ : ℕ) (x y : Data (oversampleRegs d a)) : Prop :=
  y.Bounded w₂ ∧ y.mem = x.mem ∧
  (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs ∧
  Bounded (radix w₂) y (oversampleOut d a) ∧
  value (radix w₂) y (oversampleOut d a) ≤ value (radix w₂) x (oversampleIn d a)

/-- Output residue observation mapping `oversampleOut d a` into `Fin (b + 1)`. -/
@[expose] def oversampleOutFin (d a w₂ b : ℕ) (y : Data (oversampleRegs d a)) : Fin (b + 1) :=
  ⟨value (radix w₂) y (oversampleOut d a) % (b + 1), Nat.mod_lt _ (Nat.succ_pos b)⟩

private theorem trial_accepted_measure {d a w₂ b : ℕ}
    {mt : ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hsup : ∀ u ∈ mt.support,
      value (radix w₂) u.1 (oversampleOut d a) = (drawObs d a w₂ u.1).val % (b + 1) ∧
      (u.1.regs (oversampleDone d a) = 1 ↔
        drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1)))
    (hlaw : have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
      (Prod.fst <$> mt).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a)))
    (r : Fin (b + 1)) :
    (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} =
      ((radix w₂ ^ oversampleDigits d a / (b + 1) : ℕ) : ℝ≥0∞) /
        ((radix w₂ ^ oversampleDigits d a : ℕ) : ℝ≥0∞) := by
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have hset : (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} =
      ((Prod.fst <$> mt).eval.map (drawObs d a w₂)).toOuterMeasure
        ((acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).filter fun t =>
          t.val % (b + 1) = r.val) := by
    rw [PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨hov, hiff⟩ := hsup u hu
    simp [hov, hiff]
  rw [hset, hlaw, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin,
    div_eq_mul_inv]
  have hfc := acceptSet_fiber_card (β := radix w₂) (K := oversampleDigits d a) (m := b + 1)
    (Nat.succ_pos b) r
  have hcard_eq : (Finset.univ.filter fun x : Fin (radix w₂ ^ oversampleDigits d a) =>
      x ∈ ((acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).filter fun t =>
        t.val % (b + 1) = r.val)).card = radix w₂ ^ oversampleDigits d a / (b + 1) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hfc
  exact congrArg (fun c : ℕ => (c : ℝ≥0∞) * ((radix w₂ ^ oversampleDigits d a : ℕ) : ℝ≥0∞)⁻¹)
    hcard_eq

/-- One-attempt specification of `oversampleSingleAttemptCode d a` at any memory bound `L`: uses at
most `oversampleSetupSteps d a + oversampleTrialSteps d a` steps and `d + 3 * a` `rand` calls,
preserves memory and input digits, fails with exact probability
`oversampleRejectProb (radix w₂) (d + 3 * a) (b + 1)`, and assigns every accepted residue
`r : Fin (b + 1)` the identical probability `(β ^ K / (b + 1)) / β ^ K`. -/
theorem oversampleSingleAttemptCode_spec {d a w₂ L : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    ∃ m, ExecRandBounded w₂ L (oversampleSingleAttemptCode d a) x m ∧
      m.IsQueryBounded K ∧
      (∀ u ∈ m.support, u.2 ≤ oversampleSetupSteps d a + oversampleTrialSteps d a ∧
        u.1.Bounded w₂ ∧ u.1.mem = x.mem ∧
        (oversampleIn d a).map u.1.regs = (oversampleIn d a).map x.regs ∧
        Bounded β u.1 (oversampleOut d a) ∧ u.1.regs (oversampleDone d a) ≤ 1) ∧
      (Prod.fst <$> m).eval.toOuterMeasure {y | y.regs (oversampleDone d a) = 0} =
        oversampleRejectProb β K (b + 1) ∧
      ∀ r : Fin (b + 1),
        (Prod.fst <$> m).eval.toOuterMeasure
            {y | y.regs (oversampleDone d a) = 1 ∧ value β y (oversampleOut d a) = r.val} =
          ((β ^ K / (b + 1) : ℕ) : ℝ≥0∞) / ((β ^ K : ℕ) : ℝ≥0∞) := by
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have : NeZero (β ^ K) := ⟨(pow_pos (Nat.two_pow_pos _) K).ne'⟩
  obtain ⟨z, ⟨ns, hns, hxs⟩, hinv, _⟩ := oversampleSetupCode_exec (a := a) hw₂ hxb hin
  obtain ⟨mt, hmt, hqt, hsupt, hlawt⟩ := oversampleTrialCode_spec (L := L) hw₂
    (value_oversampleIn_lt hin) hinv
  have hfsteq : (Prod.fst <$> ((fun u => (u.1, ns + u.2)) <$> mt)).eval = (Prod.fst <$> mt).eval :=
    by simp [Functor.map_map]
  have hcard_rej : (Finset.univ.filter fun t : Fin (β ^ K) => t ∉ acceptSet β K (b + 1)).card =
      β ^ K % (b + 1) := by
    have heq : Finset.univ.filter (fun t : Fin (β ^ K) => t ∉ acceptSet β K (b + 1)) =
        Finset.univ \ acceptSet β K (b + 1) := by ext t; simp
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      acceptSet_card (Nat.succ_pos b)]
    have hdm : β ^ K / (b + 1) * (b + 1) + β ^ K % (b + 1) = β ^ K := by
      rw [mul_comm]
      exact Nat.div_add_mod (β ^ K) (b + 1)
    exact Nat.sub_eq_of_eq_add' hdm.symm
  refine ⟨_, ExecRandBounded.seq_of_exec_regOnly (oversampleSetupCode_isRegOnly d a) hxs hmt,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hqt, fun u hu => ?_, ?_, fun r => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
    obtain ⟨hvt, hvinv, _, hvob, _, hvdle, _⟩ := hsupt v hv
    exact ⟨Nat.add_le_add hns hvt, hvinv.bounded, hvinv.mem_eq,
      in_map_eq_of_val hw₂ hin hvinv.in_bounded hvinv.in_val, hvob, hvdle⟩
  · rw [hfsteq]
    have hset : (Prod.fst <$> mt).eval.toOuterMeasure {y | y.regs (oversampleDone d a) = 0} =
        ((Prod.fst <$> mt).eval.map (drawObs d a w₂)).toOuterMeasure
          {t | t ∉ acceptSet β K (b + 1)} := by
      rw [PMF.toOuterMeasure_map_apply]
      refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
      rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨_, _, _, _, _, hle, hiff⟩ := hsupt v hv
      have hiff' : v.1.regs (oversampleDone d a) = 1 ↔ drawObs d a w₂ v.1 ∈ acceptSet β K (b + 1) :=
        hiff
      change v.1.regs (oversampleDone d a) = 0 ↔ drawObs d a w₂ v.1 ∉ acceptSet β K (b + 1)
      rw [← hiff']
      omega
    rw [hset, hlawt, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin]
    have hcard_eq : (Finset.univ.filter fun t : Fin (β ^ K) =>
        t ∈ {s : Fin (β ^ K) | s ∉ acceptSet β K (b + 1)}).card = β ^ K % (b + 1) := by
      convert hcard_rej using 1
    rw [oversampleRejectProb, div_eq_mul_inv]
    exact congrArg (fun c : ℕ => (c : ℝ≥0∞) * ((β ^ K : ℕ) : ℝ≥0∞)⁻¹) hcard_eq
  · exact hfsteq ▸ trial_accepted_measure
      (fun u hu => let ⟨_, _, _, _, h1, _, h2⟩ := hsupt u hu; ⟨h1, h2⟩) hlawt r

/-- Zero-retry worst-case theorem: whenever `b + 1 = 2 ^ t` (with `b < radix w₂ ^ d`),
`oversampleCode d a` finishes on the very first attempt within `oversampleFirstTrySteps d a` steps
and `d + 3 * a` `rand` calls at any memory bound `L`, yielding the exact uniform distribution on
`Fin (b + 1)`. -/
theorem oversampleCode_execRandBounded_two_pow {d a w₂ t L : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    (hpow : value (radix w₂) x (oversampleIn d a) + 1 = 2 ^ t) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ m, ExecRandBounded w₂ L (oversampleCode d a) x m ∧
      m.IsQueryBounded (oversampleDigits d a) ∧
      (∀ u ∈ m.support, u.2 ≤ oversampleFirstTrySteps d a ∧ OversamplePost d a w₂ x u.1) ∧
      (Prod.fst <$> m).eval.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval := by
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have hβ : 0 < β := Nat.two_pow_pos _
  have hb := value_oversampleIn_lt hin
  have hle : b + 1 ≤ β ^ K :=
    (Nat.succ_le_of_lt hb).trans (Nat.pow_le_pow_right hβ (Nat.le_add_right d _))
  have hmod0 : β ^ K % (b + 1) = 0 :=
    radix_oversample_mod_eq_zero_of_two_pow hpow (hpow ▸ hle)
  have hall_acc (v : Fin (β ^ K)) : v ∈ acceptSet β K (b + 1) := by
    simp only [acceptSet, Finset.mem_univ, Finset.mem_filter, true_and]
    refine (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mpr ?_
    have hdm := Nat.div_add_mod (β ^ K) (b + 1)
    rw [hmod0, add_zero, mul_comm] at hdm
    exact hdm.symm ▸ v.isLt
  obtain ⟨z, ⟨ns, hns, hxs⟩, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hxb hin
  obtain ⟨mt, hmt, hqt, hsupt, hlawt⟩ := oversampleTrialCode_spec (L := L) hw₂ hb hinv
  have hloop := ExecRandBounded.loop_iter (cond := .eq (oversampleDone d a) (osZero d a))
    (by simp [Cond.Holds, hdone0, hinv.zero_eq]) hmt
    (m₂ := fun u => pure (u, 2)) fun u hu => by
      obtain ⟨_, huinv, _, _, _, _, hiff⟩ := hsupt u hu
      exact ExecRandBounded.loop_exit (by
        have h1 : u.1.regs (oversampleDone d a) = 1 := hiff.mpr (hall_acc _)
        simp [Cond.Holds, h1, huinv.zero_eq])
  have hE : (acceptSet β K (b + 1)).Nonempty := ⟨⟨0, pow_pos hβ K⟩, hall_acc _⟩
  let mLoop : ProbComp (Data (oversampleRegs d a) × ℕ) := do
    let z₁ ← mt
    let z₂ ← pure (z₁.1, 2)
    pure (z₂.1, z₁.2 + (z₂.2 + 2))
  have hqLoop : mLoop.IsQueryBounded K := by
    refine (OracleComp.IsCostBounded.bind_on_support hqt (m := 0) fun _ _ => .pure _ 0).mono
      (by omega)
  refine ⟨(fun u => (u.1, ns + u.2)) <$> mLoop,
    ExecRandBounded.seq_of_exec_regOnly (oversampleSetupCode_isRegOnly d a) hxs
      (by simpa only [mLoop, pure_bind, Nat.add_assoc] using hloop),
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hqLoop, fun u hu => ?_, ?_⟩
  · supp_cases hu with ⟨w0, hw0, rfl⟩
    supp_cases hw0 [mLoop] with ⟨v, hv, rfl⟩
    obtain ⟨hvt, hvinv, _, hvob, hvov, _, _⟩ := hsupt v hv
    exact ⟨by dsimp [oversampleFirstTrySteps]; omega, hvinv.bounded, hvinv.mem_eq,
      in_map_eq_of_val hw₂ hin hvinv.in_bounded hvinv.in_val, hvob,
      Nat.le_of_lt_succ (hvov ▸ Nat.mod_lt _ (Nat.succ_pos b))⟩
  · have : NeZero (b + 1) := ⟨Nat.succ_ne_zero b⟩
    have : NeZero (β ^ K) := ⟨(pow_pos hβ K).ne'⟩
    have huniv : acceptSet β K (b + 1) = Finset.univ := Finset.eq_univ_of_forall hall_acc
    have hunif := uniform_acceptSet_mod (Nat.succ_pos b) hle hE
    have huf : Cslib.Probability.PMF.uniformOfFinset (acceptSet β K (b + 1)) hE =
        Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ K)) := by
      ext y
      simp [Cslib.Probability.PMF.uniformOfFinset_apply,
        Cslib.Probability.PMF.uniformOfFintype_apply, huniv]
    rw [huf] at hunif
    rw [ProbComp.eval_unifFin, ← hunif, ← hlawt, PMF.map_comp]
    have hred : (Prod.fst <$> (fun u => (u.1, ns + u.2)) <$> mLoop).eval = (Prod.fst <$> mt).eval :=
      by simp [mLoop]
    rw [hred]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    ext
    dsimp only [oversampleOutFin, Function.comp_apply]
    rw [(hsupt v hv).2.2.2.2.1, Nat.mod_mod]

private theorem loop_data_setup {d a w₂ : ℕ} {x : Data (oversampleRegs d a)}
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    b < β ^ d ∧ b + 1 ≤ β ^ K ∧ (acceptSet β K (b + 1)).Nonempty := by
  have hβ : 0 < radix w₂ := Nat.two_pow_pos _
  have hb := value_oversampleIn_lt hin
  have hle : value (radix w₂) x (oversampleIn d a) + 1 ≤ radix w₂ ^ oversampleDigits d a :=
    (Nat.succ_le_of_lt hb).trans (Nat.pow_le_pow_right hβ (Nat.le_add_right d _))
  exact ⟨hb, hle, ⟨⟨0, pow_pos hβ _⟩, by simp [acceptSet, Nat.div_pos hle (Nat.succ_pos _)]⟩⟩

private theorem expectedSteps_le (d a : ℕ) :
    (oversampleSetupSteps d a : ℝ≥0∞) +
      ((oversampleTrialSteps d a + 2 : ℝ≥0∞) / (3 / 4) + 2) ≤ oversampleExpectedSteps d a := by
  let t : ℝ≥0∞ := (oversampleTrialSteps d a : ℝ≥0∞) + 2
  have h34 : (1 : ℝ≥0∞) ≤ 2 * ((3 : ℝ≥0∞) / 4) := by
    rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  have hdiv : t / ((3 : ℝ≥0∞) / 4) ≤ 2 * t := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    calc t = t * 1 := (mul_one t).symm
      _ ≤ t * (2 * ((3 : ℝ≥0∞) / 4)) := mul_le_mul_right h34 t
      _ = 2 * t * ((3 : ℝ≥0∞) / 4) := by ring
  let s : ℝ≥0∞ := (oversampleSetupSteps d a : ℝ≥0∞)
  have hgoal : (oversampleExpectedSteps d a : ℝ≥0∞) = s + (2 * t + 2) := by
    change ((oversampleSetupSteps d a + 2 * (oversampleTrialSteps d a + 2) + 2 : ℕ) : ℝ≥0∞) = _
    simp only [s, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc]
  change s + (t / ((3 : ℝ≥0∞) / 4) + 2) ≤ _
  rw [hgoal]
  gcongr

private theorem oversampleTrial_family {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    {x : Data (oversampleRegs d a)} (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    let cond : Cond (oversampleRegs d a) := .eq (oversampleDone d a) (osZero d a)
    let I := OversampleInv d a w₂ b x.mem
    let Q (y : Data (oversampleRegs d a)) : Prop :=
      OversamplePost d a w₂ x y ∧
        value β y (oversampleOut d a) = (drawObs d a w₂ y).val % (b + 1)
    have : NeZero (β ^ K) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
    ∃ (μ_b : Data (oversampleRegs d a) → PMF (Data (oversampleRegs d a)))
      (m_b : Data (oversampleRegs d a) → ProbComp (Data (oversampleRegs d a) × ℕ)),
      (∀ z, I z → ExecRandBounded w₂ 0 (oversampleTrialCode d a) z (m_b z) ∧
        (m_b z).IsQueryBounded K ∧ (Prod.fst <$> m_b z).eval = μ_b z ∧
        ∀ u ∈ (m_b z).support, u.2 ≤ oversampleTrialSteps d a) ∧
      (∀ z, I z → cond.Holds z → ∀ y ∈ (μ_b z).support,
        LoopStateInv cond I Q y ∧ (¬cond.Holds y ↔ drawObs d a w₂ y ∈ acceptSet β K (b + 1))) ∧
      (∀ z, I z → cond.Holds z → (3 : ℝ≥0∞) / 4 ≤ (μ_b z).toOuterMeasure {y | ¬cond.Holds y}) ∧
      (∀ z, I z → cond.Holds z →
        (μ_b z).map (drawObs d a w₂) = Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ K))) := by
  classical
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have : NeZero (β ^ K) := ⟨(pow_pos (Nat.two_pow_pos _) K).ne'⟩
  have hb := value_oversampleIn_lt hin
  let m_b (z : Data (oversampleRegs d a)) : ProbComp (Data (oversampleRegs d a) × ℕ) :=
    if h : OversampleInv d a w₂ b x.mem z then (oversampleTrialCode_spec (L := 0) hw₂ hb h).choose
    else pure (z, 0)
  have hmb_eq (z : Data (oversampleRegs d a)) (hz : OversampleInv d a w₂ b x.mem z) :
      m_b z = (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose := by
    simp only [m_b, hz, ↓reduceDIte]
  refine ⟨fun z => (Prod.fst <$> m_b z).eval, m_b, fun z hz => ?_, fun z hz _ y hy => ?_,
    fun z hz _ => ?_, fun z hz _ => ?_⟩
  · have hsp := (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose_spec
    have hm_eq := hmb_eq z hz
    refine ⟨hm_eq.symm ▸ hsp.1, hm_eq.symm ▸ hsp.2.1, rfl, fun u hu => ?_⟩
    rw [hm_eq] at hu
    exact (hsp.2.2.1 u hu).1
  · have hm_eq := hmb_eq z hz
    change y ∈ (Prod.fst <$> m_b z).eval.support at hy
    rw [hm_eq, ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨_, huinv, _, huob, huov, hudle, hudiff⟩ :=
      (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose_spec.2.2.1 u hu
    have hnc : ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds u.1 ↔
        u.1.regs (oversampleDone d a) = 1 := by
      simp [Cond.Holds, huinv.zero_eq]
      omega
    refine ⟨?_, hnc.trans hudiff⟩
    by_cases hc : (Cond.eq (oversampleDone d a) (osZero d a)).Holds u.1
    · exact Or.inl ⟨hc, huinv⟩
    · exact Or.inr ⟨hc, ⟨huinv.bounded, huinv.mem_eq,
        in_map_eq_of_val hw₂ hin huinv.in_bounded huinv.in_val, huob,
        Nat.le_of_lt_succ (huov ▸ Nat.mod_lt _ (Nat.succ_pos b))⟩, huov⟩
  · have hsp := (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose_spec
    have hm_eq := hmb_eq z hz
    let mc := (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose
    change (3 : ℝ≥0∞) / 4 ≤ (Prod.fst <$> m_b z).eval.toOuterMeasure _
    rw [hm_eq]
    have hset : (Prod.fst <$> mc).eval.toOuterMeasure
          {y | ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y} =
        ((Prod.fst <$> mc).eval.map (drawObs d a w₂)).toOuterMeasure
          (acceptSet β K (b + 1) : Set (Fin (β ^ K))) := by
      rw [PMF.toOuterMeasure_map_apply]
      refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
      rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      obtain ⟨_, huinv, _, _, _, hudle, hudiff⟩ := hsp.2.2.1 u hu
      have hiff' : u.1.regs (oversampleDone d a) = 1 ↔ drawObs d a w₂ u.1 ∈ acceptSet β K (b + 1) :=
        hudiff
      change u.1.regs (oversampleDone d a) ≠ u.1.regs (osZero d a) ↔
        drawObs d a w₂ u.1 ∈ acceptSet β K (b + 1)
      rw [huinv.zero_eq, ← hiff']
      omega
    rw [hset, hsp.2.2.2, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin,
      ← div_eq_mul_inv]
    simpa using three_quarters_le_accept_prob hw₂ ha hb
  · have hm_eq := hmb_eq z hz
    change (Prod.fst <$> m_b z).eval.map (drawObs d a w₂) = _
    rw [hm_eq]
    exact (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose_spec.2.2.2

/-- Exact uniformity and `O(1)` expected target instruction bound for `oversampleCode d a` whenever
`2 ≤ w₂`, `1 ≤ a`, and the input bound limbs are radix-bounded. -/
theorem oversampleCode_execCodeDist {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ μ, ExecCodeDist w₂ (oversampleCode d a) x μ (oversampleExpectedSteps d a) ∧
      (∀ y ∈ μ.support, OversamplePost d a w₂ x y) ∧
      μ.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval := by
  set b := value (radix w₂) x (oversampleIn d a)
  obtain ⟨-, hle, hE⟩ := loop_data_setup hin
  obtain ⟨z, hz, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hxb hin
  obtain ⟨μ_b, m_b, hmb, hlinv, hpexit, hlaw⟩ := oversampleTrial_family hw₂ ha hin
  let cond : Cond (oversampleRegs d a) := .eq (oversampleDone d a) (osZero d a)
  have hcz : cond.Holds z := by simp [cond, Cond.Holds, hdone0, hinv.zero_eq]
  have hp0 : (0 : ℝ≥0∞) < 3 / 4 := by norm_num
  have hpt : (3 : ℝ≥0∞) / 4 ≠ ⊤ := by norm_num
  have hinv' := fun u hu hc y hy => (hlinv u hu hc y hy).1
  have hloop := ExecCodeDist.loop_geometric (w := w₂) (cond := cond)
    (body := oversampleTrialCode d a) (OversampleInv d a w₂ b x.mem) _ hp0 hpt
    (fun u hu _ => (hmb u hu).2.2.1 ▸ ExecCodeDist.of_execRand (hmb u hu).1.toExecRand)
    (fun u hu _ => (ProbComp.expect_mono_on_support fun v hv =>
      Nat.cast_le.mpr ((hmb u hu).2.2.2 v hv)).trans_eq (ProbComp.expect_const _ _))
    hinv' hpexit (Or.inl ⟨hcz, hinv⟩)
  refine ⟨loopExitPMF cond μ_b z,
    ((ExecCodeDist.of_execWithin hz).seq_pure hloop).mono (expectedSteps_le d a),
    fun y hy => (mem_support_loopExitPMF hp0 hpt hinv' hpexit (Or.inl ⟨hcz, hinv⟩) hy).1.2.1, ?_⟩
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have : NeZero (b + 1) := ⟨Nat.succ_ne_zero b⟩
  have hmap := Cslib.WordRAM.Randomized.loopExitPMF_map_eq_uniformOfFinset hE hp0 hpt hlinv
    hpexit hlaw hinv hcz
  have hunif : (Cslib.Probability.PMF.uniformOfFinset
      (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)) hE).map
      (fun t => (⟨t.val % (b + 1), Nat.mod_lt t.val (Nat.succ_pos b)⟩ : Fin (b + 1))) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (b + 1)) :=
    uniform_acceptSet_mod (Nat.succ_pos b) hle hE
  rw [ProbComp.eval_unifFin, ← hunif, ← hmap, PMF.map_comp]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
  ext
  dsimp only [oversampleOutFin, Function.comp_apply]
  rw [(mem_support_loopExitPMF hp0 hpt hinv' hpexit (Or.inl ⟨hcz, hinv⟩) hy).1.2.2, Nat.mod_mod]

private theorem loopIterRPMF_lift {n : ℕ} (cond : Cond n) (fr : ℕ)
    (μ_b : Data n → PMF (Data n)) (k : ℕ) (z : Data n) :
    let lift (d : Data n) : RData n := ⟨d.regs, d.mem, fr⟩
    loopIterRPMF cond (fun u => (μ_b u.toData).map lift) k (lift z) =
      (loopIterPMF cond μ_b k z).map lift := by
  intro lift
  induction k generalizing z with
  | zero => simp [loopIterRPMF, loopIterPMF]
  | succ k ih =>
    dsimp only [loopIterRPMF, loopIterPMF, loopStepRPMF, loopStepPMF]
    by_cases hc : cond.Holds z
    · simp only [show (lift z).toData = z from rfl, hc, ↓reduceIte, PMF.bind_map, PMF.map_bind]
      exact congrArg ((μ_b z).bind ·) (funext ih)
    · simp only [show (lift z).toData = z from rfl, hc, ↓reduceIte, PMF.pure_bind]
      exact ih z

private theorem loopExitRPMF_lift {n : ℕ} {cond : Cond n} {I Q : Data n → Prop} (fr : ℕ)
    {μ_b : Data n → PMF (Data n)} {p_exit : ℝ≥0∞} (hp0 : 0 < p_exit) (hpt : p_exit ≠ ⊤)
    (hinv : ∀ z, I z → cond.Holds z → ∀ y ∈ (μ_b z).support, LoopStateInv cond I Q y)
    (hp : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_b z).toOuterMeasure {y | ¬cond.Holds y})
    {z : Data n} (hz : LoopStateInv cond I Q z) :
    let lift (d : Data n) : RData n := ⟨d.regs, d.mem, fr⟩
    loopExitRPMF cond (fun u => (μ_b u.toData).map lift) (lift z) =
      (loopExitPMF cond μ_b z).map lift := by
  intro lift
  have hlinj : Function.Injective lift := fun a b h => by cases a; cases b; cases h; rfl
  let I' (u : RData n) : Prop := I u.toData ∧ u.frontier = fr
  let Q' (u : RData n) : Prop := Q u.toData ∧ u.frontier = fr
  have hinv' : ∀ u, I' u → cond.Holds u.toData →
      ∀ v ∈ ((μ_b u.toData).map lift).support, RLoopStateInv cond I' Q' v := by
    rintro u ⟨hI, _⟩ hc v hv
    supp_cases hv with ⟨y, hy, rfl⟩
    exact (hinv u.toData hI hc y hy).imp (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
      (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
  have hp' : ∀ u, I' u → cond.Holds u.toData →
      p_exit ≤ ((μ_b u.toData).map lift).toOuterMeasure {v | ¬cond.Holds v.toData} :=
    fun u ⟨hI, _⟩ hc => by
      rw [PMF.toOuterMeasure_map_apply]
      exact hp u.toData hI hc
  have hz' : RLoopStateInv cond I' Q' (lift z) :=
    hz.imp (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩) (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
  ext v
  rw [loopExitRPMF_apply_of_hasSum (hasSum_loopExitRDensity hp0 hpt hinv' hp' hz')]
  cases v with
  | mk regs mem f =>
    by_cases hf : f = fr
    · subst hf
      rw [Cslib.Probability.PMF.map_apply_of_injective _ hlinj (⟨regs, mem⟩ : Data n),
        loopExitPMF_apply_of_hasSum (hasSum_loopExitDensity hp0 hpt hinv hp hz)]
      refine iSup_congr fun k => ?_
      rw [loopIterRPMF_lift]
      by_cases hc : ¬cond.Holds ⟨regs, mem⟩
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc,
          Cslib.Probability.PMF.map_apply_of_injective _ hlinj (⟨regs, mem⟩ : Data n)]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]
    · have hzero (ν : PMF (Data n)) : (ν.map lift) ⟨regs, mem, f⟩ = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun h => by
          supp_cases h with ⟨y, -, hy⟩
          exact hf (congrArg RData.frontier hy).symm
      rw [hzero]
      refine nonpos_iff_eq_zero.mp <| iSup_le fun k => by
        rw [loopIterRPMF_lift]
        by_cases hc : ¬cond.Holds ⟨regs, mem⟩
        · rw [Set.indicator_of_mem hc, hzero]
        · rw [Set.indicator_of_notMem hc]

/-- Resizable frontier-preserving distributional specification of `oversampleCode d a` (`2 ≤ w₂`,
`1 ≤ a`), leaving `frontier` and `mem` untouched across the entire support. -/
theorem oversampleCode_execRCodeDist {d a w₂ L_peak : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    {x : RData (oversampleRegs d a)} (hxb : x.Bounded w₂) (hL : x.frontier ≤ L_peak)
    (hin : Bounded (radix w₂) x.toData (oversampleIn d a)) :
    let b := value (radix w₂) x.toData (oversampleIn d a)
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (oversampleCode d a)) x μ
        (oversampleExpectedSteps d a) L_peak ∧
      (∀ y ∈ μ.support, y.Bounded w₂ ∧ y.frontier = x.frontier ∧
        OversamplePost d a w₂ x.toData y.toData) ∧
      μ.map (fun y => oversampleOutFin d a w₂ b y.toData) = (ProbComp.unifFin b).eval := by
  set b := value (radix w₂) x.toData (oversampleIn d a)
  let lift (u : Data (oversampleRegs d a)) : RData (oversampleRegs d a) :=
    ⟨u.regs, u.mem, x.frontier⟩
  obtain ⟨-, hle, hE⟩ := loop_data_setup hin
  obtain ⟨z, hz, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hxb.1 hin
  obtain ⟨μ_b, m_b, hmb, hlinv, hpexit, hlaw⟩ := oversampleTrial_family hw₂ ha hin
  let cond : Cond (oversampleRegs d a) := .eq (oversampleDone d a) (osZero d a)
  have hcz : cond.Holds z := by simp [cond, Cond.Holds, hdone0, hinv.zero_eq]
  have hp0 : (0 : ℝ≥0∞) < 3 / 4 := by norm_num
  have hpt : (3 : ℝ≥0∞) / 4 ≠ ⊤ := by norm_num
  have hinv' := fun u hu hc y hy => (hlinv u hu hc y hy).1
  have hsetup : ExecRCodeDist w₂ (RCode.ofCode (oversampleSetupCode d a)) x (PMF.pure (lift z))
      (oversampleSetupSteps d a) L_peak :=
    .of_demonicExec (.of_execBounded hL (Nat.zero_le _)
      (.of_execWithin_regOnly (oversampleSetupCode_isRegOnly d a) hz))
  let I' (u : RData (oversampleRegs d a)) : Prop :=
    OversampleInv d a w₂ b x.toData.mem u.toData ∧ u.frontier = x.frontier
  let Q' (u : RData (oversampleRegs d a)) : Prop :=
    (OversamplePost d a w₂ x.toData u.toData ∧
      value (radix w₂) u.toData (oversampleOut d a) = (drawObs d a w₂ u.toData).val % (b + 1)) ∧
    u.frontier = x.frontier
  have hloop := ExecRCodeDist.loop_geometric (w := w₂) (L_peak := L_peak) (cond := cond)
    (body := RCode.ofCode (oversampleTrialCode d a)) I' Q'
    (μ_body := fun u => (μ_b u.toData).map lift)
    (T_body := fun u => ProbComp.expect (m_b u.toData) fun v => (v.2 : ℝ≥0∞)) hp0 hpt
    (fun u ⟨hu, hfr⟩ _ => by
      have hex := ExecRCodeDist.of_execRandBounded (hL_peak := hfr ▸ hL) (Nat.zero_le _)
        (hmb u.toData hu).1
      have hμ : (m_b u.toData).eval.map (fun p => (⟨p.1.regs, p.1.mem, u.frontier⟩ :
          RData (oversampleRegs d a))) = (μ_b u.toData).map lift := by
        rw [← (hmb u.toData hu).2.2.1, ProbComp.eval_map, PMF.map_comp, hfr]
        rfl
      exact hμ ▸ hex)
    (fun u ⟨hu, _⟩ _ => (ProbComp.expect_mono_on_support fun v hv =>
      Nat.cast_le.mpr ((hmb u.toData hu).2.2.2 v hv)).trans_eq (ProbComp.expect_const _ _))
    (fun u ⟨hu, _⟩ hc v hv => by
      supp_cases hv with ⟨y, hy, rfl⟩
      exact (hinv' u.toData hu hc y hy).imp (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
        (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩))
    (fun u ⟨hu, _⟩ hc => by
      rw [PMF.toOuterMeasure_map_apply]
      exact hpexit u.toData hu hc)
    (fun _ _ ⟨_, hfr⟩ => hfr ▸ hL) (x := lift z) (Or.inl ⟨hcz, hinv, rfl⟩)
  have heq := loopExitRPMF_lift (cond := cond) x.frontier hp0 hpt hinv' hpexit (Or.inl ⟨hcz, hinv⟩)
  refine ⟨(loopExitPMF cond μ_b z).map lift, (hsetup.seq_pure (heq ▸ hloop)).mono
      (expectedSteps_le d a), fun y hy => ?_, ?_⟩
  · supp_cases hy with ⟨u, hu, rfl⟩
    have hpost := (mem_support_loopExitPMF hp0 hpt hinv' hpexit (Or.inl ⟨hcz, hinv⟩) hu).1.2.1
    exact ⟨⟨hpost.1, hxb.2.1, fun addr ha => (congrFun hpost.2.1 addr).trans (hxb.2.2 addr ha)⟩,
      rfl, hpost⟩
  · have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
    have : NeZero (b + 1) := ⟨Nat.succ_ne_zero b⟩
    have hmap := Cslib.WordRAM.Randomized.loopExitPMF_map_eq_uniformOfFinset hE hp0 hpt hlinv
      hpexit hlaw hinv hcz
    have hunif : (Cslib.Probability.PMF.uniformOfFinset
        (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)) hE).map
        (fun t => (⟨t.val % (b + 1), Nat.mod_lt t.val (Nat.succ_pos b)⟩ : Fin (b + 1))) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (b + 1)) :=
      uniform_acceptSet_mod (Nat.succ_pos b) hle hE
    rw [PMF.map_comp, ProbComp.eval_unifFin, ← hunif, ← hmap, PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    ext
    dsimp only [oversampleOutFin, lift, Function.comp_apply]
    have hmod := (mem_support_loopExitPMF hp0 hpt hinv' hpexit (Or.inl ⟨hcz, hinv⟩) hy).1.2.2
    exact (congrArg (· % (b + 1)) hmod).trans (Nat.mod_mod _ _)

/-! ## Section 6: First-try halting lower bound and expected `rand` calls -/

private theorem evalRand_toOuterMeasure_mono {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    Monotone fun t => (evalRand w p t s).toOuterMeasure E := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE hc
    simpa [hc] using evalRand_halted_mono w p s v d (Nat.le_succ t)
  · simp [hc]

private theorem evalRand_of_step {B : Basis} {n w t : ℕ} {p : Program B n} {s s' : State n}
    (hs : stepRand w p (.running s) = pure (.running s')) :
    evalRand w p (t + 1) s = evalRand w p t s' := by
  simp [evalRand, runRand_succ, hs]

private theorem uniform_le_accept_add_reject {N b : ℕ} (hN : 0 < N) (g : Fin (b + 1) → ℝ≥0∞)
    (hg : ∀ r, g r ≤ 1) :
    (∑' r : Fin (b + 1), (ProbComp.unifFin b).eval r * g r) ≤
      (∑' r : Fin (b + 1), (((N / (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) * g r) +
        ((N % (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
  have hb0 : ((b + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
  have hbt : ((b + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsplit : ((N % (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) =
      ∑ _ : Fin (b + 1), (((N % (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) / ((b + 1 : ℕ) : ℝ≥0∞) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.mul_div_cancel hb0 hbt]
  simp_rw [tsum_fintype]
  conv_rhs => rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hcoeff : (ProbComp.unifFin b).eval r =
      ((N / (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) +
        (((N % (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) / ((b + 1 : ℕ) : ℝ≥0∞) := by
    rw [ProbComp.eval_unifFin, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hdm : ((N / (b + 1) * (b + 1) + N % (b + 1) : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod N (b + 1))
    rw [← ENNReal.mul_div_mul_right ((N / (b + 1) : ℕ) : ℝ≥0∞) (N : ℝ≥0∞) hb0 hbt,
      show (((N % (b + 1) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) / ((b + 1 : ℕ) : ℝ≥0∞) =
          ((N % (b + 1) : ℕ) : ℝ≥0∞) / ((N : ℝ≥0∞) * ((b + 1 : ℕ) : ℝ≥0∞)) by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt), ← div_eq_mul_inv],
      ← ENNReal.add_div, ← Nat.cast_mul, ← Nat.cast_add, hdm, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hN0) (Or.inl hNt), mul_comm (N : ℝ≥0∞)⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel hN0 hNt, mul_one]
  rw [hcoeff, add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (hg r))

private theorem exists_oversamplePost_with_val {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) (ha : 1 ≤ a)
    (r : Fin (value (radix w₂) x (oversampleIn d a) + 1)) :
    ∃ y, OversamplePost d a w₂ x y ∧ value (radix w₂) y (oversampleOut d a) = r.val := by
  obtain ⟨μ, _, hsup, hlaw⟩ := oversampleCode_execCodeDist hw₂ ha hxb hin
  let b := value (radix w₂) x (oversampleIn d a)
  have hmem : r ∈ (μ.map (oversampleOutFin d a w₂ b)).support := by
    rw [hlaw, ProbComp.support_eval]
    exact ProbComp.mem_support_unifFin _ r
  obtain ⟨y, hy, hyr⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have hpy := hsup y hy
  exact ⟨y, hpy, by
    have hv := congrArg Fin.val hyr
    simpa [oversampleOutFin, b, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpy.2.2.2.2)] using hv⟩

private theorem tsum_accepted_eq_sum {d a w₂ b : ℕ}
    {mt : ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hlt : ∀ u ∈ mt.support, value (radix w₂) u.1 (oversampleOut d a) < b + 1)
    (g : Fin (b + 1) → ℝ≥0∞) :
    (∑' u, mt.eval u *
        if u.1.regs (oversampleDone d a) = 1 then g (oversampleOutFin d a w₂ b u.1) else 0) =
      ∑ r : Fin (b + 1), (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} *
          g r := by
  let fn (y : Data (oversampleRegs d a)) : ℝ≥0∞ :=
    if y.regs (oversampleDone d a) = 1 then g (oversampleOutFin d a w₂ b y) else 0
  rw [show (∑' u, mt.eval u * fn u.1) = ∑' y, (mt.eval.map Prod.fst) y * fn y from
    (Cslib.Probability.PMF.tsum_map_mul mt.eval Prod.fst fn).symm]
  simp_rw [← ProbComp.eval_map, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ (Prod.fst <$> mt).eval.support
  · rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu' := hlt u hu
    rw [Finset.sum_eq_single ⟨value (radix w₂) u.1 (oversampleOut d a), hu'⟩]
    · by_cases hd1 : u.1.regs (oversampleDone d a) = 1 <;>
        simp [fn, hd1, oversampleOutFin, Nat.mod_eq_of_lt hu']
    · intro r _ hr
      simp [show value (radix w₂) u.1 (oversampleOut d a) ≠ r.val from fun h => hr (Fin.ext h.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [PMF.mem_support_iff, not_not] at hy
    rw [hy, zero_mul]
    rw [ProbComp.eval_map] at hy
    exact (Finset.sum_eq_zero fun r _ => by simp [hy]).symm

private theorem contains_seq_right {B : Basis} {n pc : ℕ} {p : Program B n} {c₁ c₂ : Code B n}
    (hp : p.Contains pc ((Code.seq c₁ c₂).assemble pc)) :
    p.Contains (pc + c₁.size) (c₂.assemble (pc + c₁.size)) := by
  have h := hp.append_right
  rwa [Cslib.Program.Code.length_assemble] at h

/-- First-try acceptance bound on the actual looping gadget `oversampleCode d a` inside any
containing flat program `p`: for any absorbing subset `E ⊆ RandCfg.haltedSet`, the expected
`t_rem`-step `E`-probability over a uniform draw in `Fin (b + 1)` exceeds the
`(oversampleFirstTrySteps d a + t_rem)`-step `E`-probability from entry by at most
`oversampleRejectProb (radix w₂) (d + 3 * a) (b + 1)`. -/
theorem oversampleCode_firstTry_halted_le {d a w₂ pc t_rem : ℕ}
    {p : Program .exact (oversampleRegs d a)} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    (hp : p.Contains pc ((oversampleCode d a).assemble pc))
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    {E : Set (RandCfg (oversampleRegs d a))} (hE : E ⊆ RandCfg.haltedSet (oversampleRegs d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    (∑' r : Fin (b + 1), (ProbComp.unifFin b).eval r *
        ⨅ (y : Data (oversampleRegs d a))
          (_ : OversamplePost d a w₂ x y ∧ value β y (oversampleOut d a) = r.val),
          (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, y⟩).toOuterMeasure E) ≤
      (evalRand w₂ p (oversampleFirstTrySteps d a + t_rem) ⟨pc, x⟩).toOuterMeasure E +
        oversampleRejectProb β K (b + 1) := by
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have hNpos : 0 < β ^ K := pow_pos (Nat.two_pow_pos _) K
  obtain ⟨z, ⟨ns, hns, hxs⟩, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hxb hin
  obtain ⟨mt, hmt, -, hsupt, hlawt⟩ := oversampleTrialCode_spec (L := 0) hw₂
    (value_oversampleIn_lt hin) hinv
  let g (r : Fin (b + 1)) : ℝ≥0∞ := ⨅ (y : Data (oversampleRegs d a))
    (_ : OversamplePost d a w₂ x y ∧ value β y (oversampleOut d a) = r.val),
    (evalRand w₂ p t_rem ⟨pc + (oversampleCode d a).size, y⟩).toOuterMeasure E
  let pcL := pc + (oversampleSetupCode d a).size
  have hpL : p.Contains pcL ((Code.loop (.eq (oversampleDone d a) (osZero d a))
      (oversampleTrialCode d a)).assemble pcL) := by
    simpa [pcL, Nat.zero_add] using contains_seq_right hp
  have hpB : p.Contains (pcL + 2) ((oversampleTrialCode d a).assemble (pcL + 2)) := by
    simpa [Code.assemble, Nat.add_assoc] using hpL.cons_tail.cons_tail.append_left
  have hbr_enter : stepRand w₂ p (.running ⟨pcL, z⟩) = pure (.running ⟨pcL + 2, z⟩) := by
    simp [stepRand_branch (s := ⟨pcL, z⟩) hpL.head, Cond.Holds, hdone0, hinv.zero_eq]
  have hacc_le (u) (hu : u ∈ mt.eval.support) :
      (if u.1.regs (oversampleDone d a) = 1 then g (oversampleOutFin d a w₂ b u.1) else 0) ≤
        (evalRand w₂ p (oversampleTrialSteps d a + (3 + t_rem) - u.2)
          ⟨pcL + 2 + (oversampleTrialCode d a).size, u.1⟩).toOuterMeasure E := by
    split_ifs with hd1
    · rw [ProbComp.support_eval] at hu
      obtain ⟨hut, huinv, _, huob, huov, _, _⟩ := hsupt u hu
      have hback := stepRand_jump (w := w₂) (s := ⟨pcL + 2 + (oversampleTrialCode d a).size, u.1⟩)
        (by simpa [Code.length_assemble] using (hpL.cons_tail.cons_tail.append_right
              (q₁ := (oversampleTrialCode d a).assemble (pcL + 2))).head)
      have hex1 : stepRand w₂ p (.running ⟨pcL, u.1⟩) = pure (.running ⟨pcL + 1, u.1⟩) := by
        simp [stepRand_branch (s := ⟨pcL, u.1⟩) hpL.head, Cond.Holds, hd1, huinv.zero_eq]
      have hex2 : stepRand w₂ p (.running ⟨pcL + 1, u.1⟩) =
          pure (.running ⟨pc + (oversampleCode d a).size, u.1⟩) := by
        simpa [pcL, oversampleCode, Code.size, Nat.add_assoc] using
          stepRand_jump (s := ⟨pcL + 1, u.1⟩) hpL.cons_tail.head
      refine le_trans ?_ (evalRand_toOuterMeasure_mono w₂ p _ hE (a := 3 + t_rem) (by omega))
      have h3 : 3 + t_rem = t_rem + 1 + 1 + 1 := by omega
      rw [h3]
      change _ ≤ (evalRand w₂ p (t_rem + 1 + 1 + 1) _).toOuterMeasure E
      rw [evalRand_of_step hback, evalRand_of_step hex1, evalRand_of_step hex2]
      have hlt_out : value β u.1 (oversampleOut d a) < b + 1 :=
        huov ▸ Nat.mod_lt _ (Nat.succ_pos b)
      exact iInf₂_le u.1 ⟨⟨huinv.bounded, huinv.mem_eq,
          in_map_eq_of_val hw₂ hin huinv.in_bounded huinv.in_val, huob, Nat.le_of_lt_succ hlt_out⟩,
        by
          dsimp only [oversampleOutFin]
          exact (Nat.mod_eq_of_lt hlt_out).symm⟩
    · exact zero_le
  have hsum_acc : ∑' r : Fin (b + 1), (((β ^ K / (b + 1) : ℕ) : ℝ≥0∞) / (β ^ K : ℝ≥0∞)) * g r ≤
      (evalRand w₂ p (oversampleFirstTrySteps d a + t_rem) ⟨pc, x⟩).toOuterMeasure E := by
    have hle_ft : ns + (1 + (oversampleTrialSteps d a + (3 + t_rem))) ≤
        oversampleFirstTrySteps d a + t_rem := by
      change ns + (1 + (oversampleTrialSteps d a + (3 + t_rem))) ≤
        oversampleSetupSteps d a + oversampleTrialSteps d a + 4 + t_rem
      omega
    refine le_trans ?_ (evalRand_toOuterMeasure_mono w₂ p ⟨pc, x⟩ hE hle_ft)
    have hrun := runRand_eq_pure_running_of_runs (hxs.runs hp.append_left)
    change _ ≤ (evalRand w₂ p (ns + (1 + (oversampleTrialSteps d a + (3 + t_rem))))
      ⟨pc, x⟩).toOuterMeasure E
    rw [show (evalRand w₂ p (ns + (1 + (oversampleTrialSteps d a + (3 + t_rem)))) ⟨pc, x⟩) =
        evalRand w₂ p (1 + (oversampleTrialSteps d a + (3 + t_rem))) ⟨pcL, z⟩ by
      simp only [evalRand, runRand_add, hrun, pure_bind, pcL]]
    have hmt_run := ExecRand.runRand_assemble hmt.toExecRand (T := oversampleTrialSteps d a +
      (3 + t_rem)) hpB (fun u hu => Nat.le_trans (hsupt u hu).1 (Nat.le_add_right _ _))
    rw [Nat.add_comm 1, evalRand_of_step hbr_enter, evalRand, hmt_run,
      ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply]
    refine le_trans ?_ (Cslib.Probability.PMF.tsum_mul_mono_support mt.eval hacc_le)
    rw [tsum_accepted_eq_sum (fun u hu => (hsupt u hu).2.2.2.2.1 ▸ Nat.mod_lt _ (Nat.succ_pos b)),
      tsum_fintype]
    exact Finset.sum_le_sum fun r _ => by
      have hm := trial_accepted_measure (d := d) (a := a) (w₂ := w₂) (b := b)
        (fun u hu => let ⟨_, _, _, _, h1, _, h2⟩ := hsupt u hu; ⟨h1, h2⟩) hlawt r
      exact le_of_eq (by dsimp only [β, K]; rw [hm, Nat.cast_pow])
  refine (uniform_le_accept_add_reject hNpos g fun r => ?_).trans
    (add_le_add (by simpa [β, K, b] using hsum_acc) le_rfl)
  obtain ⟨y, hy⟩ := exists_oversamplePost_with_val hw₂ hxb hin ha r
  exact (iInf₂_le y hy).trans (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

private noncomputable def expectedCallsWithin {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (N : ℕ) (cfg : RandCfg n) : ℝ≥0∞ :=
  OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) (runRand w p N cfg)

/-- Total expected number of `Instr.rand` instructions issued by flat program `p` starting from
state `s` at word size `w`, as the monotone horizon supremum of `OracleComp.expectedCost`. -/
@[expose] noncomputable def expectedRandCalls {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) : ℝ≥0∞ :=
  ⨆ N : ℕ, OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) (runRand w p N (.running s))

private theorem expectedCallsWithin_mono {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (cfg : RandCfg n) : Monotone fun N => expectedCallsWithin w p N cfg :=
  monotone_nat_of_le_succ fun N => by
    simp only [expectedCallsWithin, runRand_add w p N 1, OracleComp.expectedCost_bind]
    exact le_self_add

private theorem expectedCallsWithin_step_le_one {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) :
    OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) (stepRand w p (.running s)) ≤ 1 := by
  unfold stepRand
  rcases p[s.pc]? with _ | (_ | _ | _ | _ | ⟨dst, src⟩) <;> simp
  split_ifs <;> simp [ProbComp.unifFin]

/-- Every `Instr.rand` consumes one instruction step, so `expectedRandCalls ≤ expectedTime`. -/
theorem expectedRandCalls_le_expectedTime {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) :
    expectedRandCalls w p s ≤ expectedTime w p s := by
  have hle : ∀ (k : ℕ) (cfg : RandCfg n),
      expectedCallsWithin w p k cfg ≤ expectedStepsWithin w p k cfg := by
    intro k
    induction k with
    | zero => intro cfg; simp [expectedCallsWithin]
    | succ k ih =>
      intro cfg
      cases cfg with
      | halted _ _ | faulted => simp [expectedCallsWithin]
      | running u =>
        rw [expectedCallsWithin, runRand_succ, OracleComp.expectedCost_bind,
          expectedStepsWithin_running_succ]
        exact add_le_add (expectedCallsWithin_step_le_one w p u)
          (tsum_le_tsum fun c => mul_le_mul_right (ih c) _)
  exact iSup_le fun N =>
    (hle N (.running s)).trans (expectedStepsWithin_le_expectedStepsFrom w p N (.running s))

private theorem expectedCallsWithin_le_of_step_zero {B : Basis} {n w N : ℕ} {p : Program B n}
    {s s' : State n} (hs : stepRand w p (.running s) = pure (.running s')) :
    expectedCallsWithin w p N (.running s) ≤ expectedCallsWithin w p N (.running s') := by
  cases N with
  | zero => simp [expectedCallsWithin]
  | succ N =>
    rw [expectedCallsWithin, runRand_succ, hs, pure_bind]
    exact expectedCallsWithin_mono w p (.running s') (Nat.le_succ N)

private theorem expectedCallsWithin_le_of_runs {B : Basis} {n w k N : ℕ} {p : Program B n}
    {s s' : State n} (hr : Runs w p s s' k) :
    expectedCallsWithin w p N (.running s) ≤ expectedCallsWithin w p N (.running s') := by
  induction hr using Relation.RelatesInSteps.head_induction_on with
  | hrefl => rfl
  | hhead hs _ ih =>
    exact (expectedCallsWithin_le_of_step_zero (stepRand_of_step_eq_next hs)).trans ih

private theorem expectedCallsWithin_of_sampleDigits {n w pc N : ℕ} {p : Program .exact n}
    (boundReg : Fin n) (ds : List (Fin n)) (hnd : ds.Nodup) (hbnot : boundReg ∉ ds)
    (hp : p.Contains pc ((sampleDigitsCode boundReg ds).assemble pc)) {x : Data n}
    (hw : 2 ≤ w) (hbr : x.regs boundReg = radix w - 1) {m : ProbComp (Data n × ℕ)}
    (hm : ExecRandBounded (B := .exact) w 0 (sampleDigitsCode boundReg ds) x m) :
    expectedCallsWithin w p N (.running ⟨pc, x⟩) ≤
      (ds.length : ℝ≥0∞) + ∑' y, (Prod.fst <$> m).eval y *
        expectedCallsWithin w p N (.running ⟨pc + (sampleDigitsCode boundReg ds).size, y⟩) := by
  induction ds generalizing pc N x m with
  | nil =>
    obtain rfl := hm.toExecRand.unique Cslib.Program.ExecRand.skip
    simp [sampleDigitsCode, Code.size]
  | cons r rs ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    have hne : r ≠ boundReg := fun h => hbnot (h ▸ List.mem_cons_self)
    have hfit : Fits w (x.regs boundReg) := hbr ▸ (radix_fits hw).of_le (Nat.sub_le _ _)
    obtain ⟨_, m2, h1, h2, hmeq⟩ := Cslib.Program.ExecRand.seq_inv hm.toExecRand
    obtain rfl := h1.unique (ExecRand.rand hfit)
    have hpc_rs : p.Contains (pc + 1) ((sampleDigitsCode boundReg rs).assemble (pc + 1)) :=
      contains_seq_right hp
    cases N with
    | zero => simp [expectedCallsWithin]
    | succ N =>
      rw [expectedCallsWithin, runRand_succ, stepRand_rand_of_fits hp.append_left.head hfit,
        bind_assoc]
      simp only [pure_bind, OracleComp.expectedCost_bind, ProbComp.unifFin,
        OracleComp.expectedCost_query]
      have hk (k : Fin (x.regs boundReg + 1)) :
          expectedCallsWithin w p N (.running ⟨pc + 1, x.set r k.val⟩) ≤
            (rs.length : ℝ≥0∞) + ∑' y, (Prod.fst <$> m2 (x.set r k.val)).eval y *
              expectedCallsWithin w p (N + 1)
                (.running ⟨pc + 1 + (sampleDigitsCode boundReg rs).size, y⟩) := by
        have hmemk : (x.set r k.val, 1) ∈ (ProbComp.unifFin (x.regs boundReg) >>=
            fun j => pure (x.set r j.val, 1)).support :=
          OracleComp.mem_supportWith_bind_iff.mpr
            ⟨k, ProbComp.mem_support_unifFin (x.regs boundReg) k, by simp⟩
        obtain ⟨mt, hmt, _, _, _⟩ := sampleDigitsCode_spec (L := 0) hw boundReg rs hnd'
          (List.not_mem_of_not_mem_cons hbnot) (x := x.set r k.val) (by simp [hne.symm, hbr])
        obtain rfl := (h2 _ hmemk).unique hmt.toExecRand
        exact (ih hnd' (List.not_mem_of_not_mem_cons hbnot) hpc_rs (by simp [hne.symm, hbr])
          hmt).trans (add_le_add le_rfl (tsum_le_tsum fun y => mul_le_mul_right
            (expectedCallsWithin_mono w p _ (Nat.le_succ N)) _))
      have hfst : (Prod.fst <$> m).eval = (ProbComp.unifFin (x.regs boundReg)).eval.bind
          fun k => (Prod.fst <$> m2 (x.set r k.val)).eval := by
        rw [hmeq]
        simp [map_bind, ProbComp.eval_bind, ProbComp.eval_map]
      refine (add_le_add le_rfl (tsum_le_tsum fun k => mul_le_mul_right (hk k) _)).trans_eq ?_
      simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, hfst,
        Cslib.Probability.PMF.tsum_bind_mul, sampleDigitsCode, Code.size, Cslib.Program.Code.size,
        List.length_cons, Nat.cast_add, Nat.cast_one, Nat.add_assoc]
      rw [← add_assoc, add_comm (1 : ℝ≥0∞) (rs.length : ℝ≥0∞)]
      rfl

private theorem expectedCallsWithin_exit_zero {d a w₂ N : ℕ} (out : Fin (oversampleRegs d a))
    {u : Data (oversampleRegs d a)}
    (hc : ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds u) :
    expectedCallsWithin w₂ ((oversampleCode d a).program out) N
      (.running ⟨(oversampleSetupCode d a).size, u⟩) = 0 := by
  set p := (oversampleCode d a).program out
  let pcL := (oversampleSetupCode d a).size
  have hpL : p.Contains pcL ((Code.loop (.eq (oversampleDone d a) (osZero d a))
      (oversampleTrialCode d a)).assemble pcL) := by
    simpa [pcL, Nat.zero_add] using contains_seq_right (Program.Contains.self p).append_left
  have hex1 : stepRand w₂ p (.running ⟨pcL, u⟩) = pure (.running ⟨pcL + 1, u⟩) := by
    simp [stepRand_branch (s := ⟨pcL, u⟩) hpL.head, hc]
  have hex2 : stepRand w₂ p (.running ⟨pcL + 1, u⟩) =
      pure (.running ⟨0 + (oversampleCode d a).size, u⟩) := by
    simpa [pcL, oversampleCode, Code.size, Nat.add_assoc] using
      stepRand_jump (s := ⟨pcL + 1, u⟩) hpL.cons_tail.head
  have hh : p[(oversampleCode d a).size]? = some (.halt out) := by simp [p, Code.program]
  refine nonpos_iff_eq_zero.mp <| (expectedCallsWithin_le_of_step_zero hex1).trans
    ((expectedCallsWithin_le_of_step_zero hex2).trans ?_)
  cases N with
  | zero => simp [expectedCallsWithin]
  | succ N =>
    rw [expectedCallsWithin, runRand_succ, Nat.zero_add,
      stepRand_halt (s := ⟨(oversampleCode d a).size, u⟩) hh]
    simp

private theorem drift_three_quarters {n : ℕ} (μ : PMF (Data n)) (cond : Cond n) (K : ℕ)
    (hp : (3 : ℝ≥0∞) / 4 ≤ μ.toOuterMeasure {v | ¬cond.Holds v}) :
    (K : ℝ≥0∞) + ∑' v, μ v * (if cond.Holds v then (K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4) else 0) ≤
      (K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4) := by
  have hact : (∑' v, μ v * (if cond.Holds v then (K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4) else 0)) =
      μ.toOuterMeasure {v | cond.Holds v} * ((K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4)) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun v => by by_cases h : cond.Holds v <;> simp [h]
  calc (K : ℝ≥0∞) + _
      = (((3 : ℝ≥0∞) / 4) + μ.toOuterMeasure {v | cond.Holds v}) *
          ((K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4)) := by
        rw [hact, add_mul, mul_comm ((3 : ℝ≥0∞) / 4),
          ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    _ ≤ (μ.toOuterMeasure {v | cond.Holds v}ᶜ + μ.toOuterMeasure {v | cond.Holds v}) *
          ((K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4)) := by
        exact mul_le_mul_left (add_le_add hp le_rfl) _
    _ = (K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4) := by
        rw [add_comm, Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal, one_mul]

/-- Sharp unconditional expected `rand`-call bound for the compiled standalone sampler: at most
`4 / 3 * (d + 3 * a)` native `Instr.rand` calls in expectation whenever `2 ≤ w₂`, `1 ≤ a`, and the
input limbs are radix-bounded. -/
theorem oversampleCode_expectedRandCalls_le {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂) (ha : 1 ≤ a)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) (out : Fin (oversampleRegs d a)) :
    expectedRandCalls w₂ ((oversampleCode d a).program out) ⟨0, x⟩ ≤
      (oversampleDigits d a : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4) := by
  set p := (oversampleCode d a).program out
  set K := oversampleDigits d a
  set b := value (radix w₂) x (oversampleIn d a)
  obtain ⟨z, ⟨_, _, hxs⟩, hinv, _⟩ := oversampleSetupCode_exec (a := a) hw₂ hxb hin
  obtain ⟨μ_b, m_b, hmb, _, hpexit, _⟩ := oversampleTrial_family hw₂ ha hin
  have hp := (Program.Contains.self p).append_left
  let pcL := (oversampleSetupCode d a).size
  have hpL : p.Contains pcL ((Code.loop (.eq (oversampleDone d a) (osZero d a))
      (oversampleTrialCode d a)).assemble pcL) := by
    simpa [pcL, Nat.zero_add] using contains_seq_right hp
  have hpB : p.Contains (pcL + 2) ((oversampleTrialCode d a).assemble (pcL + 2)) := by
    simpa [Code.assemble, Nat.add_assoc] using hpL.cons_tail.cons_tail.append_left
  have hnot_rp : osRadixPred d a ∉ osDraw d a := fun hm => by
    have := (regSlice_bounds hm).1
    dsimp [osRadixPred, osWorkSize] at this
    omega
  have hloop : ∀ (N : ℕ) (u : Data (oversampleRegs d a)), OversampleInv d a w₂ b x.mem u →
      expectedCallsWithin w₂ p N (.running ⟨pcL, u⟩) ≤ (K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4) := by
    intro N
    induction N with
    | zero => intro _ _; simp [expectedCallsWithin]
    | succ N ih =>
      intro u hu
      by_cases hc : (Cond.eq (oversampleDone d a) (osZero d a)).Holds u
      · rw [expectedCallsWithin, runRand_succ,
          show stepRand w₂ p (.running ⟨pcL, u⟩) = pure (.running ⟨pcL + 2, u⟩) by
            simp [stepRand_branch (s := ⟨pcL, u⟩) hpL.head, hc], pure_bind]
        obtain ⟨ms, hms, _, hsups, _⟩ := sampleDigitsCode_spec (L := 0) hw₂ (osRadixPred d a)
          (osDraw d a) (regSlice_nodup _) hnot_rp hu.radixPred_eq
        obtain ⟨_, m2, h1, h2, hmeq⟩ := Cslib.Program.ExecRand.seq_inv (hmb u hu).1.toExecRand
        obtain rfl := hms.toExecRand.unique h1
        have htr := expectedCallsWithin_of_sampleDigits (w := w₂) (N := N) (osRadixPred d a)
          (osDraw d a) (regSlice_nodup _) hnot_rp hpB.append_left hw₂ hu.radixPred_eq hms
        have hcont (y) (hy : y ∈ (Prod.fst <$> ms).eval.support) :
            expectedCallsWithin w₂ p N (.running ⟨pcL + 2 +
              (sampleDigitsCode (osRadixPred d a) (osDraw d a)).size, y⟩) ≤
              ∑' v, (Prod.fst <$> m2 y).eval v *
                (if (Cond.eq (oversampleDone d a) (osZero d a)).Holds v then
                  (K : ℝ≥0∞) / ((3 : ℝ≥0∞) / 4) else 0) := by
          rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
          obtain ⟨w0, hw0, rfl⟩ := hy
          obtain ⟨_, hdb, hmem, hfr⟩ := hsups w0 hw0
          obtain ⟨v, ⟨_, _, hxv⟩, hvinv, _⟩ := oversampleCheckCode_exec hw₂
            (value_oversampleIn_lt hin)
            (oversampleInv_after_draw hu (hms.toExecRand.bounded hu.bounded hw0) hmem hfr) hdb
          have hm2eq : m2 w0.1 = pure (v, _) := (h2 w0 hw0).unique hxv.execRand
          have hpC : p.Contains _ ((oversampleCheckCode d a).assemble _) := contains_seq_right hpB
          have hback := stepRand_jump (w := w₂)
            (s := ⟨pcL + 2 + (oversampleTrialCode d a).size, v⟩) (by
              simpa [Cslib.Program.Code.length_assemble] using (hpL.cons_tail.cons_tail.append_right
                (q₁ := (oversampleTrialCode d a).assemble (pcL + 2))).head)
          rw [hm2eq]
          simp only [map_pure, ProbComp.eval_pure, Cslib.Probability.PMF.tsum_pure_mul]
          refine (expectedCallsWithin_le_of_runs (hxv.runs hpC)).trans ?_
          rw [show pcL + 2 + (sampleDigitsCode (osRadixPred d a) (osDraw d a)).size +
              (oversampleCheckCode d a).size = pcL + 2 + (oversampleTrialCode d a).size by
            simp [oversampleTrialCode, Code.size, Nat.add_assoc]]
          refine (expectedCallsWithin_le_of_step_zero hback).trans ?_
          split_ifs with hcv
          · exact ih v hvinv
          · exact (expectedCallsWithin_exit_zero out hcv).le
        have hbind : μ_b u = (Prod.fst <$> ms).eval.bind fun y => (Prod.fst <$> m2 y).eval := by
          rw [← (hmb u hu).2.2.1, hmeq]
          simp only [map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
            PMF.bind_map, Function.comp_def]
          rfl
        have hlenK : ((osDraw d a).length : ℝ≥0∞) = (K : ℝ≥0∞) := by simp [K]
        refine htr.trans ((add_le_add hlenK.le
          (Cslib.Probability.PMF.tsum_mul_mono_support _ hcont)).trans ?_)
        rw [← Cslib.Probability.PMF.tsum_bind_mul, ← hbind]
        exact drift_three_quarters (μ_b u) _ K (hpexit u hu hc)
      · exact (expectedCallsWithin_exit_zero out hc).trans_le zero_le
  exact iSup_le fun N => (expectedCallsWithin_le_of_runs (by
    simpa [pcL] using hxs.runs hp.append_left)).trans (hloop N z hinv)

end Cslib.WordRAM.WordSize

end
