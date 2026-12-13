/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.BPP.PermanentCollapse
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Kabanets–Impagliazzo `NEXP` collapse core (without algebraic-separation assumptions)

This module formalizes the complexity-theoretic collapse engine behind the Kabanets–Impagliazzo
derandomization-to-lower-bounds theorem [KabanetsImpagliazzo2004], [AroraBarak09]:

1. **Subexponential oracle lowness (`Cslib.Complexity.PWithOracle_subset_NSUBEXP`):**
   if an oracle language `A` and its complement `Aᶜ` both lie in `NSUBEXP encBits`, then
   `PWithOracle A enc ⊆ NSUBEXP enc` for every instance encoding `enc`. The simulation guesses
   the polynomial-length oracle reply transcript together with an `NTIME (2 ^ ⌈m ^ δ⌉₊)`
   certificate for each query step (using a polynomial-time integer `R`-th root schedule for
   witness sizing so the certificate length `2 ^ (rootR R n + M₁)` is computable in subexponential
   unary time) and replays the finite oracle machine deterministically.
2. **Nondeterministic exponential vs. subexponential hierarchy separation
   (`Cslib.Complexity.not_NEXP_subset_NSUBEXP`):**
   `¬ (NEXP encBits ⊆ NSUBEXP encBits)`, derived from `NSUBEXP encBits ⊆ NTIME encBits (2 ^ ·)`
   at `ε = 1` together with the exponential lazy diagonal (`exists_mem_NE_notMem_NTIME_two_pow 1`).
3. **Parameterized Kabanets–Impagliazzo `NEXP` lower-bound collapses:**
   combining `NEXP ⊆ P/poly ⇒ NEXP = MA` (`NEXP_eq_MA_of_NEXP_subset_PPoly`),
   `MA ⊆ Σ₂ᵖ ⊆ PH` (`MA_subset_SigmaP_two`, `SigmaP_subset_PH`), and Toda + Valiant
   (`PH_subset_PWithOracle_bitGraph_zeroOnePermanent`) yields
   `NEXP ⊆ P^{bitGraph encBoolTable ZeroOnePermanent}` whenever `NEXP ⊆ P/poly`. Consequently:
   - `bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits ∩ coNP encBits` implies
     `∃ L ∈ NEXP, L ∉ PPoly`
     (`Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`),
   - `bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits` and its complement in
     `NSUBEXP encBits` imply `∃ L ∈ NEXP, L ∉ PPoly`
     (`Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`),
   - any bridge from `(H, P)` into `bitGraph ∈ NSUBEXP ∩ coNSUBEXP` yields the disjunction
     `(∃ L ∈ NEXP, L ∉ PPoly) ∨ ¬ P`
     (`Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_or_not_of_bitGraph_mem_NSUBEXP`).

This module deliberately does not import any algebraic-circuit separation modules; downstream work
instantiates these theorems with `PIT`-to-permanent verification lemmas to obtain the full
Kabanets–Impagliazzo PIT-to-circuit-lower-bounds theorem.

## Main results

* `Cslib.Complexity.PWithOracle_subset_NSUBEXP`: `P^(NSUBEXP ∩ coNSUBEXP) ⊆ NSUBEXP`.
* `Cslib.Complexity.not_NEXP_subset_NSUBEXP`: `NEXP` is not contained in `NSUBEXP` on bit strings.
* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP`:
  `bitGraph ZeroOnePermanent ∈ NP ∩ coNP` yields a language in `NEXP \ P/poly`.
* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP`:
  `bitGraph ZeroOnePermanent ∈ NSUBEXP ∩ coNSUBEXP` yields a language in `NEXP \ P/poly`.
* `Cslib.Circuits.Arithmetic.exists_NEXP_notMem_PPoly_or_not_of_bitGraph_mem_NSUBEXP`:
  abstract disjunction form for plugging in permanent-verification bridges.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Filter _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Polynomial-time integer `R`-th root and subexponential growth helpers -/

/-- The count of natural numbers `m ≤ n` satisfying `m ^ R ≤ n`, which equals `⌊n ^ (1 / R)⌋ + 1`
for every `R ≥ 1`. -/
private def rootR (R n : ℕ) : ℕ :=
  (List.range (n + 1)).countP fun m => decide (m ^ R ≤ n)

private theorem rootR_pos {R : ℕ} (hR : 1 ≤ R) (n : ℕ) : 1 ≤ rootR R n := by
  have hmem : 0 ∈ List.range (n + 1) := List.mem_range.mpr (Nat.succ_pos n)
  have h0 : decide (0 ^ R ≤ n) = true := by
    rw [zero_pow (by omega : R ≠ 0)]
    exact decide_eq_true (Nat.zero_le n)
  exact List.countP_pos_iff.mpr ⟨0, hmem, h0⟩

private theorem rootR_sub_one_pow_le {R : ℕ} (hR : 1 ≤ R) (n : ℕ) :
    (rootR R n - 1) ^ R ≤ n := by
  by_contra hlt
  push Not at hlt
  have hpos := rootR_pos hR n
  set m := rootR R n - 1
  have hsub : ((List.range (n + 1)).filter fun j => decide (j ^ R ≤ n)).length ≤ m := by
    have hnd : ((List.range (n + 1)).filter fun j => decide (j ^ R ≤ n)).Nodup :=
      List.nodup_range.filter _
    have hss : ((List.range (n + 1)).filter fun j => decide (j ^ R ≤ n)) ⊆ List.range m := by
      intro j hj
      rw [List.mem_filter, decide_eq_true_eq] at hj
      rw [List.mem_range]
      by_contra hge
      have : m ^ R ≤ j ^ R := Nat.pow_le_pow_left (by omega) R
      omega
    have hcard := Finset.card_le_card (s := ((List.range (n + 1)).filter
      fun j => decide (j ^ R ≤ n)).toFinset) (t := (List.range m).toFinset)
      fun x hx => List.mem_toFinset.mpr (hss (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range] at hcard
    exact hcard
  have hroot : rootR R n = ((List.range (n + 1)).filter fun j => decide (j ^ R ≤ n)).length := by
    rw [rootR, List.countP_eq_length_filter]
  omega

private theorem lt_rootR_pow {R : ℕ} (hR : 1 ≤ R) (n : ℕ) : n < (rootR R n) ^ R := by
  by_contra hle
  push Not at hle
  set r := rootR R n
  have hss : List.range (r + 1) ⊆ (List.range (n + 1)).filter fun j => decide (j ^ R ≤ n) := by
    intro j hj
    rw [List.mem_range] at hj
    have hjR : j ^ R ≤ n := (Nat.pow_le_pow_left (by omega : j ≤ r) R).trans hle
    have hjle : j ≤ j ^ R := Nat.le_self_pow (by omega : R ≠ 0) j
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hjR⟩
  have hcard := Finset.card_le_card (s := (List.range (r + 1)).toFinset)
    (t := ((List.range (n + 1)).filter fun j => decide (j ^ R ≤ n)).toFinset)
    fun x hx => List.mem_toFinset.mpr (hss (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup List.nodup_range,
    List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.length_range, ← List.countP_eq_length_filter] at hcard
  change r + 1 ≤ r at hcard
  omega

private theorem rootR_real_bounds {R : ℕ} (hR : 1 ≤ R) (n : ℕ) :
    (n : ℝ) ^ (1 / (R : ℝ)) < (rootR R n : ℝ) ∧
      (rootR R n : ℝ) ≤ (n : ℝ) ^ (1 / (R : ℝ)) + 1 := by
  have hRpos : (0 : ℝ) < R := by positivity
  have hpos := rootR_pos hR n
  constructor
  · have h1 : ((n : ℝ) ^ (1 / (R : ℝ))) ^ (R : ℝ) < ((rootR R n : ℝ)) ^ (R : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hRpos.ne', Real.rpow_one,
        Real.rpow_natCast]
      exact_mod_cast lt_rootR_pow hR n
    by_contra hge
    push Not at hge
    have h2 : ((rootR R n : ℝ)) ^ (R : ℝ) ≤ ((n : ℝ) ^ (1 / (R : ℝ))) ^ (R : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hge hRpos.le
    linarith
  · have h1 : (((rootR R n - 1 : ℕ) : ℝ)) ^ (R : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast rootR_sub_one_pow_le hR n
    have h2 : ((rootR R n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (R : ℝ)) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (R : ℝ))
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hRpos.ne', Real.rpow_one] at this
    have hcast : ((rootR R n - 1 : ℕ) : ℝ) = (rootR R n : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

private theorem computableInPolyTime_unaryPowConst (R : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.2 ^ R) (encProd encUnary encUnary) encUnary := by
  induction R with
  | zero =>
    simpa only [pow_zero] using
      (ComputableInPolyTime.const (encIn := encProd encUnary encUnary) (encOut := encUnary) 1)
  | succ R ih =>
    have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 ^ R * p.2)
        (encProd encUnary encUnary) encUnary := by polytime
    simpa only [pow_succ] using hmul

private theorem computableInPolyTime_rootR (R : ℕ) :
    ComputableInPolyTime (rootR R) encUnary encUnary := by
  have hpow := computableInPolyTime_unaryPowConst R
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ^ R ≤ p.1))
      (encProd encUnary encUnary) encBool := by polytime
  have hlist : ComputableInPolyTime (fun n : ℕ => List.range (n + 1)) encUnary
      (encList encUnary) := by polytime
  exact ComputableInPolyTime.countPWith (encA := encUnary) htest .id' hlist

/-- For any exponents `0 ≤ α < β` and constant `A`, `A * (n + 1) ^ α + A` is eventually at most
`n ^ β`. -/
private theorem eventually_mul_rpow_le_rpow {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * ((n : ℝ) + 1) ^ α + A ≤ (n : ℝ) ^ β := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - β)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop).congr fun n => by
      simp only [Function.comp_apply, neg_sub]
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-β)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (lt_of_le_of_lt hα hαβ)).comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => |A| * (2 : ℝ) ^ α * (n : ℝ) ^ (α - β) +
      |A| * (n : ℝ) ^ (-β)) atTop (nhds 0) := by
    simpa using (h1.const_mul (|A| * (2 : ℝ) ^ α)).add (h2.const_mul |A|)
  filter_upwards [h3.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hn hge
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hge
  have hstep : ((n : ℝ) + 1) ^ α ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := by
    rw [← Real.mul_rpow (by positivity) hn_pos.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hα
  have hdiv : (A * ((n : ℝ) + 1) ^ α + A) * (n : ℝ) ^ (-β) ≤ 1 := by
    calc (A * ((n : ℝ) + 1) ^ α + A) * (n : ℝ) ^ (-β)
        ≤ (|A| * ((2 : ℝ) ^ α * (n : ℝ) ^ α) + |A|) * (n : ℝ) ^ (-β) := by
          gcongr
          · exact le_abs_self A
          · exact le_abs_self A
      _ = |A| * (2 : ℝ) ^ α * ((n : ℝ) ^ α * (n : ℝ) ^ (-β)) + |A| * (n : ℝ) ^ (-β) := by ring
      _ = |A| * (2 : ℝ) ^ α * (n : ℝ) ^ (α - β) + |A| * (n : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
      _ ≤ 1 := hn.le
  have hpos_β : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have := mul_le_mul_of_nonneg_right hdiv hpos_β.le
  rwa [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at this

/-- Every polynomial `A * (n + 1) ^ D` is eventually bounded by `2 ^ (rootR R n / 2)` for any
`R ≥ 1`. -/
private theorem eventually_poly_le_two_pow_half_rootR {R : ℕ} (hR : 1 ≤ R) (A D : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * (n + 1) ^ D ≤ 2 ^ (rootR R n / 2) := by
  have h2R : 1 ≤ 2 * R := by omega
  have hlt : (1 : ℝ) / ((2 * R : ℕ) : ℝ) < 1 / (R : ℝ) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast (by omega : R < 2 * R)
  have hev := eventually_mul_rpow_le_rpow (α := 1 / ((2 * R : ℕ) : ℝ)) (β := 1 / (R : ℝ))
    (by positivity) hlt (2 * (2 * (R : ℝ) * D + D + A + 2))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn _
  have hr2_ub := (rootR_real_bounds h2R n).2
  have hr_lb := (rootR_real_bounds hR n).1
  have hr_pos := rootR_pos h2R n
  have hbase : n + 1 ≤ 2 * (rootR (2 * R) n) ^ (2 * R) := by
    have h1 := lt_rootR_pow h2R n
    have h2 : 1 ≤ (rootR (2 * R) n) ^ (2 * R) := Nat.one_le_pow _ _ hr_pos
    omega
  have hpowD : (n + 1) ^ D ≤ 2 ^ D * (rootR (2 * R) n) ^ (2 * R * D) := by
    calc (n + 1) ^ D ≤ (2 * (rootR (2 * R) n) ^ (2 * R)) ^ D := Nat.pow_le_pow_left hbase D
      _ = 2 ^ D * ((rootR (2 * R) n) ^ (2 * R)) ^ D := mul_pow _ _ _
      _ = 2 ^ D * (rootR (2 * R) n) ^ (2 * R * D) := by rw [← pow_mul]
  have h2pow : (rootR (2 * R) n) ^ (2 * R * D) ≤ 2 ^ (2 * R * D * rootR (2 * R) n) := by
    calc (rootR (2 * R) n) ^ (2 * R * D)
        ≤ (2 ^ rootR (2 * R) n) ^ (2 * R * D) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
      _ = 2 ^ (2 * R * D * rootR (2 * R) n) := by rw [← pow_mul, mul_comm]
  have hA2 : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  have hexp : A + D + 2 * R * D * rootR (2 * R) n ≤ rootR R n / 2 := by
    have hreal : (2 * (A + D + 2 * R * D * rootR (2 * R) n) + 1 : ℝ) ≤ (rootR R n : ℝ) := by
      have hnp : ((n : ℝ)) ^ (1 / ((2 * R : ℕ) : ℝ)) ≤ ((n : ℝ) + 1) ^ (1 / ((2 * R : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by positivity)
      have hpos1 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / ((2 * R : ℕ) : ℝ)) := by positivity
      have hRn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have hDn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have hAn : (0 : ℝ) ≤ A := Nat.cast_nonneg A
      have h1 : (2 * (A + D + 2 * R * D * rootR (2 * R) n) + 1 : ℝ) ≤
          2 * (2 * (R : ℝ) * D + D + A + 2) * ((n : ℝ) + 1) ^ (1 / ((2 * R : ℕ) : ℝ)) +
          2 * (2 * (R : ℝ) * D + D + A + 2) := by
        nlinarith [mul_nonneg hRn hDn]
      linarith
    have hnat : 2 * (A + D + 2 * R * D * rootR (2 * R) n) + 1 ≤ rootR R n := by
      exact_mod_cast hreal
    omega
  calc A * (n + 1) ^ D ≤ 2 ^ A * (2 ^ D * 2 ^ (2 * R * D * rootR (2 * R) n)) :=
        Nat.mul_le_mul hA2 (hpowD.trans (Nat.mul_le_mul_left _ h2pow))
    _ = 2 ^ (A + D + 2 * R * D * rootR (2 * R) n) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ ≤ 2 ^ (rootR R n / 2) := Nat.pow_le_pow_right (by norm_num) hexp

private theorem poly_eval_le (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem eventually_ceil_eval_le_half_rootR {R : ℕ} (hR : 1 ≤ R) (p : Polynomial ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδR : ((p.natDegree : ℝ)) * δ < 1 / (R : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ ≤ rootR R n / 2 := by
  set Cp : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  have hα : 0 ≤ (p.natDegree : ℝ) * δ := by positivity
  have hev := eventually_mul_rpow_le_rpow hα hδR (2 * ((Cp + 1 : ℝ) ^ δ + 2))
  filter_upwards [hev] with n hn
  have hpe : ((p.eval n : ℕ) : ℝ) ≤ (Cp + 1 : ℝ) * ((n : ℝ) + 1) ^ (p.natDegree : ℝ) := by
    rw [Real.rpow_natCast]
    have hnat : p.eval n ≤ (Cp + 1) * (n + 1) ^ p.natDegree := by
      have hle : p.eval n ≤ Cp * (n + 1) ^ p.natDegree := poly_eval_le p n
      nlinarith [Nat.one_le_pow p.natDegree (n + 1) (Nat.succ_pos n)]
    exact_mod_cast hnat
  have hpow : ((p.eval n : ℕ) : ℝ) ^ δ ≤
      (Cp + 1 : ℝ) ^ δ * ((n : ℝ) + 1) ^ ((p.natDegree : ℝ) * δ) := by
    calc ((p.eval n : ℕ) : ℝ) ^ δ
        ≤ ((Cp + 1 : ℝ) * ((n : ℝ) + 1) ^ (p.natDegree : ℝ)) ^ δ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hpe hδ.le
      _ = (Cp + 1 : ℝ) ^ δ * (((n : ℝ) + 1) ^ (p.natDegree : ℝ)) ^ δ :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (Cp + 1 : ℝ) ^ δ * ((n : ℝ) + 1) ^ ((p.natDegree : ℝ) * δ) := by
          rw [← Real.rpow_mul (by positivity)]
  have hlt : (⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ : ℝ) < ((p.eval n : ℕ) : ℝ) ^ δ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hrb := (rootR_real_bounds hR n).1
  have h2 : (2 * ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + 1 : ℝ) ≤ (rootR R n : ℝ) := by
    have hpos1 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ ((p.natDegree : ℝ) * δ) := by positivity
    have hposC : (0 : ℝ) ≤ (Cp + 1 : ℝ) ^ δ := by positivity
    nlinarith
  have hnat : 2 * ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + 1 ≤ rootR R n := by exact_mod_cast h2
  omega

/-- For any polynomial `p`, constant `c`, and `0 < δ` with `p.natDegree * δ < 1 / R`, a
constant exponent shift `M₁` guarantees that `2 ^ (rootR R n + M₁)` accommodates a replay
transcript of length `p.eval n` together with `p.eval n` witness blocks of length at least
`c * 2 ^ ⌈(p.eval n) ^ δ⌉₊ + c` for every `n : ℕ`. -/
private theorem exists_witness_shift {R : ℕ} (hR : 1 ≤ R) (p : Polynomial ℕ) (c : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδR : ((p.natDegree : ℝ)) * δ < 1 / (R : ℝ)) :
    ∃ M₁ : ℕ, ∀ n : ℕ, p.eval n ≤ 2 ^ (rootR R n + M₁) ∧
      c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c ≤
        (2 ^ (rootR R n + M₁) - p.eval n) / (p.eval n + 1) := by
  set Cp : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  have hceil := eventually_ceil_eval_le_half_rootR hR p hδ hδR
  have hpoly := eventually_poly_le_two_pow_half_rootR hR ((Cp + 1) * (2 * c + 2)) p.natDegree
  have hboth : ∀ᶠ n : ℕ in atTop,
      (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) ≤ 2 ^ rootR R n := by
    filter_upwards [hceil, hpoly] with n hc hp
    have hpe : p.eval n + 1 ≤ (Cp + 1) * (n + 1) ^ p.natDegree := by
      have hle : p.eval n ≤ Cp * (n + 1) ^ p.natDegree := poly_eval_le p n
      have h1 : 1 ≤ (n + 1) ^ p.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos n)
      nlinarith
    have h1 : (p.eval n + 1) * (2 * c + 2) ≤ 2 ^ (rootR R n / 2) :=
      (Nat.mul_le_mul_right _ hpe).trans (by simpa [mul_comm, mul_left_comm, mul_assoc] using hp)
    have h2 : 1 ≤ 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ := Nat.one_le_two_pow
    have h3 : c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1 ≤ (2 * c + 2) * 2 ^ (rootR R n / 2) :=
      (by nlinarith : c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1 ≤
          (2 * c + 2) * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hc))
    calc (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1)
        ≤ ((p.eval n + 1) * (2 * c + 2)) * 2 ^ (rootR R n / 2) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p.eval n + 1) h3
      _ ≤ 2 ^ (rootR R n / 2) * 2 ^ (rootR R n / 2) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (rootR R n / 2 + rootR R n / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ rootR R n := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hboth
  let M₁ : ℕ := (Finset.range N₀).sup fun n =>
    Nat.clog 2 ((p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) + 1)
  refine ⟨M₁, fun n => ?_⟩
  have hmain : (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) ≤
      2 ^ (rootR R n + M₁) := by
    by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    · have hle : Nat.clog 2 ((p.eval n + 1) *
          (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) + 1) ≤ M₁ :=
        Finset.le_sup (f := fun m =>
          Nat.clog 2 ((p.eval m + 1) * (c * 2 ^ ⌈((p.eval m : ℕ) : ℝ) ^ δ⌉₊ + c + 1) + 1))
          (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      have hclog := Nat.le_pow_clog Nat.one_lt_two
        ((p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) + 1)
      have hpow : 2 ^ Nat.clog 2 ((p.eval n + 1) *
          (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) + 1) ≤ 2 ^ (rootR R n + M₁) :=
        Nat.pow_le_pow_right (by norm_num) (hle.trans (Nat.le_add_left _ _))
      omega
  have hple : p.eval n ≤ 2 ^ (rootR R n + M₁) := by
    have : p.eval n + 1 ≤ (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨hple, (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_⟩
  rw [Nat.succ_eq_add_one, mul_comm]
  have : (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c) + p.eval n ≤
      (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1) := by nlinarith
  omega

/-! ### Subexponential oracle replay verifier and `PWithOracle_subset_NSUBEXP` -/

/-- Deterministic replay verifier for a polynomial-time oracle machine against `NSUBEXP` /
`coNSUBEXP` query verifiers `VYes` and `VNo`. A witness `w` consists of the `t = p (|enc a|)`
oracle reply bits followed by `t` equal-length certificate blocks of length
`(w.length - t) / (t + 1)`. -/
private def subexpReplayVerifier {α : Type} (enc : α ↪ List Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    (VYes VNo : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let t := p.eval (enc x.1).length
  let b := (x.2.length - t) / (t + 1)
  let answers := x.2.take t
  decide (machine.replayOutput (enc x.1) answers = [true]) &&
    (List.range t).all fun i =>
      let cfg := machine.replayPrefix (enc x.1) answers i
      if (machine.pendingQuery cfg).isSome then
        let q := machine.pendingRequest cfg
        let cert := (x.2.drop (t + i * b)).take b
        if answers.getD i false then VYes (q, cert) else VNo (q, cert)
      else
        !answers.getD i false

private theorem computableInPolyTime_subexpReplayVerifier {α : Type} (enc : α ↪ List Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    {VYes VNo : List Bool × List Bool → Bool}
    (hYes : ComputableInPolyTime VYes (encProd encBits encBits) encBool)
    (hNo : ComputableInPolyTime VNo (encProd encBits encBits) encBool) :
    ComputableInPolyTime (subexpReplayVerifier enc machine p VYes VNo)
      (encProd enc encBits) encBool := by
  have hEnc : ComputableInPolyTime (fun x : α × List Bool => enc x.1)
      (encProd enc encBits) encBits :=
    (ComputableInPolyTime.of_eq (f := fun a : α => enc a) (encIn := enc) (encOut := encBits)
      fun _ => rfl).comp (.fst enc encBits)
  have ht : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
      (encProd enc encBits) encUnary := by polytime
  have hb : ComputableInPolyTime
      (fun x : α × List Bool => (x.2.length - p.eval (enc x.1).length) /
        (p.eval (enc x.1).length + 1)) (encProd enc encBits) encUnary := by polytime
  have hans : ComputableInPolyTime
      (fun x : α × List Bool => x.2.take (p.eval (enc x.1).length))
      (encProd enc encBits) encBits := by polytime
  have hout : ComputableInPolyTime
      (fun x : α × List Bool =>
        decide (machine.replayOutput (enc x.1) (x.2.take (p.eval (enc x.1).length)) = [true]))
      (encProd enc encBits) encBool := by polytime
  have hstep : ComputableInPolyTime
      (fun z : (α × List Bool) × ℕ =>
        let x := z.1
        let i := z.2
        let t := p.eval (enc x.1).length
        let b := (x.2.length - t) / (t + 1)
        let answers := x.2.take t
        let cfg := machine.replayPrefix (enc x.1) answers i
        if (machine.pendingQuery cfg).isSome then
          let q := machine.pendingRequest cfg
          let cert := (x.2.drop (t + i * b)).take b
          if answers.getD i false then VYes (q, cert) else VNo (q, cert)
        else !answers.getD i false)
      (encProd (encProd enc encBits) encUnary) encBool := by
    have harg : ComputableInPolyTime
        (fun z : (α × List Bool) × ℕ => ((enc z.1.1, z.1.2.take (p.eval (enc z.1.1).length)), z.2))
        (encProd (encProd enc encBits) encUnary) encReplayArgs := by polytime
    have hq := machine.replayPrefix_isQuery_pt.comp harg
    have hreq := machine.replayPrefix_pendingRequest_pt.comp harg
    polytime
  have hall : ComputableInPolyTime
      (fun x : α × List Bool => (List.range (p.eval (enc x.1).length)).all fun i =>
        let t := p.eval (enc x.1).length
        let b := (x.2.length - t) / (t + 1)
        let answers := x.2.take t
        let cfg := machine.replayPrefix (enc x.1) answers i
        if (machine.pendingQuery cfg).isSome then
          let q := machine.pendingRequest cfg
          let cert := (x.2.drop (t + i * b)).take b
          if answers.getD i false then VYes (q, cert) else VNo (q, cert)
        else !answers.getD i false)
      (encProd enc encBits) encBool :=
    ComputableInPolyTime.allWith (encA := encUnary) hstep .id' (by polytime)
  unfold subexpReplayVerifier
  polytime

private theorem drop_take_flatMap_range {t b : ℕ} (cert : ℕ → List Bool)
    (hcert : ∀ i, (cert i).length = b) (pad : List Bool) {i : ℕ} (hi : i < t) :
    ((((List.range t).flatMap cert) ++ pad).drop (i * b)).take b = cert i := by
  have hsplit : List.range t =
      List.range i ++ [i] ++ (List.range (t - (i + 1))).map (· + (i + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk _
      simp only [List.length_range] at hk
      by_cases h1 : k < i
      · simp [List.getElem_append_left, h1]
      · by_cases h2 : k = i
        · subst h2
          simp [List.getElem_append_right]
        · have hlt : i + 1 ≤ k := by omega
          have hle : (List.range i).length ≤ k := by simp; omega
          simp only [List.append_assoc, List.getElem_append_right hle,
            List.length_range, List.cons_append, List.nil_append]
          have hne : k - i ≠ 0 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨j, hj⟩
          simp [hj]; omega
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc, List.append_assoc]
  have hlen : ((List.range i).flatMap cert).length = i * b := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => b) (fun j _ => hcert j),
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  rw [List.drop_left' hlen, List.take_left' (hcert i)]

open Classical in
private theorem mem_imp_exists_subexpReplayVerifier {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {L : Set α} {f : α → Bool} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    {VYes VNo : List Bool × List Bool → Bool} {ℓ : α → ℕ}
    (hL : ∀ a, a ∈ L ↔ f a = true)
    (hout : ∀ a, machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ A)) (p.eval (enc a).length) (enc a)) =
      encBool (f a))
    (hfit : ∀ a, p.eval (enc a).length ≤ ℓ a)
    (hYes : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ A ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VYes (q, w) = true))
    (hNo : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ Aᶜ ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VNo (q, w) = true))
    {a : α} (ha : a ∈ L) :
    ∃ w : List Bool, w.length = ℓ a ∧
      subexpReplayVerifier enc machine p VYes VNo (a, w) = true := by
  classical
  set t := p.eval (enc a).length
  set b := (ℓ a - t) / (t + 1)
  have htb : t + t * b ≤ ℓ a := Nat.add_comm t (t * b) ▸ Nat.add_le_of_le_sub (hfit a)
    ((Nat.mul_le_mul_right b (Nat.le_succ t)).trans (Nat.mul_div_le _ _))
  set ans := machine.oracleReplies (fun q => decide (q ∈ A)) t (enc a)
  have hans_len : ans.length = t := machine.length_oracleReplies _ t (enc a)
  have hcan := (machine.eq_oracleReplies_iff (fun q => decide (q ∈ A)) (enc a) ans).mp
    (hans_len ▸ rfl)
  have hcert_ex : ∀ i : ℕ, ∃ c : List Bool, c.length = b ∧
      (i < t →
        (let cfg := machine.replayPrefix (enc a) ans i
         if (machine.pendingQuery cfg).isSome then
           let q := machine.pendingRequest cfg
           if ans.getD i false then VYes (q, c) else VNo (q, c)
         else !ans.getD i false) = true) := by
    intro i
    by_cases hi : i < t
    · have hci := hcan i (hans_len ▸ hi)
      set cfg := machine.replayPrefix (enc a) ans i
      cases hq : (machine.pendingQuery cfg).isSome
      · exact ⟨List.replicate b false, List.length_replicate, fun _ => by
          simp only [cfg, hq, Bool.false_eq_true, ↓reduceIte] at hci ⊢
          simp only [hci, Bool.not_false]⟩
      · set q := machine.pendingRequest cfg
        have hqlen : q.length ≤ t :=
          (machine.length_pendingRequest_replayPrefix_le (enc a) ans i).trans
            ((Nat.min_le_right _ _).trans hans_len.le)
        simp only [cfg, hq, ↓reduceIte] at hci
        by_cases hmem : q ∈ A
        · obtain ⟨c, hc_len, hc_ok⟩ := (hYes a q hqlen).mp hmem
          exact ⟨c, hc_len, fun _ => by
            simp only [cfg, hq, hci, ↓reduceIte, q, decide_eq_true hmem, hc_ok]⟩
        · obtain ⟨c, hc_len, hc_ok⟩ := (hNo a q hqlen).mp hmem
          exact ⟨c, hc_len, fun _ => by
            simp only [cfg, hq, hci, ↓reduceIte, q, decide_eq_false hmem, Bool.false_eq_true,
              hc_ok]⟩
    · exact ⟨List.replicate b false, List.length_replicate, fun h => (hi h).elim⟩
  choose cert hcert_len hcert_ok using hcert_ex
  let pad := List.replicate (ℓ a - (t + t * b)) false
  let w := ans ++ ((List.range t).flatMap cert ++ pad)
  have hflat_len : ((List.range t).flatMap cert).length = t * b := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => b) (fun j _ => hcert_len j),
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  have hw_len : w.length = ℓ a := by
    simp only [w, pad, List.length_append, hans_len, hflat_len, List.length_replicate]
    omega
  refine ⟨w, hw_len, ?_⟩
  simp only [subexpReplayVerifier, hw_len, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  have htake : w.take (p.eval (enc a).length) = ans := List.take_left' hans_len
  refine ⟨by rw [htake, hout a, (hL a).mp ha]; rfl, fun i hi => ?_⟩
  have hdrop : (w.drop (p.eval (enc a).length +
      i * ((ℓ a - p.eval (enc a).length) / (p.eval (enc a).length + 1)))).take
      ((ℓ a - p.eval (enc a).length) / (p.eval (enc a).length + 1)) = cert i := by
    rw [← List.drop_drop, List.drop_left' hans_len]
    exact drop_take_flatMap_range cert hcert_len pad hi
  rw [htake, hdrop]
  exact hcert_ok i hi

open Classical in
private theorem exists_subexpReplayVerifier_imp_mem {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {L : Set α} {f : α → Bool} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    {VYes VNo : List Bool × List Bool → Bool} {ℓ : α → ℕ}
    (hL : ∀ a, a ∈ L ↔ f a = true)
    (hout : ∀ a, machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ A)) (p.eval (enc a).length) (enc a)) =
      encBool (f a))
    (hfit : ∀ a, p.eval (enc a).length ≤ ℓ a)
    (hYes : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ A ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VYes (q, w) = true))
    (hNo : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ Aᶜ ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VNo (q, w) = true))
    {a : α} (hw : ∃ w : List Bool, w.length = ℓ a ∧
      subexpReplayVerifier enc machine p VYes VNo (a, w) = true) : a ∈ L := by
  classical
  set t := p.eval (enc a).length
  set b := (ℓ a - t) / (t + 1)
  have htb : t + t * b ≤ ℓ a := by
    have h1 : (t + 1) * b ≤ ℓ a - t := Nat.mul_div_le (ℓ a - t) (t + 1)
    have h2 : t * b ≤ (t + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ t)
    have h3 := hfit a
    omega
  rcases hw with ⟨w, hw_len, hV⟩
  simp only [subexpReplayVerifier, hw_len, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hV
  obtain ⟨hrep, hall⟩ := hV
  set ans := w.take t
  have hans_len : ans.length = t := by
    simp only [ans, List.length_take, hw_len]
    exact Nat.min_eq_left (hfit a)
  have hcan : ans = machine.oracleReplies (fun q => decide (q ∈ A)) t (enc a) := by
    rw [← hans_len, machine.eq_oracleReplies_iff]
    intro i hi
    have hi' : i < t := hans_len ▸ hi
    have hstep := hall i hi'
    set cfg := machine.replayPrefix (enc a) ans i
    cases hq : (machine.pendingQuery cfg).isSome
    · simp only [cfg, hq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hstep ⊢
      exact hstep
    · set q := machine.pendingRequest cfg
      set c := (w.drop (t + i * b)).take b
      have hc_len : c.length = b := by
        have hle : t + i * b + b ≤ w.length := by
          have : (i + 1) * b ≤ t * b := Nat.mul_le_mul_right b hi'
          rw [hw_len]; nlinarith
        simp only [c, List.length_take, List.length_drop]; omega
      have hqlen : q.length ≤ t :=
        (machine.length_pendingRequest_replayPrefix_le (enc a) ans i).trans
          ((Nat.min_le_right _ _).trans hans_len.le)
      simp only [cfg, hq, ↓reduceIte] at hstep ⊢
      cases hans_i : ans.getD i false
      · simp only [hans_i, Bool.false_eq_true, ↓reduceIte] at hstep
        have hnot : q ∉ A := (hNo a q hqlen).mpr ⟨c, hc_len, hstep⟩
        exact (decide_eq_false hnot).symm
      · simp only [hans_i, ↓reduceIte] at hstep
        have hmem : q ∈ A := (hYes a q hqlen).mpr ⟨c, hc_len, hstep⟩
        exact (decide_eq_true hmem).symm
  rw [hcan, hout a] at hrep
  exact (hL a).mpr (by cases hf : f a <;> simp [hf, encBool_apply] at hrep ⊢)

private theorem eventually_subexp_verifier_bound {R : ℕ} (hR : 1 ≤ R) {ε : ℝ}
    (hR_lt : (1 : ℝ) / (R : ℝ) < ε) (M₁ cT dT cV dV : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      n + (cT * (n + 1) ^ dT + (rootR R n + M₁ + 1) * 2 ^ (rootR R n + M₁)) +
        cV * (2 * n + 1 + 2 ^ (rootR R n + M₁) + 1) ^ dV ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  have hp1 := eventually_poly_le_two_pow_half_rootR hR (cT + 4) (max dT 1)
  have hdom := eventually_mul_rpow_le_rpow (α := 1 / (R : ℝ)) (β := ε) (by positivity) hR_lt
    ((max dV 2 + 4 : ℕ) + cV + 2 * dV + (max dV 2 + 4 : ℕ) * M₁ + 4)
  filter_upwards [hp1, hdom] with n hp1n hdomn
  set E := rootR R n + M₁
  have hE_le : 2 ^ (rootR R n / 2) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : n + 1 ≤ 2 ^ E :=
    (((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans hp1n).trans
      hE_le
  have h2 : cT * (n + 1) ^ dT ≤ 2 ^ E :=
    ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))).trans
      hp1n).trans hE_le
  have h3 : (E + 1) * 2 ^ E ≤ 2 ^ (2 * E + 1) := by
    calc (E + 1) * 2 ^ E ≤ 2 ^ (E + 1) * 2 ^ E := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * E + 1) := by rw [← pow_add]; ring_nf
  have h4 : 2 * n + 1 + 2 ^ E + 1 ≤ 4 * 2 ^ E := by omega
  have h5 : cV * (2 * n + 1 + 2 ^ E + 1) ^ dV ≤ 2 ^ (cV + 2 * dV + dV * E) := by
    calc cV * (2 * n + 1 + 2 ^ E + 1) ^ dV
        ≤ 2 ^ cV * (4 * 2 ^ E) ^ dV :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h4 dV)
      _ = 2 ^ cV * (2 ^ (2 * dV) * 2 ^ (dV * E)) := by
          rw [mul_pow, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, mul_comm E dV]
      _ = 2 ^ (cV + 2 * dV + dV * E) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
  have h6 : n + (cT * (n + 1) ^ dT + (E + 1) * 2 ^ E) + cV * (2 * n + 1 + 2 ^ E + 1) ^ dV ≤
      2 ^ (cV + 2 * dV + (max dV 2 + 1) * E + 4) := by
    set K := cV + 2 * dV + (max dV 2 + 1) * E + 1
    have hpow (x : ℕ) (hx : x ≤ K) : 2 ^ x ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hx
    have hE_K : E ≤ K := by dsimp only [K]; nlinarith [le_max_right dV 2]
    have ha := (Nat.le_succ n |>.trans h1).trans (hpow E hE_K)
    have hb := h2.trans (hpow E hE_K)
    have hc := h3.trans (hpow (2 * E + 1) (by dsimp only [K]; nlinarith [le_max_right dV 2]))
    have hd := h5.trans (hpow (cV + 2 * dV + dV * E)
      (by dsimp only [K]; nlinarith [le_max_left dV 2]))
    have hsum : 4 * 2 ^ K ≤ 2 ^ (cV + 2 * dV + (max dV 2 + 1) * E + 4) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hexp_le : cV + 2 * dV + (max dV 2 + 1) * E + 4 ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
    have hrub := (rootR_real_bounds hR n).2
    have hnp : (n : ℝ) ^ (1 / (R : ℝ)) ≤ ((n : ℝ) + 1) ^ (1 / (R : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by positivity)
    have hreal : (cV + 2 * dV + (max dV 2 + 1) * E + 4 : ℝ) ≤ (n : ℝ) ^ ε := by
      have hpos1 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / (R : ℝ)) := by positivity
      have hEcast : (E : ℝ) = (rootR R n : ℝ) + (M₁ : ℝ) := by exact_mod_cast rfl
      push_cast at hdomn ⊢
      have hEr : (E : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / (R : ℝ)) + 1 + (M₁ : ℝ) := by linarith
      have hEmul := mul_le_mul_of_nonneg_left hEr (show (0 : ℝ) ≤ max (dV : ℝ) 2 + 1 by positivity)
      have hM1mul : (max (dV : ℝ) 2 + 1) * (M₁ : ℝ) ≤ (max (dV : ℝ) 2 + 4) * (M₁ : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M₁)
      have hCmul : (max (dV : ℝ) 2 + 1) * ((n : ℝ) + 1) ^ (1 / (R : ℝ)) ≤
          ((max (dV : ℝ) 2 + 4) + cV + 2 * dV + (max (dV : ℝ) 2 + 4) * M₁ + 4) *
            ((n : ℝ) + 1) ^ (1 / (R : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (by linarith [show (0 : ℝ) ≤ cV + 2 * dV + (max (dV : ℝ) 2 + 4) * M₁ by positivity]) hpos1
      linarith
    exact Nat.le_ceil _ |>.trans' (by exact_mod_cast hreal.trans (Nat.le_ceil _))
  exact h6.trans (Nat.pow_le_pow_right (by norm_num) hexp_le)

/-- **`P^(NSUBEXP ∩ coNSUBEXP) ⊆ NSUBEXP`**: if an oracle language `A` and its complement `Aᶜ`
both lie in `NSUBEXP encBits`, then every language decidable in polynomial time with oracle `A`
lies in `NSUBEXP enc`, for every instance encoding `enc`. -/
theorem PWithOracle_subset_NSUBEXP {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    (hA : A ∈ NSUBEXP encBits) (hAc : Aᶜ ∈ NSUBEXP encBits) :
    PWithOracle A enc ⊆ NSUBEXP enc := by
  classical
  rintro L ⟨f, hf, hL⟩
  obtain ⟨k, m, machine, p, hout⟩ := hf.exists_replayOutput
  rw [mem_NSUBEXP_iff]
  intro ε hε
  let R : ℕ := ⌈2 / ε⌉₊ + 1
  have hR : 1 ≤ R := Nat.succ_pos _
  have hR_lt : (1 : ℝ) / (R : ℝ) < ε := by
    have h1 : 2 / ε < (R : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
    have h2 : 2 < (R : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let δ : ℝ := 1 / (2 * ((p.natDegree : ℝ) + 1) * (R : ℝ))
  have hδ : 0 < δ := by positivity
  have hδR : (p.natDegree : ℝ) * δ < 1 / (R : ℝ) := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < R by positivity]
  obtain ⟨VYes, cYes, hVYesO, hVYes⟩ := exists_verifier_of_mem_NTIME (mem_NSUBEXP_iff.mp hA δ hδ)
  obtain ⟨VNo, cNo, hVNoO, hVNo⟩ := exists_verifier_of_mem_NTIME (mem_NSUBEXP_iff.mp hAc δ hδ)
  obtain ⟨M₁, hM₁⟩ := exists_witness_shift hR p (max cYes cNo) hδ hδR
  let expFn (a : α) : ℕ := rootR R (enc a).length + M₁
  have hexp_pt : ComputableInPolyTime expFn enc encUnary := by
    have hrt := (computableInPolyTime_rootR R).comp
      (ComputableInPolyTime.length_bits.comp (.of_eq (f := fun a => enc a) fun _ => rfl))
    polytime
  obtain ⟨Texp, Sexp, hTexp, _, hexpO⟩ := hexp_pt.exists_computableInO
  have hℓO := ComputableInO.unary_two_pow.comp hexpO
  have hV_pt := computableInPolyTime_subexpReplayVerifier enc machine p
    (hVYesO.computableInPolyTime (by growth_poly) (by growth_poly))
    (hVNoO.computableInPolyTime (by growth_poly) (by growth_poly))
  obtain ⟨TV, _, hTV, _, hVO⟩ := hV_pt.exists_computableInO
  obtain ⟨cT, dT, hTexp_le⟩ := hTexp.exists_le
  obtain ⟨cV, dV, hTV_le⟩ := hTV.exists_le
  have hblk (c : ℕ) (hc : c ≤ max cYes cNo) (x : α) (q : List Bool)
      (hq : q.length ≤ p.eval (enc x).length) :
      c * 2 ^ ⌈(q.length : ℝ) ^ δ⌉₊ + c ≤
        (2 ^ expFn x - p.eval (enc x).length) / (p.eval (enc x).length + 1) :=
    (Nat.add_le_add (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by norm_num)
      (Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq) hδ.le))))
      hc).trans (hM₁ _).2
  have hYes' x q hq := hVYes q _ (hblk cYes (le_max_left _ _) x q hq)
  have hNo' x q hq := hVNo q _ (hblk cNo (le_max_right _ _) x q hq)
  have hL_eq : L = {a | ∃ w : List Bool, w.length = 2 ^ expFn a ∧
      subexpReplayVerifier enc machine p VYes VNo (a, w) = true} := Set.ext fun a =>
    ⟨mem_imp_exists_subexpReplayVerifier machine p hL hout (fun x => (hM₁ _).1) hYes' hNo',
      exists_subexpReplayVerifier_imp_mem machine p hL hout (fun x => (hM₁ _).1) hYes' hNo'⟩
  rw [hL_eq]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (eventually_subexp_verifier_bound hR hR_lt M₁ cT dT cV dV)
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := M₀) (C₀ := 1) hℓO hVO fun a w hbig hw => ?_
  have h1 := hTexp_le a
  have h2 := hTV_le (a, w)
  rw [length_encProd, encBits_apply, hw] at h2
  have h3 := hM₀ (enc a).length hbig
  dsimp only [expFn] at h1 h2 ⊢
  omega

/-! ### Hierarchy separation `¬ (NEXP ⊆ NSUBEXP)` -/

/-- **`NEXP` is not contained in `NSUBEXP`** on bit strings: evaluating `NSUBEXP` at `ε = 1`
places `NSUBEXP encBits ⊆ NTIME encBits (2 ^ ·)`, while the exponential lazy diagonal
`expLazyDiagonal 1` lies in `NE ⊆ NEXP` and outside `NTIME (2 ^ ·)`. -/
theorem not_NEXP_subset_NSUBEXP : ¬ (NEXP encBits ⊆ NSUBEXP encBits) := by
  intro hsub
  obtain ⟨H, hH_NE, hH_not⟩ := exists_mem_NE_notMem_NTIME_two_pow 1
  have hH_NSUB : H ∈ NSUBEXP encBits := hsub (NE_subset_NEXP hH_NE)
  have hH_t1 : H ∈ NTIME encBits fun n => 2 ^ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ :=
    mem_NSUBEXP_iff.mp hH_NSUB 1 one_pos
  have heq : (fun n : ℕ => 2 ^ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊) = fun n => 2 ^ (1 * n) := by
    funext n
    simp [Real.rpow_one, Nat.ceil_natCast]
  rw [heq] at hH_t1
  exact hH_not hH_t1

end Cslib.Complexity

/-! ### Kabanets–Impagliazzo `NEXP` lower-bound collapses -/

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean _root_.Turing.MultiTapeTM

/-- Under `NEXP ⊆ P/poly`, every language in `NEXP` is polynomial-time Turing reducible to the
bit graph of the 0/1 permanent, combining `NEXP ⊆ P/poly ⇒ NEXP = MA`, `MA ⊆ Σ₂ᵖ ⊆ PH`, and
Toda + Valiant (`PH ⊆ P^{bitGraph ZeroOnePermanent}`). -/
private theorem NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    NEXP encBits ⊆ PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits := by
  rw [NEXP_eq_MA_of_NEXP_subset_PPoly hN encBits]
  exact (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2)).trans
    PH_subset_PWithOracle_bitGraph_zeroOnePermanent

/-- **Kabanets–Impagliazzo `NEXP` lower bound from `bitGraph ZeroOnePermanent ∈ NP ∩ coNP`**:
if the bit graph of the 0/1 permanent belongs to `NP ∩ coNP`, then `NEXP ⊄ P/poly`. -/
theorem exists_NEXP_notMem_PPoly_of_bitGraph_mem_NP_inter_coNP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits ∩ coNP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  have hsub : NEXP encBits ⊆ NP encBits :=
    (NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly h).trans
      (PWithOracle_subset_NP hperm.1 hperm.2)
  exact not_NEXP_subset_NP hsub

/-- **Kabanets–Impagliazzo `NEXP` lower bound from
`bitGraph ZeroOnePermanent ∈ NSUBEXP ∩ coNSUBEXP`**:
if both the bit graph of the 0/1 permanent and its complement belong to `NSUBEXP`, then
`NEXP ⊄ P/poly`. -/
theorem exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
    (hperm : bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits)
    (hperm_c : (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  by_contra h
  push Not at h
  have hsub : NEXP encBits ⊆ NSUBEXP encBits :=
    (NEXP_subset_PWithOracle_bitGraph_of_NEXP_subset_PPoly h).trans
      (PWithOracle_subset_NSUBEXP hperm hperm_c)
  exact not_NEXP_subset_NSUBEXP hsub

/-- **Abstract Kabanets–Impagliazzo disjunction**: whenever hypotheses `H` and `P` together place
`bitGraph encBoolTable ZeroOnePermanent` and its complement in `NSUBEXP`, `H` implies either
`NEXP ⊄ P/poly` or `¬ P`. -/
theorem exists_NEXP_notMem_PPoly_or_not_of_bitGraph_mem_NSUBEXP {H P : Prop}
    (hbridge : H → P →
      bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits ∧
        (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits)
    (hH : H) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨ ¬ P := by
  by_cases hP : P
  · obtain ⟨h1, h2⟩ := hbridge hH hP
    exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP h1 h2)
  · exact Or.inr hP

/-! ### Non-vacuity checks -/

-- Non-vacuity check 1: `PWithOracle_subset_NSUBEXP` applies to the concrete oracle `∅`, which
-- lies in `P ⊆ SUBEXP ⊆ NSUBEXP` together with its complement `Set.univ`.
private example : PWithOracle (∅ : Set (List Bool)) encBits ⊆ NSUBEXP encBits := by
  have hP_sub : ∀ {S : Set (List Bool)}, S ∈ P encBits → S ∈ NSUBEXP encBits := fun hS =>
    SUBEXP_subset_NSUBEXP <| mem_SUBEXP_iff.mpr fun ε hε => by
      obtain ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.mp hS
      refine DTIME_mono_of_eventually_le ?_ hk
      let R : ℕ := ⌈2 / ε⌉₊ + 1
      have hR : 1 ≤ R := Nat.succ_pos _
      have hR_lt : (1 : ℝ) / (R : ℝ) < ε := by
        have h1 : 2 / ε < (R : ℝ) :=
          lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
        have h2 : 1 / (R : ℝ) < ε / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have := (div_lt_iff₀ hε).mp h1
          linarith
        linarith
      filter_upwards [Cslib.Complexity.eventually_subexp_verifier_bound hR hR_lt 0 1 k 0 0]
        with n hn
      have h1 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      omega
  exact PWithOracle_subset_NSUBEXP (hP_sub empty_mem_P) (hP_sub (by simpa using univ_mem_P))

-- Non-vacuity check 2: `expLazyDiagonal 1` concretely separates `NEXP` from `NSUBEXP`.
private example :
    expLazyDiagonal 1 ∈ NEXP encBits ∧ expLazyDiagonal 1 ∉ NSUBEXP encBits := by
  refine ⟨NE_subset_NEXP (Set.mem_iUnion.mpr ⟨_, expLazyDiagonal_mem_NTIME 1⟩), fun h => ?_⟩
  have h1 := mem_NSUBEXP_iff.mp h 1 one_pos
  have heq : (fun n : ℕ => 2 ^ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊) = fun n => 2 ^ (1 * n) := by
    funext n
    simp [Real.rpow_one, Nat.ceil_natCast]
  exact expLazyDiagonal_notMem_NTIME 1 (heq ▸ h1)

-- Non-vacuity check 3: `exists_NEXP_notMem_PPoly_or_not_of_bitGraph_mem_NSUBEXP` is callable
-- with a concrete bridge hypothesis (`H = True`, `P = (bitGraph ∈ NSUBEXP ∧ compl ∈ NSUBEXP)`).
private example :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits ∧
        (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits) :=
  exists_NEXP_notMem_PPoly_or_not_of_bitGraph_mem_NSUBEXP (fun _ h => h) trivial

end Cslib.Circuits.Arithmetic
