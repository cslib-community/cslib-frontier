/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.CNF.BranchedSparseCNFCounter.Certificates
import CslibFrontier.Computability.Complexity.FineGrained.CountingScaleBounds
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-system `2 ^ {O_k(interpolationScale N)}` runtime bound for `branchedPolyCertificate`

This module defines the Proposition 5.3 per-branch polylogarithmic-incidence runtime hypothesis
`BranchPolylogTimeBound`, establishes the incidence/width and heavy-variable count bounds on
compiled sparse systems (`heavyVarList_length_le_div_sqrt_clog`), provides reusable subexponential
polynomial-plus-`2 ^ (A * X)` arithmetic helpers, and proves `polySys_time_bound_of_branchPolylog`,
following [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (§5.4–5.5, §6.3–6.4).

## Main definitions

* `Cslib.Complexity.BranchedSparseCNFCounter.BranchPolylogTimeBound`: Proposition 5.3 per-branch
  subexponential runtime contract on `cBranch`.

## Main results

* `Cslib.Complexity.BranchedSparseCNFCounter.heavyVarList_length_le_div_sqrt_clog`: heavy-variable
  branching list length bound `≤ N / √⌈log₂ N⌉` for top-feasible `mkPaperSparseInput` instances.
* `Cslib.Complexity.BranchedSparseCNFCounter.polySys_time_bound_of_branchPolylog`:
  `2 ^ {O_k(interpolationScale N)}` runtime bound for `branchedPolyCertificate` on compiled sparse
  systems produced along the Section 6.3 fast path.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.4 (Proposition 5.3,
  pp. 37–38), §5.5 (Theorem 2.2, pp. 38–39), §6.3–6.4 (pp. 43–44).
-/

public section

namespace Cslib.Complexity.BranchedSparseCNFCounter

open Finset Cslib.BitString Cslib.Complexity.SparseCNFLeafCounter
open Cslib.Complexity.SubexponentialSAT Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
open Cslib.GenericRAM Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.ClauseSet.Sparsification
open Turing.MultiTapeTM

/-! ### 1. Proposition 5.3 Per-Branch Runtime Hypothesis -/

/-- **Proposition 5.3 per-branch subexponential runtime hypothesis (`BranchPolylogTimeBound`)**:
for every degree cap `k_deg`, polylogarithmic exponent `β`, and prefactor `C_inc`, above a constant
threshold `N₀_br`, every feasible reduced branch `(n', sys')` with `sysMaxDegree sys' ≤ k_deg`,
`sys'.length ≤ C_inc * n'`, and neutral-augmented incidence and scope width
`≤ C_inc * ⌈log₂ n'⌉ ^ β` runs in at most
`C_br * (|enc (n', sys')| + 1) ^ d_br * 2 ^ (A_br * interpolationScale n')` steps. -/
@[expose] def BranchPolylogTimeBound (N₀_branch : ℕ) {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat) : Prop :=
  ∀ k_deg β C_inc : ℕ, ∃ N₀_br C_br d_br A_br : ℕ,
    ∀ n' : ℕ, ∀ sys' : List (List (List ℕ)),
      checkBranchFeasible N₀_branch (n', sys') = true → N₀_br ≤ n' →
      sysMaxDegree sys' ≤ k_deg →
      sys'.length ≤ C_inc * n' →
      branchMaxFactorIncidence n' sys' ≤ C_inc * Nat.clog 2 n' ^ β →
      branchMaxFactorWidth n' sys' ≤ C_inc * Nat.clog 2 n' ^ β →
      (cBranch.time (prepareBranchEvalInput (n', sys')) : ℝ) ≤
        (C_br : ℝ) *
          ((encProd encUnary encSparseSystem (n', sys')).length + 1 : ℝ) ^
            d_br *
          (2 : ℝ) ^ ((A_br : ℝ) * interpolationScale n')

/-! ### 2. Incidence, Heavy-Variable Count, and Subexponential Arithmetic Helpers -/

private theorem scopeWidthOn_le_mul (N k maxTerms : ℕ) (eq : List (List ℕ))
    (hlen : eq.length ≤ maxTerms) (hdeg : ∀ m ∈ eq, m.length ≤ k) :
    scopeWidthOn N eq ≤ maxTerms * k := by
  have hcount := (List.nodup_range (n := N)).card_eq_countP
    (P := fun u => eq.any fun m => decide (u ∈ m))
  simp only [Bool.decide_eq_true] at hcount
  rw [scopeWidthOn, ← hcount]
  calc
    _ ≤ (eq.flatMap id).toFinset.card := Finset.card_le_card fun u hu => by
      simpa only [List.mem_toFinset, List.mem_flatMap, id_eq, List.any_eq_true,
        decide_eq_true_eq] using (Finset.mem_filter.mp hu).2
    _ ≤ (eq.flatMap id).length := List.toFinset_card_le _
    _ ≤ eq.length * k := List.length_flatMap_le hdeg
    _ ≤ maxTerms * k := Nat.mul_le_mul_right k hlen

private theorem compiled_system_incidence_bounds (k C_B β_B : ℕ) :
    ∃ C_inc : ℕ, 12 ≤ C_inc ∧ ∀ {N m B : ℕ} {sys : List (List (List ℕ))},
      2 ≤ N → B ≤ C_B * Nat.clog 2 N ^ β_B → m ≤ B * N →
      IsCompiledSparseSystem k N (6 * N) (initialRowWeightBound B m * 2 ^ k) sys →
      let inp := mkPaperSparseInput N k sys
      inp.params.heavyThreshold + 1 ≤ C_inc * Nat.clog 2 N ^ (2 * β_B + 4) ∧
        branchMaxFactorWidth N sys ≤ C_inc * Nat.clog 2 N ^ (2 * β_B + 4) := by
  set K_W := CNF.initialRowWeightCoeff C_B β_B
  set K_T := k * 2 ^ k * K_W
  set C_inc := 6 * K_T + 12
  refine ⟨C_inc, by dsimp only [C_inc]; omega, fun {N m B sys} hN2 hB hm hsys => ?_⟩
  set lam := Nat.clog 2 N
  have hlam1 : 1 ≤ lam := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 0 < N)
  have hcz : ¬ Nat.clog 2 N = 0 := by omega
  have hW_le : initialRowWeightBound B m ≤ K_W * lam ^ (2 * β_B + 3) :=
    CNF.initialRowWeightBound_le_mul_pow_clog hN2 hm hB
  set T := initialRowWeightBound B m * 2 ^ k * k
  have hsc_all : ∀ eq ∈ sys, scopeWidthOn N eq ≤ T := fun eq heq =>
    scopeWidthOn_le_mul N k (initialRowWeightBound B m * 2 ^ k) eq (hsys.2 eq heq).2.1
      fun mon hmon => ((hsys.2 eq heq).2.2 mon hmon).1
  have hT_le : T ≤ K_T * lam ^ (2 * β_B + 3) := ((Nat.mul_le_mul_left (k * 2 ^ k) hW_le).trans_eq'
    (by dsimp only [T]; ring)).trans_eq (mul_assoc _ _ _).symm
  have hpow1 : 1 ≤ lam ^ (2 * β_B + 4) := Nat.one_le_pow _ lam hlam1
  have hpow_step : lam ^ (2 * β_B + 3) ≤ lam ^ (2 * β_B + 4) :=
    Nat.pow_le_pow_right hlam1 (by omega)
  have hw_le : branchMaxFactorWidth N sys ≤ C_inc * lam ^ (2 * β_B + 4) := by
    refine (List.max_le_iff (by simp)).mpr (List.forall_mem_cons.mpr
      ⟨Nat.mul_pos (by dsimp only [C_inc]; omega) hpow1, List.forall_mem_map.mpr fun eq heq => ?_⟩)
    exact ((hsc_all eq heq).trans (hT_le.trans (Nat.mul_le_mul_left _ hpow_step))).trans
      (Nat.mul_le_mul_right _ (by dsimp only [C_inc]; omega))
  have hsum_le : (sys.map (scopeWidthOn N)).sum ≤ (6 * T) * N :=
    (List.sum_le_length_nsmul _ T (by simpa only [List.forall_mem_map] using hsc_all)).trans <| by
      rw [List.length_map, smul_eq_mul]; exact (Nat.mul_le_mul_right T hsys.1).trans_eq (by ring)
  set M := branchAugmentedIncidence N sys
  have hdiv_M : (M + N - 1) / N ≤ 6 * T + 2 :=
    Nat.div_le_of_le_mul ((Nat.sub_le (M + N) 1).trans
      (calc (sys.map (scopeWidthOn N)).sum + N + N
          ≤ (6 * T) * N + N + N := Nat.add_le_add_right (Nat.add_le_add_right hsum_le N) N
        _ = N * (6 * T + 2) := by ring))
  have hcut_le : ParameterCheck.heavyIncidenceCutoff M N ≤ (6 * T + 2) * lam := by
    unfold ParameterCheck.heavyIncidenceCutoff; simp only [hcz, ↓reduceIte]
    have hsq : (lam - 1).sqrt + 1 ≤ lam := by have := Nat.sqrt_le_self (lam - 1); omega
    exact Nat.mul_le_mul hdiv_M hsq
  have hp3 : 1 ≤ lam ^ (2 * β_B + 3) := Nat.one_le_pow _ lam hlam1
  have h6T : (6 * T + 2) * lam ≤ (6 * K_T + 2) * lam ^ (2 * β_B + 4) := by
    have h1 : 6 * T + 2 ≤ (6 * K_T + 2) * lam ^ (2 * β_B + 3) := by linarith
    exact (Nat.mul_le_mul_right lam h1).trans_eq (by rw [mul_assoc, ← pow_succ])
  have hb0_le : max 1 (ParameterCheck.heavyIncidenceCutoff M N) + 1 ≤
      C_inc * lam ^ (2 * β_B + 4) :=
    (Nat.add_le_add_right (max_le (hlam1.trans (Nat.le_mul_of_pos_left _ (by omega))) hcut_le)
      1).trans ((Nat.add_le_add h6T (by omega : 1 ≤ 10 * lam ^ (2 * β_B + 4))).trans_eq
        (by dsimp only [C_inc]; ring))
  exact ⟨hb0_le, hw_le⟩

/-- For `N ≥ 3` and a top-feasible paper sparse input `inp = mkPaperSparseInput N k sys`,
its branching divisor is at least `2` and its heavy-variable list has length at most
`N / (Nat.clog 2 N).sqrt`. -/
theorem heavyVarList_length_le_div_sqrt_clog {N k N₀_top : ℕ} {sys : List (List (List ℕ))}
    (hN : 3 ≤ N) (htop : checkTopFeasible N₀_top (mkPaperSparseInput N k sys) = true) :
    2 ≤ (mkPaperSparseInput N k sys).params.branchDiv ∧
      (HeavyBranchFold.heavyVarList N (mkPaperSparseInput N k sys).params.heavyThreshold
        sys).length ≤ N / (Nat.clog 2 N).sqrt := by
  set lam := Nat.clog 2 N
  have hlam2 : 2 ≤ lam := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 1 < N)
  have hs_eq : (mkPaperSparseInput N k sys).params.branchDiv = (lam - 1).sqrt + 1 := by
    change max 1 (ParameterCheck.heavyIncidenceCutoff 1 N) = _
    rw [ParameterCheck.heavyIncidenceCutoff, ite_eq_right (by omega), Nat.add_sub_cancel_left,
      Nat.div_self (by omega), one_mul]
    exact Nat.max_eq_right (Nat.le_add_left 1 _)
  have hs2 : 2 ≤ (mkPaperSparseInput N k sys).params.branchDiv :=
    hs_eq ▸ Nat.add_le_add_right (Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ lam - 1)) 1
  have hsqrt_le_s : lam.sqrt ≤ (mkPaperSparseInput N k sys).params.branchDiv := by
    rw [hs_eq]
    have h2 := Nat.lt_succ_sqrt (lam - 1); simp only [Nat.succ_eq_add_one] at h2
    exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr
      ((by omega : lam ≤ ((lam - 1).sqrt + 1) * ((lam - 1).sqrt + 1)).trans_lt
        (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))))
  exact ⟨hs2, (checkTopFeasible_eq_true_iff.mp htop).2.2.2.2.2.trans
    (Nat.div_le_div_left hsqrt_le_s (Nat.sqrt_pos.mpr (by omega)))⟩

/-- Absorbs `+ 1` into a polynomial bound `C * (L + 1) ^ d`. -/
theorem add_one_le_succ_mul_pow {a C L d : ℕ} (h : a ≤ C * (L + 1) ^ d) :
    a + 1 ≤ (C + 1) * (L + 1) ^ d := by
  rw [Nat.add_one_mul]
  exact Nat.add_le_add h (Nat.one_le_pow d (L + 1) (Nat.succ_pos L))

/-- Composes a polynomial bound on `len + 1` with an outer polynomial bound `C * (len + 1) ^ d`. -/
theorem comp_nat_poly_le {len C_l L d_l d d_all C : ℕ}
    (hM : len + 1 ≤ (C_l + 1) * (L + 1) ^ d_l) (hd : d ≤ d_all) :
    C * (len + 1) ^ d ≤ C * (C_l + 1) ^ d_all * (L + 1) ^ (d_l * d_all) := by
  have hpow : (len + 1) ^ d ≤ (C_l + 1) ^ d_all * (L + 1) ^ (d_l * d_all) :=
    ((Nat.pow_le_pow_right (Nat.succ_pos len) hd).trans
      (Nat.pow_le_pow_left hM d_all)).trans_eq (by rw [mul_pow, ← pow_mul])
  exact (Nat.mul_le_mul_left C hpow).trans_eq (mul_assoc _ _ _).symm

/-- Lifts a natural polynomial bound into a real subexponential bound
`C * (L + 1) ^ d_max * 2 ^ (A * X)`. -/
theorem nat_poly_le_subexp {t C L d d_max : ℕ} {A X : ℝ}
    (ht : t ≤ C * (L + 1) ^ d) (hd : d ≤ d_max) (hA : 0 ≤ A) (hX : 0 ≤ X) :
    (t : ℝ) ≤ (C : ℝ) * (L + 1 : ℝ) ^ d_max * (2 : ℝ) ^ (A * X) := by
  have hc : (t : ℝ) ≤ (C : ℝ) * (L + 1 : ℝ) ^ d_max := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos L) hd))
  exact (hc.trans_eq (mul_one _).symm).trans
    (mul_le_mul_of_nonneg_left (Real.one_le_rpow one_le_two (mul_nonneg hA hX)) (by positivity))

private theorem ceil_subexp_le {C L d d_max : ℕ} {A X : ℝ}
    (hd : d ≤ d_max) (hA : 0 ≤ A) (hX : 0 ≤ X) :
    (⌈((C : ℕ) : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ (A * X)⌉₊ : ℝ) ≤
      ((C + 1 : ℕ) : ℝ) * (L + 1 : ℝ) ^ d_max * (2 : ℝ) ^ (A * X) := by
  have hbase : (1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast Nat.succ_pos L
  have hd_le : (L + 1 : ℝ) ^ d ≤ (L + 1 : ℝ) ^ d_max := pow_le_pow_right₀ hbase hd
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ (A * X) := Real.one_le_rpow one_le_two (mul_nonneg hA hX)
  have hceil := (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ ((C : ℕ) : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ (A * X))).le
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg C)) (zero_le_one.trans htwo)
  cast_nlinarith [one_le_pow₀ hbase (n := d_max)]

/-- Combines a polynomial term and a ceiling of a subexponential term under one envelope. -/
theorem add_ceil_subexp_le {t C₁ L d₁ d C₂ d₂ : ℕ} {A X : ℝ}
    (ht : t ≤ C₁ * (L + 1) ^ d₁) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) (hA : 0 ≤ A) (hX : 0 ≤ X) :
    ((t + ⌈((C₂ : ℕ) : ℝ) * (L + 1 : ℝ) ^ d₂ * (2 : ℝ) ^ (A * X)⌉₊ : ℕ) : ℝ) ≤
      ((C₁ + C₂ + 1 : ℕ) : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ (A * X) := by
  rw [Nat.cast_add]
  exact (add_le_add (nat_poly_le_subexp ht hd₁ hA hX)
    (ceil_subexp_le (C := C₂) (L := L) hd₂ hA hX)).trans_eq (by push_cast; ring)

/-- Multiplies a `c * 2 ^ (A₁ * X)` factor by a `C₂ * (L + 1) ^ d * 2 ^ (A₂ * X)` bound. -/
theorem subexp_mul_rpow {a b : ℝ} {c C₂ L d : ℕ} {A₁ A₂ A X : ℝ}
    (ha : a ≤ (c : ℝ) * (2 : ℝ) ^ (A₁ * X))
    (hb : b ≤ (C₂ : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ (A₂ * X))
    (hA : A₁ + A₂ = A) (hb0 : 0 ≤ b) :
    a * b ≤ ((c * C₂ : ℕ) : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ (A * X) :=
  calc a * b
      ≤ ((c : ℝ) * (2 : ℝ) ^ (A₁ * X)) *
          ((C₂ : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ (A₂ * X)) :=
        mul_le_mul ha hb hb0 (by positivity)
    _ = ((c * C₂ : ℕ) : ℝ) * (L + 1 : ℝ) ^ d * ((2 : ℝ) ^ (A₁ * X) * (2 : ℝ) ^ (A₂ * X)) := by
        push_cast; ring
    _ = ((c * C₂ : ℕ) : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ (A * X) := by
        rw [← Real.rpow_add two_pos, ← add_mul, hA]

/-- Adds two subexponential bounds sharing degree `d` and exponent `A`. -/
theorem subexp_add_le {a b : ℝ} {C₁ C₂ C L d : ℕ} {A : ℝ}
    (ha : a ≤ (C₁ : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ A)
    (hb : b ≤ (C₂ : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ A)
    (hC : C₁ + C₂ ≤ C) :
    a + b ≤ (C : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ A :=
  calc a + b
      ≤ ((C₁ : ℝ) + (C₂ : ℝ)) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ A := by
        rw [add_mul, add_mul]; exact add_le_add ha hb
    _ ≤ (C : ℝ) * (L + 1 : ℝ) ^ d * (2 : ℝ) ^ A := by gcongr; exact_mod_cast hC

/-! ### 3. Per-System `2 ^ {O_k(interpolationScale N)}` Bound -/

/-- **Per-system `2 ^ {O_k(interpolationScale N)}` runtime bound for `branchedPolyCertificate`**:
under `BranchPolylogTimeBound`, above a threshold `N_sys ≥ 16384`, `branchedPolyCertificate`
evaluates every compiled sparse system produced along the Section 6.3 fast path in time
`C_sys * (|enc (N, sys)| + 1) ^ d_sys * 2 ^ (A_sys * interpolationScale N)`. -/
theorem polySys_time_bound_of_branchPolylog (k N₀_top N₀_branch : ℕ)
    {branchEval : BranchEvalInput → ℕ}
    (cBranch : NativeCertificate branchEval encBranchEvalInput encNat)
    (hbound : ∀ n' eqs', checkBranchFeasible N₀_branch (n', eqs') = true →
      branchEval (prepareBranchEvalInput (n', eqs')) ≤ 2 ^ n')
    (hbr_time : BranchPolylogTimeBound N₀_branch cBranch) :
    ∃ N_sys C_sys d_sys A_sys : ℕ, 16384 ≤ N_sys ∧
      ∀ {N m : ℕ} {sys : List (List (List ℕ))},
        N_sys ≤ N → m ≤ leafDensityRatio k N * N →
        IsCompiledSparseSystem k N (6 * N)
          (initialRowWeightBound (leafDensityRatio k N) m * 2 ^ k) sys →
        ((branchedPolyCertificate k N₀_top N₀_branch cBranch hbound).time (N, sys) : ℝ) ≤
          (C_sys : ℝ) * ((encProd encUnary encSparseSystem (N, sys)).length + 1 : ℝ) ^ d_sys *
            (2 : ℝ) ^ ((A_sys : ℝ) * interpolationScale N) := by
  obtain ⟨C_B, hCB⟩ := exists_leafDensityRatio_le_mul_clog_pow k
  set β_B := 2 * (max 2 k - 1)
  obtain ⟨C_inc, hCinc12, hInc⟩ := compiled_system_incidence_bounds k C_B β_B
  set α_inc := 2 * β_B + 4
  set β₀ := 2 * α_inc + 1
  obtain ⟨N₁, _, hBranchOk⟩ :=
    exists_threshold_checkBranchFeasible_eq_true N₀_branch (β₀ := β₀) (Nat.succ_pos _)
  obtain ⟨N₀_br, C_br, d_br, A_br, hBrT⟩ := hbr_time k (2 * α_inc) C_inc
  obtain ⟨C_g, d_g, hGuardT⟩ := exists_guardedBranchCertificate_time_le N₀_branch 0 cBranch
  obtain ⟨C_ov, d_ov, hFeasT⟩ :=
    sparsePolyCounterCertificate_time_le_of_feasible N₀_top N₀_branch cBranch hbound
  obtain ⟨C_mk, d_mk, C_ml, d_ml, C_bl, d_bl, hPolyCert⟩ :=
    exists_branchedPolyCertificate_time_le k N₀_top N₀_branch cBranch hbound
  set N_sys := max (max 16384 N₀_top) (max (2 * max N₁ N₀_br) (2 * 2 ^ C_inc))
  set d_br_all := max d_br d_g
  set d_in := max (d_ml * d_ov) (max (d_bl * d_br_all) d_mk)
  set C_p1 := C_ov * (C_ml + 1) ^ d_ov
  set C_p2 := (C_br + C_g) * (C_bl + 1) ^ d_br_all
  refine ⟨N_sys, C_mk + 2 * (C_p1 + C_p2 + 1), d_in, A_br + 32,
    (le_max_left 16384 N₀_top).trans (le_max_left _ _), fun {N m sys} hN hm hsys => ?_⟩
  have hN16 : 16384 ≤ N := ((le_max_left 16384 N₀_top).trans (le_max_left _ _)).trans hN
  have hN2 : 2 ≤ N := (by decide : 2 ≤ 16384).trans hN16
  set inp := mkPaperSparseInput N k sys
  have hinp1 : inp.numVars = N := rfl
  have hinp_sys : inp.equations = sys := rfl
  have htop : checkTopFeasible N₀_top inp = true :=
    checkTopFeasible_mkPaperSparseInput_of_le
      (max_le (((le_max_right 16384 N₀_top).trans (le_max_left _ _)).trans hN) hN2)
      (fun eq heq => (hsys.2 eq heq).1)
      (fun eq heq mon hmon v hv => ((hsys.2 eq heq).2.2 mon hmon).2 v hv)
      (fun eq heq mon hmon => ((hsys.2 eq heq).2.2 mon hmon).1)
  obtain ⟨hb0_inc, hw_inc⟩ := hInc hN2 (hCB N hN2) hm hsys
  obtain ⟨hs2, hS_le_sqrt⟩ := heavyVarList_length_le_div_sqrt_clog
    ((by decide : 3 ≤ 16384).trans hN16) htop
  obtain ⟨hcert_t, hMkLen, hBrLen⟩ := hPolyCert (N, sys)
  set Ly := (encProd encUnary encSparseSystem (N, sys)).length
  have hrho_nn : 0 ≤ interpolationScale N := interpolationScale_nonneg N
  set R_branch : ℕ := ⌈((C_p2 : ℕ) : ℝ) * (Ly + 1 : ℝ) ^ (d_bl * d_br_all) *
    (2 : ℝ) ^ ((A_br : ℝ) * interpolationScale N)⌉₊
  have hper_branch :
      ∀ idx < 2 ^ (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold
          inp.equations).length,
      ∀ n' sys', HeavyBranchFold.prepareBranch inp.numVars
        (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold inp.equations)
        (lowBits (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold
          inp.equations).length idx)
        inp.equations = .reduced n' sys' →
        (guardedBranchCertificate N₀_branch cBranch).time (n', sys') ≤ R_branch := by
    intro idx _ n' sys' hred
    obtain ⟨hn'_eq, hN_2n', hcan', hvars', hdeg', hb', hw'⟩ :=
      reduced_branch_invariants htop hs2 hred
    rw [hinp1] at hn'_eq hN_2n'
    have hn'_max : max N₁ N₀_br ≤ n' := Nat.le_of_mul_le_mul_left
      ((((le_max_left _ _).trans (le_max_right _ _)).trans hN).trans hN_2n') two_pos
    have hCinc_le_clog : C_inc ≤ Nat.clog 2 n' :=
      (Nat.clog_pow 2 C_inc Nat.one_lt_two).symm.le.trans (Nat.clog_mono_right 2
        (Nat.le_of_mul_le_mul_left
          ((((le_max_right _ _).trans (le_max_right _ _)).trans hN).trans hN_2n') two_pos))
    have hclog_tr := clog_pow_le_clog_pow_two_mul
      (Nat.le_of_mul_le_mul_left (((by decide : 2 * 4 ≤ 16384).trans hN16).trans hN_2n') two_pos)
      hN_2n' α_inc
    have hb_2a := hb'.trans (hb0_inc.trans (Nat.mul_le_mul_left C_inc hclog_tr))
    have hw_2a := hw'.trans (hw_inc.trans (Nat.mul_le_mul_left C_inc hclog_tr))
    have hβ₀ {f : ℕ} (h : f ≤ C_inc * Nat.clog 2 n' ^ (2 * α_inc)) : f ≤ Nat.clog 2 n' ^ β₀ :=
      (h.trans (Nat.mul_le_mul_right _ hCinc_le_clog)).trans_eq (pow_succ' _ _).symm
    have hlen_sys' : sys'.length ≤ C_inc * n' := by
      obtain ⟨_, _, _, hsys'_eq⟩ := HeavyBranchFold.prepareBranch_eq_reduced_iff.mp hred
      have hle6 : sys'.length ≤ 6 * N := by
        rw [hsys'_eq, List.length_map]
        exact (List.length_filter_le _ _).trans (by rw [List.length_map, hinp_sys]; exact hsys.1)
      exact (hle6.trans ((Nat.mul_le_mul_left 6 hN_2n').trans_eq (by ring))).trans
        (Nat.mul_le_mul_right n' hCinc12)
    have hchk : checkBranchFeasible N₀_branch (n', sys') = true :=
      (hBranchOk ((le_max_left N₁ N₀_br).trans hn'_max) hcan' hvars' (hβ₀ hb_2a) (hβ₀ hw_2a)).2.2
    have hgt := hGuardT (n', sys') (by simp only [hchk, Bool.true_eq_false, IsEmpty.forall_iff])
    simp only [hchk, ↓reduceIte] at hgt
    have hlen_red := (Nat.add_le_add_right (HeavyBranchFold.length_enc_reduced_le hred) 1).trans
      (add_one_le_succ_mul_pow hBrLen)
    have ht1 : (cBranch.time (prepareBranchEvalInput (n', sys')) : ℝ) ≤
        ((C_br * (C_bl + 1) ^ d_br_all : ℕ) : ℝ) * (Ly + 1 : ℝ) ^ (d_bl * d_br_all) *
          (2 : ℝ) ^ ((A_br : ℝ) * interpolationScale N) :=
      (hBrT n' sys' hchk ((le_max_right N₁ N₀_br).trans hn'_max) (sysMaxDegree_le_iff.mpr hdeg')
        hlen_sys' hb_2a hw_2a).trans <|
        mul_le_mul
          (by exact_mod_cast comp_nat_poly_le (C := C_br) hlen_red (le_max_left d_br d_g))
          (Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left
              (interpolationScale_mono (hn'_eq.symm ▸ Nat.sub_le N _)) (Nat.cast_nonneg A_br)))
          (by positivity) (by positivity)
    exact Nat.cast_le.mp ((((Nat.cast_le.mpr hgt).trans_eq (Nat.cast_add _ _)).trans
      (subexp_add_le (C := C_p2) ht1
        (nat_poly_le_subexp (comp_nat_poly_le (C := C_g) hlen_red (le_max_right d_br d_g))
          le_rfl (Nat.cast_nonneg A_br) hrho_nn)
        (Nat.add_mul C_br C_g _).symm.le)).trans (Nat.le_ceil _))
  have hinner_r := add_ceil_subexp_le (C₂ := C_p2)
    (comp_nat_poly_le (C := C_ov) (add_one_le_succ_mul_pow hMkLen) (le_rfl : d_ov ≤ d_ov))
    (le_max_left _ _ : d_ml * d_ov ≤ d_in)
    ((le_max_left _ _).trans (le_max_right _ _) : d_bl * d_br_all ≤ d_in)
    (Nat.cast_nonneg A_br) hrho_nn
  have hS_pow_r :
      ((2 ^ (HeavyBranchFold.heavyVarList inp.numVars inp.params.heavyThreshold
          inp.equations).length + 1 : ℕ) : ℝ) ≤
        2 * (2 : ℝ) ^ (32 * interpolationScale N) := by
    rw [hinp1, hinp_sys]
    cast_linarith only
      [(pow_le_pow_right₀ one_le_two hS_le_sqrt).trans
          (ReplacementParams.two_pow_div_sqrt_clog_le_interpolationScale hN16),
        Real.one_le_rpow one_le_two (by positivity : 0 ≤ 32 * interpolationScale N)]
  have hsp_r : ((sparsePolyCounterCertificate N₀_top N₀_branch cBranch hbound).time inp : ℝ) ≤
      ((2 * (C_p1 + C_p2 + 1) : ℕ) : ℝ) * (Ly + 1 : ℝ) ^ d_in *
        (2 : ℝ) ^ (((A_br + 32 : ℕ) : ℝ) * interpolationScale N) :=
    ((Nat.cast_le.mpr (hFeasT inp R_branch htop hper_branch)).trans_eq (Nat.cast_mul _ _)).trans
      (subexp_mul_rpow hS_pow_r hinner_r (by simp only [Nat.cast_add, Nat.cast_ofNat, add_comm])
        (by positivity))
  have hmk_r := nat_poly_le_subexp (t := C_mk * (Ly + 1) ^ d_mk) le_rfl
    ((le_max_right _ _).trans (le_max_right _ _) : d_mk ≤ d_in)
    (Nat.cast_nonneg (A_br + 32)) hrho_nn
  exact ((Nat.cast_le.mpr hcert_t).trans_eq (Nat.cast_add _ _)).trans
    (subexp_add_le hmk_r hsp_r le_rfl)

end Cslib.Complexity.BranchedSparseCNFCounter
