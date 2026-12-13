/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `BerlekampMasseyCyclicBCHAndForneyDecoding`

Strict `module` client tests verifying:
* zero `Real` and zero `Complex` dependencies (`assert_not_exists Real`,
  `assert_not_exists Complex`);
* direct `rfl`/`decide +kernel` computable `berlekampMasseyLFSR` evaluations on `ZMod 2`,
  `ZMod 7`, and `ℚ`, plus symbolic witnesses over `ZMod 2` and `ℚ` (Fibonacci) exercising
  `massey_length_lower_bound`, `bmStep_len_eq`, `berlekampMasseyLFSR_generates_and_minimal`, both
  directions of `berlekampMasseyLFSR_unique_iff`, and `seqHankelMatrix_rank_eq_bmLen`;
* public `polyToWordF_wordToPolyF` / `wordToPolyF_polyToWordF` round-trip identities, Prange's
  cyclic `[7, 4, 3]_2` Hamming code, reciprocal `[7, 3, 4]_2` simplex dual, separable generating
  idempotent existence at `n = 7` over `ZMod 2`, and failure at `n = 2` over `ZMod 2`;
* `[17, 9, 5]_2` Hartmann–Tzeng > coprime BCH and `[21, 7, 8]_2` Roos > coprime Hartmann–Tzeng
  strict separation witnesses plus a direct `bch_cyclic_minWeight_bound` check over `ZMod 7`;
* direct `decide +kernel` computable `bmForneyDecode` evaluations on `ZMod 7` (`2`-error, `e = 0`,
  and `t = 0`), `ZMod 2` (`CharP 2`), and `ℚ`, plus concrete `2`-error decoding witnesses for
  `bch_key_equation_unique_up_to_unit`, `sugiyamaKeySolve_eq_locator_evaluator`, and
  `bmForneyDecode_eq_of_weight_le` over 𝔽₈ (`CharP E 2` / `2 = 0`), `ZMod 7`, and `ℚ`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding

open Cslib.Code.BerlekampMasseyBCHForney

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Berlekamp–Massey LFSR synthesis, uniqueness `iff`, and Hankel rank -/

def seqBin7 : ℕ → ZMod 2
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | _ => 0

def seqFibQ : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => seqFibQ n + seqFibQ (n + 1)

def seqFibF7 : ℕ → ZMod 7
  | 0 => 0
  | 1 => 1
  | n + 2 => seqFibF7 n + seqFibF7 (n + 1)

theorem bm_seqBin7_len1_rfl :
    (berlekampMasseyLFSR seqBin7 1).len = 1 :=
  rfl

theorem bm_seqBin7_direct_eval :
    (berlekampMasseyLFSR seqBin7 1).len = 1 ∧
      (berlekampMasseyLFSR seqBin7 5).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 0 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 1 = 0 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 2 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 3 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 4 = 0 := by
  decide +kernel

theorem bm_seqFibF7_direct_eval :
    (berlekampMasseyLFSR seqFibF7 6).len = 2 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 0 = 1 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 1 = -1 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 2 = -1 ∧
      (berlekampMasseyLFSR seqFibF7 6).conn 3 = 0 := by
  decide +kernel

theorem bm_seqFibQ_direct_eval :
    (berlekampMasseyLFSR seqFibQ 6).len = 2 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 1 = -1 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 2 = -1 := by
  decide +kernel

theorem bm_seqBin7_eval :
    (berlekampMasseyLFSR seqBin7 5).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).len = 3 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 1 = 0 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 2 = 1 ∧
      (berlekampMasseyLFSR seqBin7 7).conn 3 = 1 ∧
      (berlekampMasseyLFSR seqBin7 1).len = 1 := by
  have hlen1 : (berlekampMasseyLFSR seqBin7 1).len = 1 := by
    have hstep := bmStep_len_eq seqBin7 0
    have hd0 : lfsrDiscrepancy (berlekampMasseyLFSR seqBin7 0) seqBin7 0 ≠ 0 := by
      simp only [berlekampMasseyLFSR, berlekampMasseyRun, bmInitState, lfsrDiscrepancy, seqBin7]
      decide
    rw [ite_eq_right hd0] at hstep
    exact hstep.trans (by decide)
  let R3 : LFSRConfig (ZMod 2) :=
    ⟨3, fun j => if j = 0 ∨ j = 2 ∨ j = 3 then 1 else 0, by decide, fun j hj => by
      rw [ite_eq_right (by omega)]⟩
  have hR3_gen : GeneratesSeqPrefix R3 seqBin7 7 := by
    intro m hm1 hm2
    change 3 ≤ m at hm1
    have hcases : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [R3, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, seqBin7] <;> decide
  have hlen5 : (berlekampMasseyLFSR seqBin7 5).len = 3 := by
    have hle5 : (berlekampMasseyLFSR seqBin7 5).len ≤ 3 :=
      (berlekampMasseyLFSR_generates_and_minimal seqBin7 5).right.right R3
        (fun m h1 h2 => hR3_gen m h1 (by omega))
    have hge5 : 3 ≤ (berlekampMasseyLFSR seqBin7 5).len := by
      let R2 : LFSRConfig (ZMod 2) :=
        ⟨2, fun j => if j ≤ 2 then 1 else 0, by decide, fun j hj => by
          rw [ite_eq_right (by omega)]⟩
      have hgen4 : GeneratesSeqPrefix R2 seqBin7 4 := by
        intro m hm1 hm2
        change 2 ≤ m at hm1
        have hcases : m = 2 ∨ m = 3 := by omega
        rcases hcases with rfl | rfl <;>
          simp only [R2, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, seqBin7] <;> decide
      have hdisc4 : lfsrDiscrepancy R2 seqBin7 4 ≠ 0 := by
        simp only [R2, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, seqBin7]
        decide
      exact massey_length_lower_bound R2 (berlekampMasseyLFSR seqBin7 5) seqBin7 4 (by decide)
        hgen4 hdisc4 (berlekampMasseyLFSR_generates_and_minimal seqBin7 5).right.left
    exact le_antisymm hle5 hge5
  have hlen7 : (berlekampMasseyLFSR seqBin7 7).len = 3 := by
    have hle := (berlekampMasseyLFSR_generates_and_minimal seqBin7 7).right.right R3 hR3_gen
    have hge : (berlekampMasseyLFSR seqBin7 5).len ≤ (berlekampMasseyLFSR seqBin7 7).len :=
      (berlekampMasseyLFSR_generates_and_minimal seqBin7 5).right.right _
        (fun m h1 h2 => (berlekampMasseyLFSR_generates_and_minimal seqBin7 7).right.left m h1
          (by omega))
    change (berlekampMasseyLFSR seqBin7 7).len ≤ 3 at hle
    omega
  have huniq := (berlekampMasseyLFSR_unique_iff seqBin7 7).mpr (by omega) R3 hlen7.symm hR3_gen
  refine ⟨hlen5, hlen7, ?_, ?_, ?_, hlen1⟩
  · rw [← huniq 1]; decide
  · rw [← huniq 2]; decide
  · rw [← huniq 3]; decide

theorem bm_seqFibQ_eval :
    (berlekampMasseyLFSR seqFibQ 6).len = 2 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 1 = -1 ∧
      (berlekampMasseyLFSR seqFibQ 6).conn 2 = -1 := by
  let Rfib : LFSRConfig ℚ :=
    ⟨2, fun j => if j = 0 then 1 else if j ≤ 2 then -1 else 0, by decide, fun j hj => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  have hgen : GeneratesSeqPrefix Rfib seqFibQ 6 := by
    intro m hm1 hm2
    change 2 ≤ m at hm1
    have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [Rfib, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty] <;> norm_num [seqFibQ]
  have hle : (berlekampMasseyLFSR seqFibQ 6).len ≤ 2 :=
    (berlekampMasseyLFSR_generates_and_minimal seqFibQ 6).right.right Rfib hgen
  have hge : 2 ≤ (berlekampMasseyLFSR seqFibQ 6).len := by
    let R0 : LFSRConfig ℚ :=
      ⟨0, fun j => if j = 0 then 1 else 0, by decide, fun j hj => by rw [ite_eq_right (by omega)]⟩
    have hgen1 : GeneratesSeqPrefix R0 seqFibQ 1 := by
      intro m hm1 hm2
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [R0, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [seqFibQ]
    have hdisc1 : lfsrDiscrepancy R0 seqFibQ 1 ≠ 0 := by
      simp only [R0, lfsrDiscrepancy, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [seqFibQ]
    exact massey_length_lower_bound R0 (berlekampMasseyLFSR seqFibQ 6) seqFibQ 1 (by decide)
      hgen1 hdisc1 (fun m h1 h2 =>
        (berlekampMasseyLFSR_generates_and_minimal seqFibQ 6).right.left m h1 (by omega))
  have hlen : (berlekampMasseyLFSR seqFibQ 6).len = 2 := le_antisymm hle hge
  have huniq := (berlekampMasseyLFSR_unique_iff seqFibQ 6).mpr (by omega) Rfib hlen.symm hgen
  refine ⟨hlen, ?_, ?_⟩
  · rw [← huniq 1]; decide
  · rw [← huniq 2]; decide

theorem bm_witnesses_bin_and_fib :
    (seqHankelMatrix seqBin7 4 4).rank = 3 ∧
      (seqHankelMatrix seqFibQ 3 4).rank = 2 ∧
      (berlekampMasseyLFSR seqFibQ 6).len ≤ 6 := by
  have hbin := bm_seqBin7_eval
  have hfib := bm_seqFibQ_eval
  have hrank_bin : (seqHankelMatrix seqBin7 4 4).rank = 3 := by
    have hr := seqHankelMatrix_rank_eq_bmLen seqBin7 7 4 (by rw [hbin.right.left]; decide)
      (by rw [hbin.right.left]; decide)
    simpa only [hbin.right.left] using hr
  have hrank_fib : (seqHankelMatrix seqFibQ 3 4).rank = 2 := by
    have hr := seqHankelMatrix_rank_eq_bmLen seqFibQ 6 3 (by rw [hfib.left]; decide)
      (by rw [hfib.left]; decide)
    simpa only [hfib.left] using hr
  exact ⟨hrank_bin, hrank_fib, (berlekampMasseyLFSR_generates_and_minimal seqFibQ 6).left⟩

theorem bm_uniqueness_dichotomy_witness :
    (∀ R' : LFSRConfig (ZMod 2), R'.len = (berlekampMasseyLFSR seqBin7 7).len →
      GeneratesSeqPrefix R' seqBin7 7 →
      ∀ j : ℕ, R'.conn j = (berlekampMasseyLFSR seqBin7 7).conn j) ∧
      ¬ (∀ R' : LFSRConfig (ZMod 2), R'.len = (berlekampMasseyLFSR seqBin7 5).len →
        GeneratesSeqPrefix R' seqBin7 5 →
        ∀ j : ℕ, R'.conn j = (berlekampMasseyLFSR seqBin7 5).conn j) := by
  have h7 : (berlekampMasseyLFSR seqBin7 7).len = 3 := bm_seqBin7_eval.right.left
  have h5 : (berlekampMasseyLFSR seqBin7 5).len = 3 := bm_seqBin7_eval.left
  refine ⟨(berlekampMasseyLFSR_unique_iff seqBin7 7).mpr (by omega), ?_⟩
  rw [berlekampMasseyLFSR_unique_iff seqBin7 5]
  omega

/-! ### 2. Binary `[7, 4, 3]_2` cyclic Hamming code, simplex dual, and idempotents -/

noncomputable def ham7GenPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 3 + Polynomial.X + 1

/-- Public round-trip identities between words in `Fin 7 → ZMod 2` and polynomials mod `X^7 - 1`. -/
public theorem polyToWordF_roundtrip_witness (c : Fin 7 → ZMod 2)
    (p : Polynomial (ZMod 2)) :
    polyToWordF 7 (wordToPolyF c) = c ∧
      wordToPolyF (polyToWordF 7 p) = p %ₘ (Polynomial.X ^ 7 - 1) :=
  ⟨polyToWordF_wordToPolyF (by decide) c, wordToPolyF_polyToWordF (by decide) p⟩

theorem ham7_cyclic_dual_and_idempotents :
    ham7GenPoly.Monic ∧
      ham7GenPoly ∣ (Polynomial.X ^ 7 - 1) ∧
      IsCyclicSubmodule (cyclicCodeOfGen 7 ham7GenPoly) ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGen 7 ham7GenPoly) = 4 ∧
      Module.finrank (ZMod 2) (cyclicDualSubmodule (cyclicCodeOfGen 7 ham7GenPoly)) = 3 ∧
      (∃! e : Polynomial (ZMod 2), IsCyclicGenIdempotent 7 ham7GenPoly e) ∧
      ¬ (∀ g : Polynomial (ZMod 2), g.Monic → g ∣ (Polynomial.X ^ 2 - 1) →
        ∃ e : Polynomial (ZMod 2), IsCyclicGenIdempotent 2 g e) := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have hz : (2 : ZMod 2) = 0 := by decide
    rw [← Polynomial.C_ofNat, hz, map_zero]
  have hdeg : ham7GenPoly.natDegree = 3 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one, ite_eq_right (by omega : k ≠ 3), ite_eq_right (by omega : 1 ≠ k),
        ite_eq_right (by omega : k ≠ 0), add_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      decide
  have hmon : ham7GenPoly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    decide
  have hdvd : ham7GenPoly ∣ (Polynomial.X ^ 7 - 1) := by
    set X := (Polynomial.X : Polynomial (ZMod 2))
    refine ⟨X ^ 4 + X ^ 2 + X + 1, ?_⟩
    apply sub_eq_zero.mp
    calc X ^ 7 - 1 - ham7GenPoly * (X ^ 4 + X ^ 2 + X + 1)
        = (2 : Polynomial (ZMod 2)) * (-(X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) := by
            dsimp only [ham7GenPoly, X]; ring
      _ = 0 := by rw [h2, zero_mul]
  have hfin : Module.finrank (ZMod 2) (cyclicCodeOfGen 7 ham7GenPoly) = 4 := by
    rw [finrank_cyclicCodeOfGen (by decide) ham7GenPoly hmon hdvd, hdeg]
  have hcyc : IsCyclicSubmodule (cyclicCodeOfGen 7 ham7GenPoly) :=
    (isCyclicSubmodule_iff_existsUnique_monic_gen (by decide) _).mpr
      ⟨ham7GenPoly, ⟨hmon, hdvd, rfl⟩, fun g' ⟨hg'm, hg'd, heq⟩ => by
        have hfin' : Module.finrank (ZMod 2) (cyclicCodeOfGen 7 g') = 7 - g'.natDegree :=
          finrank_cyclicCodeOfGen (by decide) g' hg'm hg'd
        have hdeg_le : g'.natDegree ≤ 7 := by
          have h1 := Polynomial.natDegree_le_of_dvd hg'd
            (Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (by decide)).ne_zero
          have h2' : ((Polynomial.X : Polynomial (ZMod 2)) ^ 7 - 1).natDegree = 7 := by
            simpa using Polynomial.natDegree_X_pow_sub_C (n := 7) (1 : ZMod 2)
          rwa [h2'] at h1
        have hdeg' : g'.natDegree = 3 := by
          rw [← heq, hfin] at hfin'
          omega
        let c : Fin 7 → ZMod 2 := fun i => ham7GenPoly.coeff i.val
        have hword : wordToPolyF c = ham7GenPoly := by
          ext k
          unfold wordToPolyF
          rw [Polynomial.finsetSum_coeff]
          by_cases hk : k < 7
          · rw [Finset.sum_eq_single ⟨k, hk⟩]
            · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
            · intro i _ hne
              have hval : i.val ≠ k := fun h => hne (Fin.ext h)
              rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hval.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ham7GenPoly.natDegree < k)]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hval : i.val ≠ k := fun h => hk (h ▸ i.isLt)
            rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hval.symm]
        have hc_mem : c ∈ cyclicCodeOfGen 7 g' := by
          rw [← heq, mem_cyclicCodeOfGen_iff, hword]
        rw [mem_cyclicCodeOfGen_iff, hword] at hc_mem
        rcases hc_mem with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hq
          exact hmon.ne_zero hq
        have hq_deg : q.natDegree = 0 := by
          have hm := Polynomial.natDegree_mul hg'm.ne_zero hq_ne
          rw [← hq, hdeg, hdeg'] at hm
          omega
        have hq_lc : q.leadingCoeff = 1 := by
          have hlc := Polynomial.leadingCoeff_mul g' q
          rw [← hq, hmon.leadingCoeff, hg'm.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hq1 : q = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
          have : q.coeff 0 = 1 := by
            rw [← hq_deg]; exact hq_lc
          rw [this, map_one]
        rw [hq, hq1, mul_one]⟩
  have hdual :
      Module.finrank (ZMod 2) (cyclicDualSubmodule (cyclicCodeOfGen 7 ham7GenPoly)) = 3 := by
    obtain ⟨hrm, hrd, hrdeg, hreq⟩ :=
      cyclicDualSubmodule_eq_reciprocal (by decide) ham7GenPoly hmon hdvd
    rw [hreq, finrank_cyclicCodeOfGen (by decide) _ hrm hrd, hrdeg, hdeg]
  have hidem7 : ∃! e : Polynomial (ZMod 2), IsCyclicGenIdempotent 7 ham7GenPoly e :=
    existsUnique_cyclicGenIdempotent_of_ne_zero (by decide) (by decide) ham7GenPoly hmon hdvd
  have hfail2 : ¬ (∀ g : Polynomial (ZMod 2), g.Monic → g ∣ (Polynomial.X ^ 2 - 1) →
      ∃ e : Polynomial (ZMod 2), IsCyclicGenIdempotent 2 g e) := by
    rw [forall_exists_cyclicGenIdempotent_iff (by decide)]
    decide
  exact ⟨hmon, hdvd, hcyc, hfin, hdual, hidem7, hfail2⟩

/-! ### 3. `[17, 9, 5]_2`, `[21, 7, 8]_2`, and direct BCH bound witness -/

theorem gap_and_bch_witnesses :
    Module.finrank (ZMod 2) (cyclicCodeOfGen 17 qr17GenPoly) = 9 ∧
      Module.finrank (ZMod 2) (cyclicCodeOfGen 21 roos21GenPoly) = 7 ∧
      (∀ x ∈ cyclicCodeOfGen 6 ((Polynomial.X - Polynomial.C (3 : ZMod 7)) *
        (Polynomial.X - Polynomial.C (2 : ZMod 7))), x ≠ 0 → 3 ≤ cyclicWordWeight x) := by
  have h17 := qr17CyclicCode_exact_params_and_bch_gap
  have h21 := roos21CyclicCode_exact_params_and_ht_gap
  refine ⟨h17.right.right.left, h21.right.right.left, fun x hx hxne => ?_⟩
  have hprim : IsPrimitiveRootOfOrder (3 : ZMod 7) 6 := by
    refine ⟨by decide, fun k hk1 hk6 => ?_⟩
    have : ∀ k : Fin 6, 1 ≤ k.val → (3 : ZMod 7) ^ k.val ≠ 1 := by decide
    exact this ⟨k, hk6⟩ hk1
  refine bch_cyclic_minWeight_bound (RingHom.id (ZMod 7)) (by decide) hprim _ 1 1 3
    (by decide) (by decide) (fun i hi => ?_) hx hxne
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.id_apply, zero_mul, add_zero, pow_one, sub_self, zero_mul]
  · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.id_apply]
    decide

/-! ### 4. Concrete `𝔽_8` (`CharP 2`), `ZMod 7`, and `ℚ` Sugiyama / BM–Forney decoding witnesses -/

/-- Concrete `𝔽₈` (`CharP 2`) 2-error decoding witness for `bmForneyDecode` and
`sugiyamaKeySolve`. -/
public theorem gf8_char2_two_error_decode_witness :
    ∃ (E : Type) (_ : Field E) (_ : DecidableEq E) (loc cw err : Fin 7 → E),
      (2 : E) = 0 ∧
      IsAlternantBCHWord loc 1 2 cw ∧
      cyclicWordWeight err = 2 ∧
      bmForneyDecode loc 1 2 (cw + err) = cw ∧
      sugiyamaKeySolve 2 (bchSyndromePoly loc 1 2 (cw + err)) =
        (bchErrorLocator loc err, bchErrorEvaluator loc 1 err) := by
  have hham := ham7_cyclic_dual_and_idempotents
  have hdeg3 : ham7GenPoly.natDegree = 3 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one, ite_eq_right (by omega : k ≠ 3), ite_eq_right (by omega : 1 ≠ k),
        ite_eq_right (by omega : k ≠ 0), add_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [ham7GenPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      decide
  have hne_top : Ideal.span ({ham7GenPoly} : Set (Polynomial (ZMod 2))) ≠ ⊤ := by
    intro htop
    have hd1 : ham7GenPoly ∣ 1 := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top)
    have hle := Polynomial.natDegree_le_of_dvd hd1 one_ne_zero
    rw [hdeg3, Polynomial.natDegree_one] at hle
    omega
  obtain ⟨𝔪, h𝔪_max, hle_𝔪⟩ := Ideal.exists_le_maximal _ hne_top
  have : 𝔪.IsMaximal := h𝔪_max
  let E := Polynomial (ZMod 2) ⧸ 𝔪
  let : Field E := Ideal.Quotient.field 𝔪
  let : DecidableEq E := Classical.decEq E
  let ι : ZMod 2 →+* E := (Ideal.Quotient.mk 𝔪).comp Polynomial.C
  let α : E := Ideal.Quotient.mk 𝔪 Polynomial.X
  have h2E : (2 : E) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    calc (2 : E) = ι 2 := by rw [map_ofNat]
      _ = 0 := by rw [h2z, map_zero]
  have hham_mem : ham7GenPoly ∈ 𝔪 := hle_𝔪 (Ideal.subset_span (Set.mem_singleton _))
  have hα3 : α ^ 3 + α + 1 = 0 := by
    have h0 : Ideal.Quotient.mk 𝔪 ham7GenPoly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hham_mem
    simpa only [ham7GenPoly, map_add, map_pow, map_one] using h0
  have hα7 : α ^ 7 = 1 := by
    rcases hham.right.left with ⟨q, hq⟩
    have h0 : Ideal.Quotient.mk 𝔪 (Polynomial.X ^ 7 - 1 : Polynomial (ZMod 2)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hq ▸ 𝔪.mul_mem_right q hham_mem)
    rw [map_sub, map_pow, map_one] at h0
    exact sub_eq_zero.mp h0
  have hα_ne0 : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide), zero_add, zero_add] at hα3
    exact one_ne_zero hα3
  have hα_ne1 : α ≠ 1 := fun h1 => by
    rw [h1, one_pow] at hα3
    have h11 : (1 : E) + 1 + 1 = 1 := by
      calc (1 : E) + 1 + 1 = 2 + 1 := by ring
        _ = 1 := by rw [h2E, zero_add]
    exact one_ne_zero (h11.symm.trans hα3)
  have hα_pow_ne1 : ∀ k : ℕ, 1 ≤ k → k < 7 → α ^ k ≠ 1 := by
    intro k hk1 hk7 hkpow
    have hinv7 : ∀ r : Fin 7, r.val ≠ 0 → ∃ u : Fin 7, (r.val * u.val) % 7 = 1 := by decide
    obtain ⟨u, hu⟩ := hinv7 ⟨k, hk7⟩ (by dsimp only; omega)
    have h1 : α = 1 := by
      calc α = α ^ 1 := (pow_one α).symm
        _ = α ^ ((k * u.val) % 7) := by rw [hu]
        _ = α ^ (k * u.val) := by
            conv_rhs => rw [← Nat.div_add_mod (k * u.val) 7, pow_add, pow_mul, hα7, one_pow,
              one_mul]
        _ = (α ^ k) ^ u.val := pow_mul α k u.val
        _ = 1 := by rw [hkpow, one_pow]
    exact hα_ne1 h1
  let loc : Fin 7 → E := fun i => α ^ i.val
  let cw : Fin 7 → E := fun _ => 1
  let err : Fin 7 → E := fun i => if i = ⟨1, by decide⟩ then α else if i = ⟨5, by decide⟩ then
    α ^ 2 else 0
  have hloc_ne : ∀ i : Fin 7, loc i ≠ 0 := fun i => pow_ne_zero i.val hα_ne0
  have hloc_inj : Function.Injective loc := by
    intro i j hij
    dsimp only [loc] at hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : α ^ (j.val - i.val) = 1 := by
        have hm : α ^ i.val * α ^ (j.val - i.val) = α ^ i.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hij]
        exact mul_left_cancel₀ (pow_ne_zero _ hα_ne0) hm
      exact hα_pow_ne1 (j.val - i.val) (by omega) (by have := j.isLt; omega) hpow
    · have hpow : α ^ (i.val - j.val) = 1 := by
        have hm : α ^ j.val * α ^ (i.val - j.val) = α ^ j.val * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, hij]
        exact mul_left_cancel₀ (pow_ne_zero _ hα_ne0) hm
      exact hα_pow_ne1 (i.val - j.val) (by omega) (by have := i.isLt; omega) hpow
  have hcw : IsAlternantBCHWord loc 1 2 cw := by
    intro j
    have hsum : (∑ i : Fin 7, cw i * loc i ^ (1 + j.val)) =
        ∑ i ∈ Finset.range 7, (α ^ (1 + j.val)) ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [cw, loc]
      rw [one_mul, ← pow_mul, mul_comm i.val, pow_mul]
    rw [hsum]
    have hne1 : α ^ (1 + j.val) ≠ 1 := hα_pow_ne1 (1 + j.val) (by omega) (by have := j.isLt; omega)
    have hprod : (∑ i ∈ Finset.range 7, (α ^ (1 + j.val)) ^ i) * (α ^ (1 + j.val) - 1) = 0 := by
      have hgeom :
          (∑ i ∈ Finset.range 7, (α ^ (1 + j.val)) ^ i) * (α ^ (1 + j.val) - 1) =
            (α ^ (1 + j.val)) ^ 7 - 1 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        ring
      rw [hgeom, ← pow_mul, mul_comm (1 + j.val) 7, pow_mul, hα7, one_pow, sub_self]
    exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne1)
  have hwt : cyclicWordWeight err = 2 := by
    unfold cyclicWordWeight
    have hfilt : (Finset.univ.filter fun i : Fin 7 => err i ≠ 0) =
        ({⟨1, by decide⟩, ⟨5, by decide⟩} : Finset (Fin 7)) := by
      ext i
      rw [Finset.mem_filter]
      fin_cases i <;>
        simp [err, hα_ne0, pow_ne_zero 2 hα_ne0]
    rw [hfilt]
    decide
  have hdec := bmForneyDecode_eq_of_weight_le loc hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  have hsug := sugiyamaKeySolve_eq_locator_evaluator loc hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  exact ⟨E, inferInstance, inferInstance, loc, cw, err, h2E, hcw, hwt, hdec, hsug⟩

def locF7 : Fin 6 → ZMod 7 := fun i => (3 : ZMod 7) ^ i.val
def cwF7 : Fin 6 → ZMod 7 := fun i => 1 + (3 : ZMod 7) ^ i.val
def errF7 : Fin 6 → ZMod 7 := ![4, 0, 0, 0, 5, 0]

theorem zmod7_two_error_decode_witness :
    IsAlternantBCHWord locF7 1 2 cwF7 ∧
      cyclicWordWeight errF7 = 2 ∧
      bmForneyDecode locF7 1 2 (cwF7 + errF7) = cwF7 ∧
      sugiyamaKeySolve 2 (bchSyndromePoly locF7 1 2 (cwF7 + errF7)) =
        (bchErrorLocator locF7 errF7, bchErrorEvaluator locF7 1 errF7) ∧
      ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0 ≠ 0 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorLocator locF7 errF7 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorEvaluator locF7 1 errF7) := by
  have hloc_ne : ∀ i : Fin 6, locF7 i ≠ 0 := by decide
  have hloc_inj : Function.Injective locF7 := by decide
  have hcw : IsAlternantBCHWord locF7 1 2 cwF7 := by
    intro j
    fin_cases j <;>
      simp only [cwF7, locF7, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
        Finset.sum_empty] <;> decide
  have hwt : cyclicWordWeight errF7 = 2 := by decide
  have hdec := bmForneyDecode_eq_of_weight_le locF7 hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  have hsug := sugiyamaKeySolve_eq_locator_evaluator locF7 hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
  have huniq :
      (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0 ≠ 0 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorLocator locF7 errF7 ∧
        Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7 =
          Polynomial.C ((Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).coeff 0) *
            bchErrorEvaluator locF7 1 errF7 := by
    obtain ⟨hΛ0, hΛdeg, hΩdeg, hcop, hkey, _, _⟩ :=
      bch_key_equation_and_forney_formula locF7 hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt)
    have h2ne : (2 : ZMod 7) ≠ 0 := by decide
    have hΛne : bchErrorLocator locF7 errF7 ≠ 0 := fun h0 => by
      rw [h0, Polynomial.coeff_zero] at hΛ0
      exact zero_ne_one hΛ0
    have hlam_ne : Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr h2ne) hΛne
    have hlam_deg : (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7).natDegree ≤ 2 := by
      rw [Polynomial.natDegree_C_mul h2ne, hΛdeg, hwt]
    have homg_deg :
        Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7 = 0 ∨
          (Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7).natDegree < 2 := by
      rcases hΩdeg with h0 | hlt
      · exact Or.inl (by rw [h0, mul_zero])
      · right
        rw [Polynomial.natDegree_C_mul h2ne]
        omega
    have hcop2 : IsCoprime (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7)
        (Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7) := by
      rcases hcop with ⟨u, v, huv⟩
      refine ⟨Polynomial.C (4 : ZMod 7) * u, Polynomial.C (4 : ZMod 7) * v, ?_⟩
      have h8 : Polynomial.C (4 : ZMod 7) * Polynomial.C (2 : ZMod 7) = 1 := by
        rw [← map_mul]
        have : (4 : ZMod 7) * 2 = 1 := by decide
        rw [this, map_one]
      calc Polynomial.C (4 : ZMod 7) * u *
              (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7) +
            Polynomial.C (4 : ZMod 7) * v *
              (Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7)
          = (Polynomial.C (4 : ZMod 7) * Polynomial.C (2 : ZMod 7)) *
              (u * bchErrorLocator locF7 errF7 + v * bchErrorEvaluator locF7 1 errF7) := by ring
        _ = 1 := by rw [h8, huv, mul_one]
    have hkey2 : Polynomial.X ^ (2 * 2) ∣
        (Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 *
          bchSyndromePoly locF7 1 2 (cwF7 + errF7) -
          Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7) := by
      have hfac :
          Polynomial.C (2 : ZMod 7) * bchErrorLocator locF7 errF7 *
              bchSyndromePoly locF7 1 2 (cwF7 + errF7) -
            Polynomial.C (2 : ZMod 7) * bchErrorEvaluator locF7 1 errF7 =
          Polynomial.C (2 : ZMod 7) *
            (bchErrorLocator locF7 errF7 * bchSyndromePoly locF7 1 2 (cwF7 + errF7) -
              bchErrorEvaluator locF7 1 errF7) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_right hkey _
    exact bch_key_equation_unique_up_to_unit locF7 hloc_ne hloc_inj 1 2 hcw (le_of_eq hwt) _ _
      hlam_ne hlam_deg homg_deg hcop2 hkey2
  exact ⟨hcw, hwt, hdec, hsug, huniq⟩

def locQ6 : Fin 6 → ℚ := ![1, 2, -1, 3, -2, 4]
def errQ6 : Fin 6 → ℚ := ![0, 5, 0, 0, -7, 0]

theorem bmForneyDecode_zmod7_direct_eval :
    (∀ i : Fin 6, bmForneyDecode locF7 1 2 (cwF7 + errF7) i = cwF7 i) ∧
      (∀ i : Fin 6, bmForneyDecode locF7 1 2 cwF7 i = cwF7 i) ∧
      (∀ i : Fin 6, bmForneyDecode locF7 1 0 cwF7 i = cwF7 i) := by
  decide +kernel

/-- Direct kernel evaluation of `bmForneyDecode` over `ZMod 2`. -/
public theorem bmForneyDecode_zmod2_direct_eval :
    bmForneyDecode (![1] : Fin 1 → ZMod 2) 1 1 (![1] : Fin 1 → ZMod 2) ⟨0, by decide⟩ = 0 ∧
      bmForneyDecode (![1] : Fin 1 → ZMod 2) 1 1 (![0] : Fin 1 → ZMod 2) ⟨0, by decide⟩ = 0 ∧
      (∀ i : Fin 3,
        bmForneyDecode (![1, 1, 1] : Fin 3 → ZMod 2) 1 0 (![1, 0, 1] : Fin 3 → ZMod 2) i =
          (![1, 0, 1] : Fin 3 → ZMod 2) i) := by
  decide +kernel

theorem bmForneyDecode_rat_direct_eval :
    ∀ i : Fin 6, bmForneyDecode locQ6 0 2 ((0 : Fin 6 → ℚ) + errQ6) i = 0 := by
  decide +kernel

theorem rat_two_error_decode_witness :
    bmForneyDecode locQ6 0 2 ((0 : Fin 6 → ℚ) + errQ6) = 0 := by
  have hloc_ne : ∀ i : Fin 6, locQ6 i ≠ 0 := by decide
  have hloc_inj : Function.Injective locQ6 := by decide
  have hcw : IsAlternantBCHWord locQ6 0 2 (0 : Fin 6 → ℚ) := fun j => by simp
  have hwt : cyclicWordWeight errQ6 ≤ 2 := by decide
  exact bmForneyDecode_eq_of_weight_le locQ6 hloc_ne hloc_inj 0 2 hcw hwt

end CslibFrontierTests.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding
