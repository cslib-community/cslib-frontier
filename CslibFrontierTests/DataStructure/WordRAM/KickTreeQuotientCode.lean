/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Wrap-Boundary and Validity Tests for `QuotientCode`

Plain-import (`public import`, no `import all`) tests on concrete valid non-degenerate large-regime
parameters (`c = 0`, `n_max = kickThreshold 0`, `U = 4 * n_max > n_max` so
`fullQuotBits U n_max = 2 > 0`) with a direct pure non-zero 32-seed bundle (`testTheta`, top table
`0`, bottom table `1` at `(j = 0, ch = 0)` and `0` elsewhere, yielding `evalSingleSeed = 1` and
`evalFacSeed ≠ 0`) checking the wrap-boundary witness (`testWrapKey_lt_U`,
`test_encode_wrap_coords`) with `fullQuotBits testU testN = 2`,
`(encodeKey 0 testU testN testTheta uWrap).Valid testU testN`, and non-degenerate coordinates
`fac ≠ 0`, `cLocal = 1`, `bWrap = 1`, `sPref = 1`, `quot = 1`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCode

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.KickTree
open Cslib.DataStructure.HashFamily.WordRAM

/-- Concrete large-regime capacity `n_max = kickThreshold 0`. -/
@[expose] def testN : ℕ := kickThreshold 0

/-- Concrete key universe `U = 4 * testN > testN`, giving `fullQuotBits testU testN = 2 > 0`. -/
@[expose] def testU : ℕ := 4 * testN

/-- Direct pure non-zero 32-seed prefix (`α = 0`, top table `0`, bottom table `1` at
`(j = 0, ch = 0)` and `0` elsewhere), yielding `evalSingleSeed = 1` and `evalFacSeed ≠ 0`. -/
@[expose] def testTheta : KickSeedPrefix 0 testU testN 32 := fun _ =>
  let b := SuccinctWhp.bCharWhp testN
  { alpha := ⟨0, Nat.two_pow_pos _⟩
    top := fun _ _ _ => ⟨0, Nat.two_pow_pos _⟩
    bot := fun j ch =>
      ⟨if j.val = 0 ∧ ch.val = 0 then 1 % 2 ^ b else 0, by
        split_ifs
        · exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · exact Nat.two_pow_pos _⟩ }

/-- Concrete wrap-boundary key placing `uCub = cubbiesPerFac testN`, `uSlot = 1`, `quot = 1`. -/
@[expose] def testWrapKeyVal : ℕ :=
  2 ^ SuccinctWhp.bWhp testN *
    (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN))

/-- Concrete key-universe power identity `testU = 2 ^ (bMinKick 0 + 2)`. -/
theorem testU_eq_pow : testU = 2 ^ (bMinKick 0 + 2) := by
  unfold testU testN kickThreshold
  rw [Nat.pow_add, Nat.mul_comm]

private theorem test_bChar_ge : 16 ≤ SuccinctWhp.bCharWhp testN := by
  have hbm := le_bMinKick 0
  have hb : SuccinctWhp.bCharWhp testN = bMinKick 0 / 4 := by
    unfold SuccinctWhp.bCharWhp testN kickThreshold
    rw [Nat.log_pow Nat.one_lt_two]
  omega

private theorem test_logN : Nat.log 2 testN = bMinKick 0 := by
  unfold testN kickThreshold
  exact Nat.log_pow Nat.one_lt_two (bMinKick 0)

private theorem test_fullQuotBits : fullQuotBits testU testN = 2 := by
  unfold fullQuotBits FeistelQuotient.keyBits bucketIndexBits
  rw [testU_eq_pow, Nat.clog_pow 2 _ Nat.one_lt_two]
  unfold testN kickThreshold
  rw [Nat.log_pow Nat.one_lt_two]
  omega

private theorem test_slabScale_pow12_eq :
    (FeistelQuotient.slabScale testN) ^ 12 = cubbySize testN * cubbySize testN := by
  unfold FeistelQuotient.slabScale cubbySize cubbyExp
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

private theorem test_cubbiesPerFac_bounds :
    2 ≤ cubbiesPerFac testN ∧ cubbiesPerFac testN < cubbySize testN := by
  have hll := Dynamic.one_le_logLogFactor testN
  set L := FeistelQuotient.slabScale testN
  have hF_mul : SuccinctWhp.numBucketsWhp testN * L ^ 12 = testN := by
    have h := numFac_mul_scale_pow12_eq (c := 0) (n_max := testN) le_rfl
    rw [test_logN] at h
    exact h
  have hK_sq : L ^ 12 = cubbySize testN * cubbySize testN := test_slabScale_pow12_eq
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp testN := Nat.two_pow_pos _
  have hdivF : testN / SuccinctWhp.numBucketsWhp testN = cubbySize testN * cubbySize testN := by
    conv_lhs =>
      arg 1
      rw [← hF_mul]
    rw [hK_sq, Nat.mul_div_cancel_left _ hF_pos]
  have hL_ge : 2 ≤ L :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos hll)
  have hK_ge : 4 ≤ cubbySize testN := by
    have h6 : cubbySize testN = L ^ 6 := by
      change 2 ^ cubbyExp testN = (2 ^ Dynamic.logLogFactor testN) ^ 6
      unfold cubbyExp
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [h6]
    exact (by decide : 4 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hL_ge 6)
  have hdelta_eq :
      testN / (SuccinctWhp.numBucketsWhp testN * (8 * L ^ 2)) = L ^ 12 / (8 * L ^ 2) := by
    conv_lhs =>
      arg 1
      rw [← hF_mul]
    exact Nat.mul_div_mul_left _ _ hF_pos
  have hdelta_pos : 0 < L ^ 12 / (8 * L ^ 2) := by
    have h8L2 : 0 < 8 * L ^ 2 := Nat.mul_pos (by decide) (pow_pos (by omega : 0 < L) 2)
    have h8le : 8 * L ^ 2 ≤ L ^ 12 := by
      have : 8 ≤ L ^ 10 := (by decide : 8 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left hL_ge 10)
      calc 8 * L ^ 2 ≤ L ^ 10 * L ^ 2 := Nat.mul_le_mul_right _ this
        _ = L ^ 12 := by rw [← Nat.pow_add]
    exact (Nat.le_div_iff_mul_le h8L2).mpr (by omega)
  have hdelta_le : 4 * (L ^ 12 / (8 * L ^ 2)) ≤ L ^ 12 / 2 := by
    have hdiv : L ^ 12 / (8 * L ^ 2) ≤ L ^ 12 / 8 :=
      Nat.div_le_div_left (by nlinarith) (by decide)
    omega
  unfold cubbiesPerFac
  dsimp only
  change 2 ≤ (testN / SuccinctWhp.numBucketsWhp testN -
      4 * (testN / (SuccinctWhp.numBucketsWhp testN * (8 * L ^ 2)))) / cubbySize testN ∧
    (testN / SuccinctWhp.numBucketsWhp testN -
      4 * (testN / (SuccinctWhp.numBucketsWhp testN * (8 * L ^ 2)))) / cubbySize testN <
      cubbySize testN
  rw [hdivF, hdelta_eq]
  have hK_pos : 0 < cubbySize testN := Nat.two_pow_pos _
  have hKsq_pos : 0 < cubbySize testN * cubbySize testN := Nat.mul_pos hK_pos hK_pos
  refine ⟨?_, ?_⟩
  · have hge : 2 * cubbySize testN ≤
        cubbySize testN * cubbySize testN - 4 * (L ^ 12 / (8 * L ^ 2)) := by
      rw [hK_sq] at hdelta_le ⊢
      have h4K : 4 * cubbySize testN ≤ cubbySize testN * cubbySize testN := by
        nlinarith
      omega
    exact (Nat.le_div_iff_mul_le hK_pos).mpr hge
  · exact Nat.div_lt_of_lt_mul (by omega)

/-- The concrete wrap-boundary key `testWrapKeyVal` lies strictly below `testU`. -/
theorem testWrapKey_lt_U : testWrapKeyVal < testU := by
  have hcf := test_cubbiesPerFac_bounds.2
  have hprod : 2 ^ SuccinctWhp.bWhp testN * (cubbySize testN * cubbySize testN) = testN := by
    have h := numFac_mul_scale_pow12_eq (c := 0) (n_max := testN) le_rfl
    rw [test_logN, test_slabScale_pow12_eq] at h
    exact h
  have hinner : cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN) <
      2 * (cubbySize testN * cubbySize testN) := by
    have h2 : 2 ≤ cubbySize testN := by
      have := test_cubbiesPerFac_bounds.1
      omega
    nlinarith
  have hlt : testWrapKeyVal < 2 * testN := by
    unfold testWrapKeyVal
    calc 2 ^ SuccinctWhp.bWhp testN *
          (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN))
        < 2 ^ SuccinctWhp.bWhp testN * (2 * (cubbySize testN * cubbySize testN)) :=
          Nat.mul_lt_mul_of_pos_left hinner (Nat.two_pow_pos _)
      _ = 2 * (2 ^ SuccinctWhp.bWhp testN * (cubbySize testN * cubbySize testN)) := by ring
      _ = 2 * testN := by rw [hprod]
  unfold testU
  omega

private theorem testTheta_bot_at_zero (idx : Fin 32) (j : Fin (dTabKick 0)) :
    ((testTheta idx).bot j ⟨0, Nat.two_pow_pos _⟩).val = if j.val = 0 then 1 else 0 := by
  have hb_ge := test_bChar_ge
  have hmod : 1 % 2 ^ SuccinctWhp.bCharWhp testN = 1 :=
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  dsimp only [testTheta]
  by_cases hj : j.val = 0
  · simp [hj, hmod]
  · simp [hj]

private theorem test_evalSalted_val (idx : Fin 32)
    (p : Fin (2 ^ SuccinctWhp.bCharWhp testN) × Fin (2 ^ SuccinctWhp.w0Whp testU)) :
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp testU) (SuccinctWhp.w0Whp testU)
      (redBitsKick 0 testN) (cTabKick 0) (dTabKick 0) (SuccinctWhp.bCharWhp testN)
      (SuccinctWhp.bCharWhp testN) (2 ^ SuccinctWhp.bCharWhp testN) (testTheta idx) p).val =
      1 := by
  set b := SuccinctWhp.bCharWhp testN
  have h0symm : (Cslib.BitString.equivFin b).symm ⟨0, Nat.two_pow_pos b⟩ = 0 :=
    (Cslib.BitString.equivFin b).symm_apply_eq.mpr
      (Fin.ext (Cslib.BitString.val_equivFin_false b).symm)
  have htup : ∀ cs, Cslib.Probability.simpleTabTuple (testTheta idx).top cs =
      fun _ => ⟨0, Nat.two_pow_pos b⟩ := fun cs => by
    funext j
    unfold Cslib.Probability.simpleTabTuple Cslib.Probability.simpleTabEval
    have hsum : (∑ i : Fin (cTabKick 0 + 1),
        (Cslib.BitString.equivFin b).symm ((testTheta idx).top i j (cs i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        change (Cslib.BitString.equivFin b).symm ⟨0, Nat.two_pow_pos b⟩ = 0
        exact h0symm
    rw [hsum]
    exact Fin.ext (Cslib.BitString.val_equivFin_false b)
  unfold BitPackedDoubleTabulation.evalSalted
  rw [htup]
  unfold Cslib.Probability.simpleTabEval
  let j0 : Fin (dTabKick 0) := ⟨0, by decide⟩
  have hsum : (∑ j : Fin (dTabKick 0),
      (Cslib.BitString.equivFin b).symm ((testTheta idx).bot j ⟨0, Nat.two_pow_pos b⟩)) =
      (Cslib.BitString.equivFin b).symm ((testTheta idx).bot j0 ⟨0, Nat.two_pow_pos b⟩) := by
    refine Finset.sum_eq_single j0 (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
    have hj0 : (testTheta idx).bot j ⟨0, Nat.two_pow_pos b⟩ = ⟨0, Nat.two_pow_pos b⟩ :=
      Fin.ext (by rw [testTheta_bot_at_zero, ite_eq_right (fun hv => hne (Fin.ext hv))])
    rw [hj0, h0symm]
  rw [hsum, Equiv.apply_symm_apply, testTheta_bot_at_zero]
  rfl

/-- Every `evalSingleSeed` call on `testTheta` returns `1` whenever `1 ≤ sOut`. -/
theorem test_evalSingleSeed (idx : Fin 32) (salt xWord sOut : ℕ) (hs : 1 ≤ sOut) :
    evalSingleSeed 0 testU testN idx testTheta salt xWord sOut = 1 := by
  unfold evalSingleSeed
  dsimp only
  rw [test_evalSalted_val, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

private theorem test_evalFacSeed_ne_zero (xWord : ℕ) :
    evalFacSeed 0 testU testN testTheta xWord ≠ 0 := by
  have hb_ge := test_bChar_ge
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp testN :=
    (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hbF_pos : 0 < SuccinctWhp.bWhp testN := by
    have hbm := le_bMinKick 0
    have hgen : ∀ A : ℕ, 64 * A ^ 2 + 16 * A ≤ bMinKick 0 →
        A * Dynamic.logLogFactor testN ≤ SuccinctWhp.bCharWhp testN := fun A hAb =>
      SuccinctWhp.mul_logLogFactor_le_bCharWhp
        ((Nat.pow_le_pow_right two_pos hAb).trans (le_rfl : kickThreshold 0 ≤ testN))
    have h4 := hgen 4 (by omega)
    have hb4 : 4 * SuccinctWhp.bCharWhp testN ≤ Nat.log 2 testN := Nat.mul_div_le _ 4
    have hll := Dynamic.one_le_logLogFactor testN
    unfold SuccinctWhp.bWhp
    omega
  intro hzero
  have hbit := congrArg (fun n => n.testBit 0) hzero
  unfold evalFacSeed at hbit
  rw [dite_eq_left hs5] at hbit
  dsimp only at hbit
  rw [MultiLimbDoubleTabulation.testBit_evalMultiLimb (by omega) _ _ hbF_pos] at hbit
  simp only [Nat.zero_div, show (0 : ℕ) < 5 by decide, ↓reduceDIte, Nat.zero_mod,
    test_evalSalted_val] at hbit
  exact Bool.noConfusion hbit

private theorem test_intraNREquiv_zero (pfx : ℕ) :
    (intraNREquiv 0 testU testN testTheta pfx ⟨0, Nat.two_pow_pos _⟩).val = 1 := by
  have hK_ge2 : 2 ≤ 2 ^ cubbyExp testN := by
    have ⟨hcf_ge, hcf_lt⟩ := test_cubbiesPerFac_bounds
    change 2 ≤ cubbySize testN
    omega
  have hll := Dynamic.one_le_logLogFactor testN
  have hhalf_pos : 1 ≤ nrHalfLow (cubbyExp testN) := by
    unfold nrHalfLow cubbyExp
    omega
  have h2low : 1 < 2 ^ nrHalfLow (cubbyExp testN) := Nat.one_lt_two_pow (by omega)
  have h3ll : 1 ≤ 3 * Dynamic.logLogFactor testN := by omega
  have hxor : ∀ (x y : Fin (2 ^ nrHalfHigh (cubbyExp testN))),
      (x ^^^ y).val = x.val ^^^ y.val :=
    fun x y => Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)
  have hblk_step : ∀ (r : Fin 7) (b : ℕ) (hb : b < 2),
      (nrBlockEquiv (cubbyExp testN) (intraNRBlocks 0 testU testN testTheta pfx r)
        ⟨b, hb.trans_le hK_ge2⟩).val = 1 - b := by
    intro r b hb
    have hsp : nrSplitEquiv (cubbyExp testN) ⟨b, hb.trans_le hK_ge2⟩ =
        (⟨b, hb.trans_le h2low⟩, ⟨0, Nat.two_pow_pos _⟩) := by
      apply Prod.ext <;> apply Fin.ext
      · change FeistelQuotient.keyLow _ b = b
        rw [FeistelQuotient.keyLow, Nat.mod_eq_of_lt (hb.trans_le h2low)]
      · change FeistelQuotient.keyQuotient _ b = 0
        rw [FeistelQuotient.keyQuotient, Nat.div_eq_of_lt (hb.trans_le h2low)]
    have hpair : nrPairBlock (intraNRBlocks 0 testU testN testTheta pfx r)
        (⟨b, hb.trans_le h2low⟩, ⟨0, Nat.two_pow_pos _⟩) =
        (⟨1 - b, (by omega : 1 - b < 2).trans_le h2low⟩, ⟨0, Nat.two_pow_pos _⟩) := by
      unfold nrPairBlock
      simp only [Equiv.trans_apply, FeistelPerm.feistelRightEquiv_apply,
        FeistelPerm.feistelPairEquiv_apply, FeistelPerm.feistelPair]
      have hf0 : ((intraNRBlocks 0 testU testN testTheta pfx r).f₀
          ⟨b, hb.trans_le h2low⟩).val = 1 := test_evalSingleSeed _ _ _ _ h3ll
      have hf1 : ∀ y, ((intraNRBlocks 0 testU testN testTheta pfx r).f₁ y).val = 1 :=
        fun _ => test_evalSingleSeed _ _ _ _ h3ll
      have hf2 : ∀ x, ((intraNRBlocks 0 testU testN testTheta pfx r).f₂ x).val = 1 :=
        fun _ => test_evalSingleSeed _ _ _ _ h3ll
      apply Prod.ext <;> apply Fin.ext
      · simp only [FeistelPerm.val_feistelHead, hf1]
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> decide
      · rw [hxor, hxor, hf0, hf2]
        dsimp only
        decide
    unfold nrBlockEquiv
    simp only [Equiv.permCongr_def, Equiv.trans_apply, Equiv.symm_symm, hsp, hpair]
    change 1 - b + 2 ^ nrHalfLow (cubbyExp testN) * 0 = 1 - b
    omega
  have h2K_pos : 0 < 2 ^ cubbyExp testN := Nat.two_pow_pos _
  have hiter : ∀ (t : ℕ) (ht : t ≤ 7),
      (nrComposedEquiv (cubbyExp testN) t
        (fun i => intraNRBlocks 0 testU testN testTheta pfx ⟨i.val, i.isLt.trans_le ht⟩)
        ⟨0, h2K_pos⟩).val = t % 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [nrComposedEquiv_zero, Equiv.refl_apply, Nat.zero_mod]
    | succ t ih =>
      intro ht
      rw [nrComposedEquiv_succ, Equiv.trans_apply]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hprev := ih (Nat.le_of_succ_le ht)
      have hfin : nrComposedEquiv (cubbyExp testN) t
          (fun i => intraNRBlocks 0 testU testN testTheta pfx
            ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le ht)⟩)
          ⟨0, h2K_pos⟩ = ⟨t % 2, (Nat.mod_lt t (by decide)).trans_le hK_ge2⟩ :=
        Fin.ext hprev
      rw [hfin, hblk_step ⟨t, ht⟩ (t % 2) (Nat.mod_lt t (by decide))]
      omega
  exact hiter 7 le_rfl

/-- Concrete wrap-boundary witness checking `fullQuotBits testU testN = 2`,
`(encodeKey 0 testU testN testTheta uWrap).Valid testU testN`, and non-degenerate coordinates
`fac ≠ 0`, `cLocal = 1`, `bWrap = 1`, `sPref = 1`, and `quot = 1`. -/
theorem test_encode_wrap_coords :
    let uWrap : Fin testU := ⟨testWrapKeyVal, testWrapKey_lt_U⟩
    let ek := encodeKey 0 testU testN testTheta uWrap
    fullQuotBits testU testN = 2 ∧ ek.Valid testU testN ∧
    ek.fac ≠ 0 ∧ ek.cLocal = 1 ∧ ek.bWrap = 1 ∧ ek.sPref = 1 ∧ ek.quot = 1 := by
  intro uWrap ek
  have ⟨hcf_ge, hcf_lt⟩ := test_cubbiesPerFac_bounds
  have hcf_pos : 0 < cubbiesPerFac testN := by omega
  have hK_pos : 0 < cubbySize testN := Nat.two_pow_pos _
  have h1ltK : 1 < cubbySize testN := by omega
  have hdiv_f : testWrapKeyVal >>> SuccinctWhp.bWhp testN =
      cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN) := by
    unfold testWrapKeyVal
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hmod_f : testWrapKeyVal &&& (2 ^ SuccinctWhp.bWhp testN - 1) = 0 := by
    unfold testWrapKeyVal
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_mod_right]
  have huCub : (testWrapKeyVal >>> SuccinctWhp.bWhp testN) &&& (cubbySize testN - 1) =
      cubbiesPerFac testN := by
    rw [hdiv_f]
    change (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN)) &&&
      (2 ^ cubbyExp testN - 1) = cubbiesPerFac testN
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN)) % cubbySize testN = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcf_lt]
  have huRest2 : (testWrapKeyVal >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN =
      1 + cubbySize testN := by
    rw [hdiv_f, Nat.shiftRight_eq_div_pow]
    change (cubbiesPerFac testN + cubbySize testN * (1 + cubbySize testN)) / cubbySize testN = _
    rw [Nat.add_mul_div_left _ _ hK_pos, Nat.div_eq_of_lt hcf_lt, Nat.zero_add]
  have huSlot : ((testWrapKeyVal >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) &&&
      (cubbySize testN - 1) = 1 := by
    rw [huRest2]
    change (1 + cubbySize testN) &&& (2 ^ cubbyExp testN - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (1 + cubbySize testN) % cubbySize testN = 1
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1ltK]
  have hquot : ((testWrapKeyVal >>> SuccinctWhp.bWhp testN) >>> cubbyExp testN) >>>
      cubbyExp testN = 1 := by
    rw [huRest2, Nat.shiftRight_eq_div_pow]
    change (1 + cubbySize testN) / cubbySize testN = 1
    rw [Nat.add_div_right 1 hK_pos, Nat.div_eq_of_lt h1ltK]
  refine ⟨test_fullQuotBits, valid_encodeKey le_rfl testTheta uWrap, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ek, encodeKey, uWrap]
    rw [hmod_f, Nat.zero_xor]
    exact test_evalFacSeed_ne_zero _
  · dsimp only [ek, encodeKey, uWrap]
    have hb_ge := test_bChar_ge
    rw [huCub, test_evalSingleSeed 1 0 _ _ (by omega),
      max_eq_right hcf_pos, Nat.mod_eq_of_lt (by omega : 1 < cubbiesPerFac testN),
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · dsimp only [ek, encodeKey, uWrap]
    rw [huCub, max_eq_right hcf_pos, Nat.div_self hcf_pos]
  · dsimp only [ek, encodeKey, uWrap]
    refine (congrArg (fun x => (intraNREquiv 0 testU testN testTheta _ x).val) ?_).trans
      (test_intraNREquiv_zero _)
    apply Fin.ext
    dsimp only
    have hll := Dynamic.one_le_logLogFactor testN
    have hce : 1 ≤ cubbyExp testN := by
      unfold cubbyExp
      omega
    rw [huSlot, test_evalSingleSeed 2 0 _ (cubbyExp testN) hce, Nat.xor_self, Nat.zero_mod]
  · dsimp only [ek, encodeKey, uWrap]
    exact hquot

end CslibFrontierTests.DataStructure.WordRAM.KickTreeQuotientCode

end
