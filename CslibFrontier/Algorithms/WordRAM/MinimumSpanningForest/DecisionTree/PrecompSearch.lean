/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.PrecompMaskSearch
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Word-RAM Optimal Decision-Tree Search and Precomputation (`precomputeDTProg`)

Implements and verifies the top-level optimal MSF decision-tree table builder `precomputeDTProg`
as steps toward [PettieRamachandran2002], Theorem 5.8 (#8624; Section 4.1, p. 23 and Section 5.1,
pp. 25–26, Corollary 5.6 and Theorem 5.8), reusing `Memory.allocBlockDirty`, `iterate`,
`DecisionTree.PrecompKruskal`, `DecisionTree.PrecompEval`, and `DecisionTree.PrecompMaskSearch`.

## Main definitions

* `precomputeDTProg`: Word-RAM routine building the complete optimal-`MSFDT` lookup table for all
  simple graphs on `v ≤ r0` vertices (`mask < 2 ^ r0.choose 2`).
* `precomputeDTProgSafe`: clean word-fit precondition `Fits w (s.frontier + dtPrecompCost r0)`.
* `precomputeDTProgSafe_iff`: equivalence characterizing `precomputeDTProgSafe`.

## Main results

* `precomputeDTProg_spec`: framed specification proving `HoldsDTTable r0 tableBase s'.mem` and
  `DTTableInBounds r0 tableBase s'.frontier s'.mem` in `dtPrecompCost r0` time and frontier
  growth, modifying no cells below `s.frontier`.
* `realizes_precomputeDTProg`: uniform `Realizes .exact` certificate with `work = 0`.

## References

* [Seth Pettie and Vijaya Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), pp. 16–34, 2002][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Double-Exponential Arithmetic Bounds for `dtPrecompCost` -/

private theorem le_dtPrecompCost_of_exp_le {r0 k x : ℕ} (hr2 : 2 ≤ r0)
    (hk : k ≤ 4 * r0 ^ 4 + 16) (hx : x ≤ 2 ^ (2 ^ k)) : x ≤ dtPrecompCost r0 := by
  have hnot1 : ¬ (r0 ≤ 1) := by omega
  dsimp only [dtPrecompCost]
  simp only [hnot1, ↓reduceIte]
  exact hx.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk))

private theorem dtArith_poly_helper {r0 e mE mD P ee s2d T : ℕ}
    (h16 : 16 ≤ P) (hT : 1 ≤ T)
    (hr0 : r0 ≤ P) (he : e ≤ P) (hmE : mE ≤ P) (hmD : mD ≤ P) (hee : ee ≤ P) (hs2d : s2d ≤ P) :
    5 * mE + (1 + 2 * e) + (3 + ee * (2 + 7 * e + r0 + e * (5 + 2 * r0)) + e * (1 + 2 * e)) ≤
      21 * P ^ 3 ∧
    (mD + 1) * (2 * s2d + 1 + T * (5 + 2 * e + 9 * s2d + ee * (4 + 5 * mD))) ≤
      26 * P ^ 3 * T ∧ r0 * (1 + 2 * r0) + 2 ≤ 4 * P ^ 2 := by
  have h16P : 16 * P ≤ P ^ 2 := (Nat.mul_le_mul_right P h16).trans_eq (sq P).symm
  have h16P2 : 16 * P ^ 2 ≤ P ^ 3 := (Nat.mul_le_mul_right (P ^ 2) h16).trans_eq (by ring)
  have h1 : e * (5 + 2 * r0) ≤ P * (5 + 2 * P) := Nat.mul_le_mul he (by omega)
  have h2 : ee * (2 + 7 * e + r0 + e * (5 + 2 * r0)) ≤ 2 * P + 13 * P ^ 2 + 2 * P ^ 3 :=
    (Nat.mul_le_mul hee (by omega : _ ≤ 2 + 8 * P + P * (5 + 2 * P))).trans_eq (by ring)
  have h3 : e * (1 + 2 * e) ≤ P + 2 * P ^ 2 :=
    (Nat.mul_le_mul he (by omega : _ ≤ 1 + 2 * P)).trans_eq (by ring)
  have h4 : ee * (4 + 5 * mD) ≤ 4 * P + 5 * P ^ 2 :=
    (Nat.mul_le_mul hee (by omega : _ ≤ 4 + 5 * P)).trans_eq (by ring)
  have hr : r0 * (1 + 2 * r0) ≤ P + 2 * P ^ 2 :=
    (Nat.mul_le_mul hr0 (by omega : _ ≤ 1 + 2 * P)).trans_eq (by ring)
  have hm : 5 + 2 * e + 9 * s2d + ee * (4 + 5 * mD) ≤ 10 * P ^ 2 := by omega
  have hTm : T * (5 + 2 * e + 9 * s2d + ee * (4 + 5 * mD)) ≤ 10 * P ^ 2 * T :=
    (Nat.mul_le_mul_left T hm).trans_eq (by ring)
  have h2P : 2 * s2d + 1 ≤ 3 * P ^ 2 * T :=
    (by omega : 2 * s2d + 1 ≤ 3 * P ^ 2).trans (Nat.le_mul_of_pos_right _ hT)
  have h5 : 2 * s2d + 1 + T * (5 + 2 * e + 9 * s2d + ee * (4 + 5 * mD)) ≤ 13 * P ^ 2 * T :=
    (Nat.add_le_add h2P hTm).trans_eq (by ring)
  have h6 : (mD + 1) * (13 * P ^ 2 * T) ≤ 2 * P * (13 * P ^ 2 * T) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, (Nat.mul_le_mul_left _ h5).trans (h6.trans_eq (by ring)), by omega⟩

private theorem dtPrecompArithBounds_core {r0 e A B P T : ℕ} (h16 : 16 ≤ A) (hB : B = 2 * A)
    (hP : P = 2 ^ A) (hT : T = 2 ^ (2 ^ B))
    (hr0 : r0 ≤ P) (he : e ≤ P) (hmE : r0.choose 2 ≤ P) (hmD : (r0.choose 2).choose 2 ≤ P)
    (hee : e ^ e ≤ P) (hs2d : 2 ^ (r0.choose 2).choose 2 ≤ P)
    (hsk : (e.choose 2) ^ (2 ^ (r0.choose 2).choose 2 - 1) ≤ T) :
    5 * r0.choose 2 + (1 + 2 * e) + (3 + e ^ e * (2 + 7 * e + r0 + e * (5 + 2 * r0)) +
      e * (1 + 2 * e) + ((r0.choose 2).choose 2 + 1) * (2 * 2 ^ (r0.choose 2).choose 2 + 1 +
        (e.choose 2) ^ (2 ^ (r0.choose 2).choose 2 - 1) *
          (5 + 2 * e + 9 * 2 ^ (r0.choose 2).choose 2 +
            e ^ e * (4 + 5 * (r0.choose 2).choose 2)))) ≤ 2 ^ (2 ^ (B + 11)) ∧
    r0 * (1 + 2 * r0) + 2 ≤ 4 * P ^ 2 := by
  have h16_P : 16 ≤ P := by wram_omega [show (16 : ℕ) = 2 ^ 4 by decide]
  have hT_pos : 1 ≤ T := by wram_omega
  obtain ⟨hp1, hp2, hp3⟩ := dtArith_poly_helper h16_P hT_pos hr0 he hmE hmD hee hs2d
  have hp2' := (Nat.mul_le_mul_left ((r0.choose 2).choose 2 + 1)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsk) (2 * 2 ^ (r0.choose 2).choose 2 + 1))).trans
    hp2
  have hP3 : P ^ 3 ≤ 2 ^ (2 * B) := by
    have h2 : P ^ 2 = 2 ^ B := by rw [sq, hP, ← Nat.pow_add, show A + A = B by omega]
    have h3 : P ≤ 2 ^ B := by wram_omega
    rw [show P ^ 3 = P ^ 2 * P by ring]
    exact (Nat.mul_le_mul h2.le h3).trans_eq (by rw [← Nat.pow_add, two_mul])
  have h1 := (Nat.mul_le_mul_left 21 hP3).trans (Nat.le_mul_of_pos_right _ hT_pos)
  have h2 := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 26 hP3)
  have h47_sum : 47 * 2 ^ (2 * B) * T = 21 * 2 ^ (2 * B) * T + 26 * 2 ^ (2 * B) * T := by ring
  have htot := (Nat.add_le_add hp1 hp2').trans ((Nat.add_le_add h1 h2).trans_eq h47_sum.symm)
  have h47 : 47 * 2 ^ (2 * B) * T ≤ 2 ^ (2 ^ (B + 11)) := by
    have : 2 ^ (2 * B + 6) = 2 ^ (2 * B) * 64 := by rw [Nat.pow_add]
    have hm := (Nat.mul_le_mul_right T (by omega : 47 * 2 ^ (2 * B) ≤ 2 ^ (2 * B + 6))).trans_eq
      (by rw [hT, Nat.mul_comm, ← Nat.pow_add])
    have h2 : 2 ^ (B + 11) = 2 ^ B * 2048 := by rw [Nat.pow_add]
    exact hm.trans (by wram_omega [Nat.lt_two_pow_self (n := B)])
  exact ⟨by simpa only [Nat.add_assoc] using htot.trans h47, hp3⟩

private theorem dtPrecompCost_tot_helper {r0 mE K x : ℕ} (hr2 : 2 ≤ r0)
    (hmE : 2 ^ mE ≤ 2 ^ (r0 ^ 4)) (hKlo : r0 ^ 4 + 1 ≤ K) (hKhi : K ≤ 2 * r0 ^ 4 + 11)
    (hx : x ≤ 2 ^ (2 ^ K)) : x + 2 ^ mE * 2 ^ (2 ^ K) ≤ dtPrecompCost r0 := by
  have hnot1 : ¬ (r0 ≤ 1) := by omega
  rw [show dtPrecompCost r0 = 2 ^ (2 ^ (4 * r0 ^ 4 + 16)) by
    simp only [dtPrecompCost, hnot1, ↓reduceIte]]
  have h1 : 1 + 2 ^ mE ≤ 2 ^ (r0 ^ 4 + 1) := by wram_omega
  have hmul : (1 + 2 ^ mE) * 2 ^ (2 ^ K) ≤ 2 ^ (2 ^ K + r0 ^ 4 + 1) :=
    (Nat.mul_le_mul_right _ h1).trans_eq (by rw [Nat.mul_comm, ← Nat.pow_add, add_assoc])
  have hexp : 2 ^ K + r0 ^ 4 + 1 ≤ 2 ^ (4 * r0 ^ 4 + 16) := by
    wram_omega [Nat.lt_two_pow_self (n := K)]
  exact ((Nat.add_le_add_right hx _).trans_eq (by rw [Nat.add_mul, Nat.one_mul])).trans
    (hmul.trans (Nat.pow_le_pow_right (by decide) hexp))

private theorem dtPrecompArithBounds {r0 e : ℕ} (hr2 : 2 ≤ r0) (he : e ≤ r0.choose 2) :
    let maxE := r0.choose 2
    let maxD := maxE.choose 2
    let numMasks := 2 ^ maxE
    let wsSz := 9 * maxE + 2 * maxD + 3 * 2 ^ maxD + r0 + 1
    (e ^ e + (2 + e + 2 * (2 ^ maxD - 1) + 2 ^ maxD) ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 5))) ∧
    (e ^ e + 1 ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 5))) ∧
    ((e.choose 2) ^ (2 ^ maxD - 1) + 1 ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 11))) ∧
    (5 * maxE + (1 + 2 * e) + (3 + e ^ e * (2 + 7 * e + r0 + e * (5 + 2 * r0)) +
      e * (1 + 2 * e) + (maxD + 1) * (2 * 2 ^ maxD + 1 + (e.choose 2) ^ (2 ^ maxD - 1) *
        (5 + 2 * e + 9 * 2 ^ maxD + e ^ e * (4 + 5 * maxD)))) ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 11))) ∧
    (5 * maxE + 9 ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 11))) ∧ (1 ≤ maxE) ∧
    (numMasks + wsSz + numMasks * 2 ^ (2 ^ (2 * r0 ^ 4 + 5)) ≤ dtPrecompCost r0) ∧
    (r0 * (1 + 2 * r0) + numMasks * 2 ^ (2 ^ (2 * r0 ^ 4 + 11)) + 2 ≤ dtPrecompCost r0) := by
  dsimp only
  have hc2 : ∀ n : ℕ, n.choose 2 ≤ n ^ 2 := fun n => by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ 2).trans
      ((Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans_eq (sq n).symm)
  have h16 : 16 ≤ r0 ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hr2 4)
  have h16_P : 16 ≤ 2 ^ (r0 ^ 4) := by wram_omega [show (16 : ℕ) = 2 ^ 4 by decide]
  have hr0_sq : r0 ^ 2 ≤ r0 ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmaxE_pos : 1 ≤ r0.choose 2 := Nat.choose_pos hr2
  have hmaxE_le : r0.choose 2 ≤ r0 ^ 2 := hc2 r0
  have he_sq_A : e ^ 2 ≤ r0 ^ 4 := (Nat.pow_le_pow_left (he.trans hmaxE_le) 2).trans_eq (by ring)
  have hmaxD_le : (r0.choose 2).choose 2 ≤ r0 ^ 4 :=
    (hc2 _).trans ((Nat.pow_le_pow_left hmaxE_le 2).trans_eq (by ring))
  have hr0_P : r0 ≤ 2 ^ (r0 ^ 4) :=
    (Nat.le_self_pow (by decide) r0).trans (hr0_sq.trans Nat.lt_two_pow_self.le)
  have he_P : e ≤ 2 ^ (r0 ^ 4) := ((he.trans hmaxE_le).trans hr0_sq).trans Nat.lt_two_pow_self.le
  have hmaxE_P : r0.choose 2 ≤ 2 ^ (r0 ^ 4) := (hmaxE_le.trans hr0_sq).trans Nat.lt_two_pow_self.le
  have hmaxD_P : (r0.choose 2).choose 2 ≤ 2 ^ (r0 ^ 4) := hmaxD_le.trans Nat.lt_two_pow_self.le
  have hee_P : e ^ e ≤ 2 ^ (r0 ^ 4) :=
    ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le e).trans_eq
      (by rw [← Nat.pow_mul, sq])).trans (Nat.pow_le_pow_right (by decide) he_sq_A)
  have h2d_P : 2 ^ (r0.choose 2).choose 2 ≤ 2 ^ (r0 ^ 4) := by wram_omega
  have h2e_P : 2 ^ r0.choose 2 ≤ 2 ^ (r0 ^ 4) := by wram_omega
  have hsk : (e.choose 2) ^ (2 ^ (r0.choose 2).choose 2 - 1) ≤ 2 ^ (2 ^ (2 * r0 ^ 4)) := by
    have hb := ((Nat.choose_le_choose 2 he).trans hmaxD_le).trans Nat.lt_two_pow_self.le
    calc (e.choose 2) ^ (2 ^ (r0.choose 2).choose 2 - 1)
        ≤ (2 ^ (r0 ^ 4)) ^ (2 ^ (r0.choose 2).choose 2 - 1) := Nat.pow_le_pow_left hb _
      _ ≤ (2 ^ (r0 ^ 4)) ^ (2 ^ (r0 ^ 4)) :=
          Nat.pow_le_pow_right Nat.one_le_two_pow ((Nat.sub_le _ 1).trans h2d_P)
      _ ≤ 2 ^ (2 ^ (r0 ^ 4) * 2 ^ (r0 ^ 4)) := by
          rw [← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 ^ (2 * r0 ^ 4)) := by rw [← Nat.pow_add, two_mul]
  obtain ⟨hbig, hr0_bd⟩ := dtPrecompArithBounds_core h16 rfl rfl rfl
    hr0_P he_P hmaxE_P hmaxD_P hee_P h2d_P hsk
  have h2_5 := Nat.lt_two_pow_self (n := 2 * r0 ^ 4 + 5)
  have h2_11 := Nat.lt_two_pow_self (n := 2 * r0 ^ 4 + 11)
  have h8 : 2 ^ (r0 ^ 4 + 3) = 2 ^ (r0 ^ 4) * 8 := by rw [Nat.pow_add]
  have hfr : e ^ e + (2 + e + 2 * (2 ^ (r0.choose 2).choose 2 - 1) + 2 ^ (r0.choose 2).choose 2) ≤
      2 ^ (2 ^ (2 * r0 ^ 4 + 5)) := by wram_omega
  have hns_le : (e.choose 2) ^ (2 ^ (r0.choose 2).choose 2 - 1) + 1 ≤
      2 ^ (2 ^ (2 * r0 ^ 4 + 11)) := by
    have : 2 ^ (2 * r0 ^ 4) < 2 ^ (2 * r0 ^ 4 + 11) := by wram_omega
    wram_omega [hsk]
  have htot1 := dtPrecompCost_tot_helper hr2 h2e_P (by omega) (by omega)
    (show 2 ^ r0.choose 2 + (9 * r0.choose 2 + 2 * (r0.choose 2).choose 2 +
        3 * 2 ^ (r0.choose 2).choose 2 + r0 + 1) ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 5)) by
      have : 2 ^ (r0 ^ 4) * 32 ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 5)) :=
        (Nat.pow_add 2 (r0 ^ 4) 5).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      omega)
  have htot2 := dtPrecompCost_tot_helper hr2 h2e_P (by omega) (by omega)
    (show r0 * (1 + 2 * r0) + 2 ≤ 2 ^ (2 ^ (2 * r0 ^ 4 + 11)) by
      have : 2 ^ (2 * r0 ^ 4 + 2) = 2 ^ (2 * r0 ^ 4) * 4 := by rw [Nat.pow_add]
      have hP2 : (2 ^ (r0 ^ 4)) ^ 2 = 2 ^ (2 * r0 ^ 4) := by rw [← Nat.pow_mul, Nat.mul_comm]
      wram_omega [hP2 ▸ hr0_bd])
  exact ⟨hfr, by wram_omega, hns_le, hbig, by wram_omega, hmaxE_pos, htot1, by omega⟩

/-! ## Section 2: Per-Mask Dispatch and Table Construction Loop -/

private def dtProcessMaskStep (x : DTPrecompEnv × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read x.1.bufA.tableBase
  let e ← dtDecodeMaskProg ⟨x.1.bufA.r0PairA, x.1.bufA.r0PairB, x.1.bufA.edgeU,
    x.1.bufA.edgeV, x.1.bufA.edgePair, x.2, x.1.maxE⟩
  if e ≤ 1 then
    dtWriteTrivialEntry (x.1.bufA.tableBase, x.2, e, x.1.bufA.edgePair)
    pure (x.2 + 1)
  else
    let _ ← dtFillPowProg ⟨x.1.bufC.powEArr, e, e⟩
    dtBuildAndSearchProg ⟨x.1, x.2, e⟩
    pure (x.2 + 1)

private def dtProcessMaskStepSafe (w : ℕ) (x : DTPrecompEnv × ℕ) (s : Memory.State) : Prop :=
  let dArgs : DTDecodeMaskArgs := ⟨x.1.bufA.r0PairA, x.1.bufA.r0PairB, x.1.bufA.edgeU,
    x.1.bufA.edgeV, x.1.bufA.edgePair, x.2, x.1.maxE⟩
  let e := (Memory.spec 0).clientResult s (dtDecodeMaskProg dArgs)
  let s1 := (Memory.spec 0).clientState s (dtDecodeMaskProg dArgs)
  let s2 := (Memory.spec 0).clientState s1 (dtFillPowProg ⟨x.1.bufC.powEArr, e, e⟩)
  Fits w 2 ∧ Fits w (x.2 + 1) ∧ x.1.bufA.tableBase < s.frontier ∧
  dtDecodeMaskProgSafe w dArgs s ∧
  (e ≤ 1 → dtWriteTrivialEntrySafe w (x.1.bufA.tableBase, x.2, e, x.1.bufA.edgePair) s1) ∧
  (¬e ≤ 1 → dtFillPowProgSafe w ⟨x.1.bufC.powEArr, e, e⟩ s1 ∧
    dtBuildAndSearchProgSafe w ⟨x.1, x.2, e⟩ s2)

private theorem realizes_dtProcessMaskStep : Realizes .exact
    dtProcessMaskStep (appendWords dtPrecompEnvWords WordEncoding.encode)
    WordEncoding.encode dtProcessMaskStepSafe (fun _ _ => 0) := by
  unfold dtProcessMaskStep
  realize [realizes_dtDecodeMaskProg, realizes_dtWriteTrivialEntry,
    realizes_dtFillPowProg, realizes_dtBuildAndSearchProg]
  all_goals
    obtain ⟨h2, hidx, htb, hdec, htriv, hbig⟩ := h
    first
    | exact hdec | exact htriv (by omega)
    | exact (hbig (by omega)).1 | exact (hbig (by omega)).2 | fits

/-- Nontrivial (`2 ≤ e`) branch of `dtProcessMaskStep`: populates `powEArr` with `e ^ 0 .. e ^ e`
and invokes `dtBuildAndSearchProg` to write the optimal decision-tree entry for `mask`. -/
theorem dtProcessMask_nontrivial_spec {w baseFront mask e : ℕ}
    {env : DTPrecompEnv} {s1 : Memory.State}
    (h2 : Fits w 2) (hwf1 : Memory.WellFormed w s1) (hlay : DTEnvLayout env baseFront)
    (hbf_lt : baseFront ≤ s1.frontier) (hmask : mask < env.numMasks)
    (hfit_nm : Fits w env.numMasks) (hfit_cost : Fits w (dtPrecompCost env.r0))
    (hfit_dt : Fits w (s1.frontier + 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5))))
    (he2 : 2 ≤ e) (he_le : e ≤ env.maxE) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (hdec_arr : ∀ j (hj : j < (maskEdgePairs env.r0 mask).length),
      s1.mem (env.bufA.edgeU + j) = (maskEdgePairs env.r0 mask)[j].1.val ∧
      s1.mem (env.bufA.edgeV + j) = (maskEdgePairs env.r0 mask)[j].2.val ∧
      s1.mem (env.bufA.edgePair + j) =
        pairIdx (maskEdgePairs env.r0 mask)[j].1.val (maskEdgePairs env.r0 mask)[j].2.val) :
    let s2 := (Memory.spec 0).clientState s1 (dtFillPowProg ⟨env.bufC.powEArr, e, e⟩)
    let S := {a | (env.bufA.edgeU ≤ a ∧ a < baseFront) ∨
      a = env.bufA.tableBase + mask ∨ s1.frontier ≤ a}
    let C_bs := 2 + e ^ e * (2 + 7 * e + env.r0 + e * (5 + 2 * env.r0)) + e * (1 + 2 * e) +
      (env.maxD + 1) * (2 * 2 ^ env.maxD + 1 + (e.choose 2) ^ (2 ^ env.maxD - 1) *
        (5 + 2 * e + 9 * 2 ^ env.maxD + e ^ e * (4 + 5 * env.maxD)))
    dtFillPowProgSafe w ⟨env.bufC.powEArr, e, e⟩ s1 ∧
    dtBuildAndSearchProgSafe w ⟨env, mask, e⟩ s2 ∧
    Memory.FramedTriple w s1
      (do
        let _ ← dtFillPowProg ⟨env.bufC.powEArr, e, e⟩
        dtBuildAndSearchProg ⟨env, mask, e⟩
        pure (mask + 1))
      ((1 + 2 * e) + (C_bs + 0)) S fun res s' =>
      res = mask + 1 ∧ s1.frontier ≤ s'.frontier ∧
      s'.frontier ≤ s1.frontier + 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5)) ∧
      Memory.WellFormed w s' ∧
      DTMaskEntryValid env.r0 env.bufA.tableBase mask (optDepth (endsOfMask env.r0 mask)) s' ∧
      s1.frontier ≤ s'.mem (env.bufA.tableBase + mask) := by
  intro s2 S C_bs
  have hr2 := hlay.1
  have hmaxE := hlay.2.1
  have hnm := hlay.2.2.1
  have hmaxD := hlay.2.2.2.1
  obtain ⟨htb_r0, hr0a_b, hr0b_u, hu_v, hv_ep, -, hep_pe, -, hep_ws, -⟩ := hlay.edges_bounds
  obtain ⟨-, -, -, -, -, -, hpe_ws, -, hu_ap, -, -⟩ := hlay.work_bounds
  obtain ⟨har'_fr, har'_ee, har'_ns, -, _, _, _, _⟩ := dtPrecompArithBounds hr2 (hmaxE ▸ he_le)
  rw [← hmaxE, ← hmaxD] at har'_fr
  have hfit_e1 : Fits w (e + 1) := by
    fits [hnm ▸ hfit_nm, Nat.lt_two_pow_self (n := env.maxE)]
  have hfit_ee : Fits w (e ^ e + 1) :=
    hfit_cost.of_le (le_dtPrecompCost_of_exp_le hr2 (by omega) har'_ee)
  have hfit_ns : Fits w ((e.choose 2) ^ (2 ^ env.maxD - 1) + 1) := by
    rw [hmaxD, hmaxE]
    exact hfit_cost.of_le (le_dtPrecompCost_of_exp_le hr2 (by omega) har'_ns)
  have hfp_safe : dtFillPowProgSafe w ⟨env.bufC.powEArr, e, e⟩ s1 := by
    rw [dtFillPowProgSafe_iff]
    dsimp only
    exact ⟨h2, hfit_e1, by omega, by fits, by omega⟩
  have hfp_tri := dtFillPowProg_spec hwf1 hfp_safe
  obtain ⟨_, _, hfp_mod, _, hfp_fr, hfp_wf, hfp_arr⟩ := framedTriple_iff_realization.mp hfp_tri
  dsimp only at hfp_mod hfp_fr hfp_arr
  have hfp_sub : Set.Ico env.bufC.powEArr (env.bufC.powEArr + e + 1) ⊆ S :=
    fun a ha => by region_omega
  have hfp_pres_ev : ∀ a < baseFront, a < env.bufC.powEArr → s2.mem a = s1.mem a :=
    fun a ha1 ha2 => hfp_mod.mem_eq_of_not_mem (by omega) (by region_omega)
  obtain ⟨hbs_safe, hbs_tri⟩ := dtBuildAndSearchProg_spec (w := w) (baseFront := baseFront)
    (mask := mask) (e := e) h2 hfp_wf hlay (by rw [hfp_fr]; exact hbf_lt) he2 he_le he_eq hmask
    hfit_nm hfit_ee hfit_ns (by rw [hfp_fr]; fits) hfp_arr
    (fun j hj => have := (he_eq ▸ hj).trans_le he_le
      ⟨(hfp_pres_ev _ (by omega) (by omega)).trans (hdec_arr j hj).1,
       (hfp_pres_ev _ (by omega) (by omega)).trans (hdec_arr j hj).2.1⟩)
    (fun j hj => have := (he_eq ▸ hj).trans_le he_le
      (hfp_pres_ev _ (by omega) (by omega)).trans (hdec_arr j hj).2.2)
  have hbs_sub : {a | (env.bufB.allPairA ≤ a ∧ a < baseFront) ∨
      a = env.bufA.tableBase + mask ∨ s2.frontier ≤ a} ⊆ S := fun a ha => by region_omega
  refine ⟨hfp_safe, hbs_safe, hfp_tri.seq hfp_sub (hbs_tri.call (c₂ := 0) hbs_sub
    fun _ _ ⟨hs3_fr, hs3_wf, hs3_val, hs3_ptr, hs3_ge⟩ _ =>
      Memory.FramedTriple.pure ⟨rfl, hfp_fr ▸ hs3_ge, by rw [hfp_fr] at hs3_fr; omega,
        hs3_wf, hs3_val, hfp_fr ▸ hs3_ptr⟩)⟩

private theorem dtProcessMaskStep_spec {w baseFront mask : ℕ}
    {env : DTPrecompEnv} {s : Memory.State}
    (h2 : Fits w 2) (hwf : Memory.WellFormed w s) (hlay : DTEnvLayout env baseFront)
    (hbf_lt : baseFront ≤ s.frontier) (hmask : mask < env.numMasks) (hfit_nm : Fits w env.numMasks)
    (hfit_cost : Fits w (dtPrecompCost env.r0))
    (hfit_dt : Fits w (s.frontier + 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5))))
    (hpairs_r0 : HoldsAllPairs env.r0 env.bufA.r0PairA env.bufA.r0PairB s.mem) :
    let S := {a | (env.bufA.edgeU ≤ a ∧ a < baseFront) ∨
      a = env.bufA.tableBase + mask ∨ s.frontier ≤ a}
    dtProcessMaskStepSafe w (env, mask) s ∧ Memory.FramedTriple w s (dtProcessMaskStep (env, mask))
      (2 ^ (2 ^ (2 * env.r0 ^ 4 + 11))) S fun res s' =>
      res = mask + 1 ∧ s.frontier ≤ s'.frontier ∧
      s'.frontier ≤ s.frontier + 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5)) ∧
      Memory.WellFormed w s' ∧
      DTMaskEntryValid env.r0 env.bufA.tableBase mask (optDepth (endsOfMask env.r0 mask)) s' ∧
      s.frontier ≤ s'.mem (env.bufA.tableBase + mask) := by
  have hr2 := hlay.1
  have hmaxE := hlay.2.1
  have hnm := hlay.2.2.1
  have hmaxD := hlay.2.2.2.1
  obtain ⟨htb_r0, hr0a_b, hr0b_u, hu_v, hv_ep, -, hep_pe, -, hep_ws, -⟩ := hlay.edges_bounds
  obtain ⟨-, -, -, -, -, -, hpe_ws, -, hu_ap, -, -⟩ := hlay.work_bounds
  have hfit_mE1 : Fits w (env.maxE + 1) := by
    fits [hnm ▸ hfit_nm, Nat.lt_two_pow_self (n := env.maxE)]
  let dArgs : DTDecodeMaskArgs := ⟨env.bufA.r0PairA, env.bufA.r0PairB, env.bufA.edgeU,
    env.bufA.edgeV, env.bufA.edgePair, mask, env.maxE⟩
  have hdec_safe : dtDecodeMaskProgSafe w dArgs s := by
    rw [dtDecodeMaskProgSafe_iff]
    dsimp only [dArgs]
    exact ⟨h2, hfit_mE1, by omega, by omega, by omega, by omega, by omega⟩
  have hdec_tri := dtDecodeMaskProg_spec hwf hdec_safe hmaxE hpairs_r0
    (.inl (hmaxE ▸ by wram_omega)) (.inl (hmaxE ▸ by wram_omega)) (.inl (hmaxE ▸ by wram_omega))
    (.inr (hmaxE ▸ by wram_omega)) (.inr (hmaxE ▸ by wram_omega)) (.inr (hmaxE ▸ by wram_omega))
    (.inr (hmaxE ▸ by wram_omega)) (.inr (hmaxE ▸ by wram_omega)) (.inr (hmaxE ▸ by wram_omega))
  let e := (Memory.spec 0).clientResult s (dtDecodeMaskProg dArgs)
  let s1 := (Memory.spec 0).clientState s (dtDecodeMaskProg dArgs)
  obtain ⟨_, _, _, hda, hdec_fr, hdec_wf, hdec_arr⟩ := framedTriple_iff_realization.mp hdec_tri
  dsimp only [dArgs] at hda hdec_arr
  have he_le : e ≤ env.maxE := by
    dsimp only [e]
    rw [hda, hmaxE, length_maskEdgePairs]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have h4_le_exp : 4 ≤ 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5)) := by
    wram_omega [show (4 : ℕ) = 2 ^ 2 by decide, Nat.lt_two_pow_self (n := 2 * env.r0 ^ 4 + 5)]
  let S := {a | (env.bufA.edgeU ≤ a ∧ a < baseFront) ∨
    a = env.bufA.tableBase + mask ∨ s.frontier ≤ a}
  have hdec_sub : (Set.Ico env.bufA.edgeU (env.bufA.edgeU + env.maxE) ∪
      Set.Ico env.bufA.edgeV (env.bufA.edgeV + env.maxE) ∪
      Set.Ico env.bufA.edgePair (env.bufA.edgePair + env.maxE)) ⊆ S :=
    fun a ha => by region_omega
  obtain ⟨_, _, _, har_step, har_triv, _, _, _⟩ := dtPrecompArithBounds hr2 (hmaxE ▸ he_le)
  rw [← hmaxE, ← hmaxD] at har_step
  rw [← hmaxE] at har_triv
  by_cases he1 : e ≤ 1
  · obtain ⟨htr_safe, htr_tri⟩ := dtWriteTrivialEntry_spec (w := w) (r0 := env.r0)
      (tableBase := env.bufA.tableBase) (mask := mask) (e := e) (edgePair := env.bufA.edgePair)
      h2 hdec_wf he1 hda (by rw [hdec_fr, ← hmaxE, ← hnm]; omega)
      (by rw [← hmaxE, ← hnm]; exact hmask)
      (by omega) (.inl (by rw [← hmaxE, ← hnm]; omega))
      (by rw [hdec_fr]; fits) (fun j hj => (hdec_arr j hj).2.2)
    have hopt0 : optDepth (endsOfMask env.r0 mask) = 0 :=
      optDepth_eq_zero_of_le_one (by rw [← hda]; exact he1) _
    refine ⟨⟨h2, by fits, by dsimp only; omega, hdec_safe, fun _ => htr_safe,
      fun h => absurd he1 h⟩, ?_⟩
    dsimp only [dtProcessMaskStep]
    refine (Memory.FramedTriple.read_bind (by omega) (hdec_tri.seq hdec_sub (c₂ := 8 + 0) (by
      change Memory.FramedTriple w s1 (if e ≤ 1 then _ else _) (8 + 0) S _
      simp only [he1, ↓reduceIte]
      exact htr_tri.call (c₂ := 0) (fun a ha => by region_omega)
        fun _ _ ⟨hs2_fr, hs2_wf, hs2_ptr, hs2_val⟩ _ =>
          Memory.FramedTriple.pure ⟨rfl, by omega, by omega, hs2_wf, hopt0 ▸ hs2_val,
            by rw [hs2_ptr, hdec_fr]⟩))).mono (by dsimp only [dArgs]; omega) fun _ _ h => h
  · obtain ⟨hfp_safe, hbs_safe, hnt_tri⟩ := dtProcessMask_nontrivial_spec h2 hdec_wf hlay
      (hdec_fr.symm ▸ hbf_lt) hmask hfit_nm hfit_cost (hdec_fr.symm ▸ hfit_dt)
      (by omega) he_le hda hdec_arr
    refine ⟨⟨h2, by fits, by dsimp only; omega, hdec_safe, fun h => absurd h he1,
      fun _ => ⟨hfp_safe, hbs_safe⟩⟩, ?_⟩
    dsimp only [dtProcessMaskStep]
    let C_bs := 2 + e ^ e * (2 + 7 * e + env.r0 + e * (5 + 2 * env.r0)) + e * (1 + 2 * e) +
      (env.maxD + 1) * (2 * 2 ^ env.maxD + 1 + (e.choose 2) ^ (2 ^ env.maxD - 1) *
        (5 + 2 * e + 9 * 2 ^ env.maxD + e ^ e * (4 + 5 * env.maxD)))
    refine (Memory.FramedTriple.read_bind (by omega) (hdec_tri.seq hdec_sub
      (c₂ := (1 + 2 * e) + (C_bs + 0)) (by
        change Memory.FramedTriple w s1 (if e ≤ 1 then _ else _) ((1 + 2 * e) + (C_bs + 0)) S _
        simp only [he1, ↓reduceIte]
        simpa only [hdec_fr] using hnt_tri))).mono (by wram_omega) fun _ _ h => h

private def dtPrecompTrivial (_ : Unit) : Memory.Prog ℕ := do
  let tblBlk ← Memory.allocBlockDirty 1
  let epBlk ← Memory.allocBlockDirty 3
  Memory.write tblBlk.base epBlk.base
  Memory.write epBlk.base 0
  Memory.write (epBlk.base + 1) 0
  Memory.write (epBlk.base + 2) 0
  pure tblBlk.base

private def dtPrecompTrivialSafe (w : ℕ) (_ : Unit) (s : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (s.frontier + 4)

private theorem realizes_dtPrecompTrivial : Realizes .exact
    dtPrecompTrivial WordEncoding.encode WordEncoding.encode
    dtPrecompTrivialSafe (fun _ _ => 0) := by
  unfold dtPrecompTrivial
  realize [realizes_allocBlockDirty]
  all_goals
    repeat rw [Memory.clientState_allocBlockDirty] at *
    try simp only [Memory.clientResult_allocBlockDirty] at *
    obtain ⟨h2, hfit⟩ := h
    fits

private theorem dtPrecompTrivial_spec {w r0 : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr1 : r0 ≤ 1)
    (hfit : Fits w (s.frontier + dtPrecompCost r0)) :
    Memory.FramedTriple w s (dtPrecompTrivial ()) (dtPrecompCost r0) ∅ fun res s' =>
      Memory.WellFormed w s' ∧ s'.frontier ≤ s.frontier + dtPrecompCost r0 ∧
      HoldsDTTable r0 res s'.mem ∧ DTTableInBounds r0 res s'.frontier s'.mem := by
  have hcost_val : dtPrecompCost r0 = 64 := by simp [dtPrecompCost, hr1]
  let tb := s.frontier
  let ep := s.frontier + 1
  have htri : Memory.FramedTriple w s (dtPrecompTrivial ()) 6 (∅ ∪ Set.Ici s.frontier) fun res s' =>
      res = tb ∧ s'.frontier = s.frontier + 4 ∧ s'.mem tb = ep ∧
      s'.mem ep = 0 ∧ s'.mem (ep + 1) = 0 ∧ s'.mem (ep + 2) = 0 := by
    dsimp only [dtPrecompTrivial]
    framed_walk
    exact ⟨rfl, rfl, by update_simp, by update_simp, by update_simp, by update_simp⟩
  refine htri.drop_fresh.wellFormed hwf |>.mono (by rw [hcost_val]; omega) ?_
  rintro res s' ⟨⟨rfl, hfr, hptr, hep0, hep1, hep2⟩, hwf'⟩
  have hmaxE0 : r0.choose 2 = 0 := by
    match r0 with | 0 | 1 => decide | _ + 2 => omega
  have hlen0 : (maskEdgePairs r0 0).length = 0 := by
    rw [length_maskEdgePairs, hmaxE0, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
  have hopt0 : optDepth (endsOfMask r0 0) = 0 :=
    optDepth_eq_zero_of_le_one (by rw [hlen0]; exact Nat.zero_le _) _
  refine ⟨hwf', by rw [hfr, hcost_val]; omega, (holdsDTTable_iff _ _ _).mpr fun mask hm => by
      rw [show mask = 0 by rw [hmaxE0] at hm; omega]
      simp only [Nat.add_zero, hptr, hep0, hlen0, hep1, hopt0]
      exact ⟨trivial, trivial, fun _ hj => absurd hj (Nat.not_lt_zero _),
        by simpa only [hlen0] using dtMaskEntryValid_empty_leaf (r0 := r0) (mask := 0) hlen0 hep2⟩,
    (dtTableInBounds_iff _ _ _ _).mpr ⟨by rw [hmaxE0, hfr]; omega, fun mask hm => by
      rw [show mask = 0 by rw [hmaxE0] at hm; omega]
      simp only [Nat.add_zero, hptr, hlen0, hep1, hfr]
      omega⟩⟩

private def dtRunPrecompLoop (env : DTPrecompEnv) : Memory.Prog ℕ :=
  iterate dtProcessMaskStep env env.numMasks 0

private theorem realizes_dtRunPrecompLoop : Realizes .exact
    dtRunPrecompLoop dtPrecompEnvWords WordEncoding.encode
    (fun w env s => iterationSafe dtProcessMaskStep dtProcessMaskStepSafe w env env.numMasks 0 s)
    (fun _ _ => 0) := by
  unfold dtRunPrecompLoop
  realize [realizes_dtProcessMaskStep]
  exact h

private def dtPrecompMain (r0 : ℕ) : Memory.Prog ℕ := do
  let maxE := r0 * (r0 - 1) / 2
  let numMasks := 1 <<< maxE
  let maxD := maxE * (maxE - 1) / 2
  let maxLeaves := 1 <<< maxD
  let wsSz := 9 * maxE + 2 * maxD + 3 * maxLeaves + r0 + 1
  let tblBlk ← Memory.allocBlockDirty numMasks
  let wsBlk ← Memory.allocBlockDirty wsSz
  let env := mkDTPrecompEnv r0 maxE numMasks maxD maxLeaves tblBlk.base wsBlk.base
  let _ ← dtFillAllPairsProg ⟨env.bufA.r0PairA, env.bufA.r0PairB, r0⟩
  let _ ← dtRunPrecompLoop env
  pure tblBlk.base

private def dtPrecompMainSafe (w r0 : ℕ) (s : Memory.State) : Prop :=
  let maxE := r0 * (r0 - 1) / 2
  let numMasks := 1 <<< maxE
  let maxD := maxE * (maxE - 1) / 2
  let maxLeaves := 1 <<< maxD
  let wsSz := 9 * maxE + 2 * maxD + 3 * maxLeaves + r0 + 1
  let s2 : Memory.State := ⟨s.mem, s.frontier + numMasks + wsSz⟩
  let env := mkDTPrecompEnv r0 maxE numMasks maxD maxLeaves s.frontier (s.frontier + numMasks)
  let s3 := (Memory.spec 0).clientState s2
    (dtFillAllPairsProg ⟨env.bufA.r0PairA, env.bufA.r0PairB, r0⟩)
  Fits w 2 ∧ 2 ≤ r0 ∧ Fits w (r0 * (r0 - 1)) ∧ Fits w numMasks ∧ Fits w (maxE * (maxE - 1)) ∧
  Fits w maxLeaves ∧ Fits w (s.frontier + numMasks + wsSz) ∧
  dtFillAllPairsProgSafe w ⟨env.bufA.r0PairA, env.bufA.r0PairB, r0⟩ s2 ∧
  iterationSafe dtProcessMaskStep dtProcessMaskStepSafe w env numMasks 0 s3

private theorem realizes_dtPrecompMain : Realizes .exact
    dtPrecompMain WordEncoding.encode WordEncoding.encode dtPrecompMainSafe (fun _ _ => 0) := by
  unfold dtPrecompMain mkDTPrecompEnv
  realize [realizes_allocBlockDirty, realizes_dtFillAllPairsProg, realizes_dtRunPrecompLoop]
  all_goals
    repeat rw [Memory.clientState_allocBlockDirty] at *
    try simp only [Memory.clientResult_allocBlockDirty] at *
    obtain ⟨h2, hr2, hmul1, hnm, hmul2, hml, halloc, hap, hit⟩ := h
    first
    | exact hit | exact hap | exact halloc.of_le (Nat.le_add_left _ _)
    | exact h2 | exact hmul1 | exact hnm | exact hmul2 | exact hml | omega
    | (have hmaxE1 : 1 ≤ d * (d - 1) / 2 :=
        Nat.div_pos (Nat.mul_le_mul hr2 (Nat.sub_le_sub_right hr2 1)) (by omega)
       first | exact hmaxE1 | fits [hmul1, hnm, hmul2, hml, halloc])

private theorem dtPrecompMain_loop_spec {w baseFront : ℕ} {env : DTPrecompEnv}
    {s s0 : Memory.State} (h2 : Fits w 2) (hfit : Fits w (s.frontier + dtPrecompCost env.r0))
    (hlay : DTEnvLayout env baseFront) (hs_le : env.bufA.tableBase = s.frontier)
    (hbf_le : s0.frontier = baseFront)
    (hfr_add : s0.frontier + env.numMasks * 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5)) ≤
      s.frontier + dtPrecompCost env.r0)
    (hfit_nm : Fits w env.numMasks) (hwf0 : Memory.WellFormed w s0)
    (hpairs0 : HoldsAllPairs env.r0 env.bufA.r0PairA env.bufA.r0PairB s0.mem) :
    let S : Set ℕ := {a | s.frontier ≤ a}
    iterationSafe dtProcessMaskStep dtProcessMaskStepSafe w env env.numMasks 0 s0 ∧
    Memory.FramedTriple w s0 (iterate dtProcessMaskStep env env.numMasks 0)
      (env.numMasks * 2 ^ (2 ^ (2 * env.r0 ^ 4 + 11))) S fun _ s4 =>
      Memory.WellFormed w s4 ∧ s4.frontier ≤ s.frontier + dtPrecompCost env.r0 ∧
      HoldsDTTable env.r0 env.bufA.tableBase s4.mem ∧
      DTTableInBounds env.r0 env.bufA.tableBase s4.frontier s4.mem := by
  have hmaxE := hlay.2.1
  have hnm := hlay.2.2.1
  obtain ⟨htb_r0, hr0a_b, hr0b_u, hu_v, hv_ep, -, -, -, hep_ws, -⟩ := hlay.edges_bounds
  have hfit_cost : Fits w (dtPrecompCost env.r0) := by fits
  let S : Set ℕ := {a | s.frontier ≤ a}
  let inv (k st : ℕ) (t : Memory.State) : Prop := st = k ∧ s0.frontier ≤ t.frontier ∧
    t.frontier ≤ s0.frontier + k * 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5)) ∧ Memory.WellFormed w t ∧
    HoldsAllPairs env.r0 env.bufA.r0PairA env.bufA.r0PairB t.mem ∧
    (∀ m < k, DTMaskEntryValid env.r0 env.bufA.tableBase m (optDepth (endsOfMask env.r0 m)) t ∧
      env.bufA.tableBase + m < env.bufA.edgeU ∧ s0.frontier ≤ t.mem (env.bufA.tableBase + m))
  have hstep : ∀ k < env.numMasks, ∀ st t, inv k st t → Memory.Modifies S s0 t →
      dtProcessMaskStepSafe w (env, st) t ∧
      Memory.FramedTriple w t (dtProcessMaskStep (env, st)) (2 ^ (2 ^ (2 * env.r0 ^ 4 + 11))) S
        (inv (k + 1)) := by
    intro k hk st t ⟨hst_eq, ht_ge, ht_le, hwt, hpairs_t, hprev_m⟩ _
    subst st
    have hfit_step : Fits w (t.frontier + 2 ^ (2 ^ (2 * env.r0 ^ 4 + 5))) := by
      have := Nat.mul_le_mul_right (2 ^ (2 ^ (2 * env.r0 ^ 4 + 5)))
        (by omega : k + 1 ≤ env.numMasks)
      rw [Nat.add_mul, Nat.one_mul] at this
      fits
    obtain ⟨hpm_safe, hpm_tri⟩ := dtProcessMaskStep_spec (w := w) (baseFront := baseFront)
      (mask := k) h2 hwt hlay (hbf_le ▸ ht_ge) hk hfit_nm hfit_cost hfit_step hpairs_t
    let St := {a | (env.bufA.edgeU ≤ a ∧ a < baseFront) ∨
      a = env.bufA.tableBase + k ∨ t.frontier ≤ a}
    refine ⟨hpm_safe, hpm_tri.weaken (fun a ha => by region_omega)
      fun a' t' ⟨hpm_res, hpm_fr_ge, hpm_fr_le, hpm_wf, hpm_val, hpm_ptr⟩ hpm_mod => ?_⟩
    have ht'_pres : ∀ a < t.frontier, a ∉ St → t'.mem a = t.mem a :=
      fun a ha haS => hpm_mod.mem_eq_of_not_mem ha haS
    refine ⟨hpm_res, ht_ge.trans hpm_fr_ge, by rw [Nat.add_mul, Nat.one_mul]; omega, hpm_wf,
      fun pk hpk =>
        ⟨(ht'_pres _ (by omega) (by region_omega)).trans (hpairs_t pk hpk).1,
         (ht'_pres _ (by omega) (by region_omega)).trans (hpairs_t pk hpk).2⟩,
      fun m hm => if hmk : m < k then by
          obtain ⟨hm_v, hm_lt, hm_p⟩ := hprev_m m hmk
          have hptr_eq := ht'_pres (env.bufA.tableBase + m) (by omega) (by region_omega)
          exact ⟨dtMaskEntryValid_preserve hm_v hpm_fr_ge hptr_eq fun a _ ha2 =>
            ht'_pres a ha2 (by region_omega), hm_lt, hptr_eq.symm ▸ hm_p⟩
        else by
          have hme : m = k := by omega
          subst hme
          exact ⟨hpm_val, by omega, ht_ge.trans hpm_ptr⟩⟩
  obtain ⟨hpm_safe, hloop⟩ := Memory.FramedTriple.iterate (a₀ := 0) (Q := inv env.numMasks) inv
    ⟨rfl, le_rfl, by simp, hwf0, hpairs0, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩ hstep
    fun _ _ h _ => h
  refine ⟨hpm_safe, hloop.mono (Nat.mul_comm _ _).le fun _ _ ie => ⟨ie.2.2.2.1,
    ie.2.2.1.trans hfr_add, (holdsDTTable_iff _ _ _).mpr fun mask hm => by
      obtain ⟨he_v, hd_v, hp_v, hT, _⟩ := (ie.2.2.2.2.2 mask (by rw [hnm, hmaxE]; exact hm)).1
      dsimp only
      rw [hd_v]
      exact ⟨he_v, rfl, hp_v, hT⟩,
    (dtTableInBounds_iff _ _ _ _).mpr ⟨by have := ie.2.1; rw [← hmaxE, ← hnm]; omega,
      fun mask hm => let ⟨_, hd_v, _, _, hb⟩ := (ie.2.2.2.2.2 mask (by rw [hnm, hmaxE]; exact hm)).1
        by dsimp only; rw [hd_v]; exact hb⟩⟩⟩

private theorem dtPrecompMain_spec {w r0 : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr2 : 2 ≤ r0) (hfit : Fits w (s.frontier + dtPrecompCost r0)) :
    dtPrecompMainSafe w r0 s ∧
    Memory.FramedTriple w s (dtPrecompMain r0) (dtPrecompCost r0) ∅ fun res s' =>
      Memory.WellFormed w s' ∧ s'.frontier ≤ s.frontier + dtPrecompCost r0 ∧
      HoldsDTTable r0 res s'.mem ∧ DTTableInBounds r0 res s'.frontier s'.mem := by
  have h2 : Fits w 2 := by fits [dtPrecompCost_ge_64 r0]
  have hmaxE_eq := (Nat.choose_two_right r0).symm
  let maxE := r0.choose 2
  let numMasks := 2 ^ maxE
  let maxD := maxE.choose 2
  let maxLeaves := 2 ^ maxD
  let wsSz := 9 * maxE + 2 * maxD + 3 * maxLeaves + r0 + 1
  have hmaxE1 : 1 ≤ r0.choose 2 := Nat.choose_pos hr2
  have har := dtPrecompArithBounds (r0 := r0) (e := maxE) hr2 le_rfl
  have har_tot_fr := har.2.2.2.2.2.2.1
  have har_tot_cost := har.2.2.2.2.2.2.2
  clear har
  have hfit_alloc : Fits w (s.frontier + numMasks + wsSz) := by wram_omega
  let env := mkDTPrecompEnv r0 maxE numMasks maxD maxLeaves s.frontier (s.frontier + numMasks)
  have hlay : DTEnvLayout env (s.frontier + numMasks + wsSz) := dtEnvLayout_mkDTPrecompEnv hr2
  have hfr_add : s.frontier + numMasks + wsSz + numMasks * 2 ^ (2 ^ (2 * r0 ^ 4 + 5)) ≤
      s.frontier + dtPrecompCost r0 := by wram_omega
  have hfit_nm : Fits w numMasks := by wram_omega
  let s2 : Memory.State := ⟨s.mem, s.frontier + numMasks + wsSz⟩
  have hap_safe : dtFillAllPairsProgSafe w ⟨env.bufA.r0PairA, env.bufA.r0PairB, r0⟩ s2 := by
    rw [dtFillAllPairsProgSafe_iff]
    dsimp only [env, mkDTPrecompEnv]
    exact ⟨h2, by wram_omega, by wram_omega, fun _ => by wram_omega, by wram_omega, by wram_omega,
      .inl (by omega)⟩
  have hap_tri := dtFillAllPairsProg_spec (s := s2) ⟨hfit_alloc, hwf.mem_fits⟩ hap_safe
  let s3 := (Memory.spec 0).clientState s2
    (dtFillAllPairsProg ⟨env.bufA.r0PairA, env.bufA.r0PairB, r0⟩)
  obtain ⟨_, _, _, _, hfp_fr, hfp_wf, hfp_arr⟩ := framedTriple_iff_realization.mp hap_tri
  obtain ⟨hloop_safe, hloop_tri⟩ := dtPrecompMain_loop_spec (s := s) (s0 := s3) h2 hfit hlay rfl
    hfp_fr (by dsimp only [env]; rw [hfp_fr]; exact hfr_add) hfit_nm hfp_wf hfp_arr
  have hshift_eq : ∀ n, 1 <<< n = 2 ^ n := fun n => by rw [Nat.shiftLeft_eq, Nat.one_mul]
  refine ⟨by dsimp only [dtPrecompMainSafe]; simp only [← Nat.choose_two_right, hshift_eq]; exact
      ⟨h2, hr2, by rw [mul_pred_eq_two_mul_choose_two r0]; wram_omega, hfit_nm,
        by rw [mul_pred_eq_two_mul_choose_two (r0.choose 2)]; wram_omega, by wram_omega,
        hfit_alloc, hap_safe, hloop_safe⟩,
    Memory.FramedTriple.drop_fresh (S := ∅) (by
      have hcost_le : r0 * (1 + 2 * r0) + (env.numMasks * 2 ^ (2 ^ (2 * env.r0 ^ 4 + 11)) + 0) +
          1 + 1 ≤ dtPrecompCost r0 := by
        dsimp only [env, mkDTPrecompEnv]
        wram_omega
      dsimp only [dtPrecompMain, dtRunPrecompLoop]
      simp only [← Nat.choose_two_right, hshift_eq]
      refine (Memory.FramedTriple.allocBlockDirty_bind (by wram_omega)
        (Memory.FramedTriple.allocBlockDirty_bind hfit_alloc
          (hap_tri.seq (by dsimp only [env, mkDTPrecompEnv]; region_omega)
            (hloop_tri.call (c₂ := 0) Set.subset_union_right fun _ _ h _ => .pure h)))).mono
        (by omega) fun _ _ h => h)⟩

/-! ## Section 3: Public `precomputeDTProg` Entry Point and Specifications -/

/-- Builds the optimal MSF decision-tree lookup table covering all simple graphs on `v ≤ r0`
vertices in `O(dtPrecompCost r0)` time and frontier space. -/
def precomputeDTProg (r0 : ℕ) : Memory.Prog ℕ :=
  if r0 ≤ 1 then dtPrecompTrivial () else dtPrecompMain r0

/-- Safe Word-RAM precondition for `precomputeDTProg`: the allocated table and scratch workspace
fit inside `w`-bit addresses (`Fits w (s.frontier + dtPrecompCost r0)`). -/
def precomputeDTProgSafe (w r0 : ℕ) (s : Memory.State) : Prop :=
  Fits w (s.frontier + dtPrecompCost r0)

/-- Equivalence exposing the definition of `precomputeDTProgSafe`. -/
theorem precomputeDTProgSafe_iff (w r0 : ℕ) (s : Memory.State) :
    precomputeDTProgSafe w r0 s ↔ Fits w (s.frontier + dtPrecompCost r0) := Iff.rfl

private theorem realizes_precomputeDTProg_raw : Realizes .exact
    precomputeDTProg WordEncoding.encode WordEncoding.encode
    (fun w r0 s => if r0 ≤ 1 then dtPrecompTrivialSafe w () s else dtPrecompMainSafe w r0 s)
    (fun _ _ => 0) := by
  unfold precomputeDTProg
  realize [realizes_dtPrecompTrivial, realizes_dtPrecompMain]
  all_goals split_ifs at h <;> first | exact h | omega | (obtain ⟨h2, _⟩ := h; fits)

/-- Framed specification for `precomputeDTProg`: computes a `HoldsDTTable` and `DTTableInBounds`
table in `dtPrecompCost r0` time and frontier space without modifying existing memory below
`s.frontier`. -/
theorem precomputeDTProg_spec {w r0 : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsafe : precomputeDTProgSafe w r0 s) :
    Memory.FramedTriple w s (precomputeDTProg r0) (dtPrecompCost r0) ∅ fun res s' =>
      Memory.WellFormed w s' ∧ s'.frontier ≤ s.frontier + dtPrecompCost r0 ∧
      HoldsDTTable r0 res s'.mem ∧ DTTableInBounds r0 res s'.frontier s'.mem := by
  by_cases hr1 : r0 ≤ 1 <;> dsimp only [precomputeDTProg] <;> simp only [hr1, ↓reduceIte]
  · exact dtPrecompTrivial_spec hwf hr1 hsafe
  · exact (dtPrecompMain_spec hwf (by omega) hsafe).2

/-- `precomputeDTProg` is uniformly realized in `O(dtPrecompCost r0)` time with `work = 0`. -/
theorem realizes_precomputeDTProg : Realizes .exact
    precomputeDTProg WordEncoding.encode WordEncoding.encode
    precomputeDTProgSafe (fun _ _ => 0) := by
  refine realizes_precomputeDTProg_raw.consequence (fun w r0 s _ hwf hs => ?_) (fun _ _ => le_rfl)
  by_cases hr1 : r0 ≤ 1 <;> simp only [hr1, ↓reduceIte]
  · rw [precomputeDTProgSafe_iff] at hs
    have hfit4 : Fits w (s.frontier + 4) := by
      have : dtPrecompCost r0 = 64 := by simp [dtPrecompCost, hr1]
      fits
    exact ⟨by fits, hfit4⟩
  · exact (dtPrecompMain_spec hwf (by omega) hs).1

end Cslib.Algorithms.WordRAM.MinimumSpanningForest

end
