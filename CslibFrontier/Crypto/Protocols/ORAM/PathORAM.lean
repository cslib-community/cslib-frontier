/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.MGF
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.PostProcess
public import CslibFrontier.Init

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.Pi

/-!
# Path ORAM Exponential Stash-Overflow Bound (Pre-Populated Model)

Top-level hub for Path ORAM ([StefanovEtAl2013], [StefanovEtAl2018], `arXiv:1202.5150v3`),
re-exporting the binary-tree model (`Tree`), protocol and access-pattern obliviousness (`Core`),
deterministic post-processing coupling and rooted-subtree characterization (`PostProcess`),
rooted-subtree enumeration (`SubtreeCount`), and coupon-collector MGF bound (`MGF`), and combining
them into the pre-populated exponential stash-overflow tail bound (`pathORAM_stash_overflow_bound`).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAMRunDist`: distribution of the `Z`-Path ORAM state
  after running `ops` from a uniform initial position map and independent uniform fresh leaves.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_stash_overflow_bound`: pre-populated-tree
  exponential tail bound toward `arXiv:1202.5150v3` §5, Theorem 1 (p. 10): for `N ≤ 2 ^ L` and
  bucket capacity `Z ≥ 5`, after any sequence of `q` operations from `initPathORAMState`,
  `Pr[stash.length > R] ≤ 42 * (3 / 5 : ℝ) ^ R`.

## Scope

* **Chernoff point & capacity constant**: Theorem 1 of [StefanovEtAl2013] / [StefanovEtAl2018]
  (`arXiv:1202.5150v3` §5, p. 10) proves the exponential tail `14 · 0.6002^R` at bucket size
  `Z = 5` by optimizing the Chernoff parameter numerically. Here we evaluate the MGF +
  rooted-subtree union bound at the exact rational Chernoff point `lam = log (5 / 3)` for all
  `Z ≥ 5`, obtaining the closed-form exponential tail `42 * (3 / 5 : ℝ) ^ R` (`3 / 5 = 0.6 <
  0.6002`) with zero numerical approximation.
* **Initialization & remaining Theorem 1 / §3.6 work (tracked in #13384, #5293)**: as documented in
  `Core` and `PostProcess`, `pathORAMRunDist` starts from the pre-populated
  `initPathORAMState Z pm₀ mem₀` rather than an initially empty tree with lazy insertion
  (`arXiv:1202.5150v3` §3.4 / §5), so this is not yet the full lazy-init Theorem 1 or full §3.6
  encrypted/padded ORAM security theorem.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §5).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype tsum_map_mul tsum_bind_mul
  mul_toOuterMeasure_le_tsum toOuterMeasure_toReal_biUnion_finset_le toOuterMeasure_ne_top
  toOuterMeasure_eq_tsum_mul_indicator)

/-- Distribution of the `Z`-Path ORAM state after running `ops` from a uniform initial `posMap`
and independent uniform fresh leaves (`initPathORAMState Z pm₀ mem₀`). -/
@[expose] noncomputable def pathORAMRunDist {L N q : ℕ} {Val : Type*} [Inhabited Val] (Z : ℕ)
    (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) : PMF (PathORAMState L N Val) :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
    (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
      (oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh).finalState

private lemma subtree_tail_bound {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val)
    (T : RootSubtree L) (R : ℕ) :
    ((infORAMRunDist (L := L) mem₀ ops).toOuterMeasure
        {st | subtreeLoad T st > Z * T.card + R}).toReal ≤
      3 * (3 / 5 : ℝ) ^ R * ((3 : ℝ) ^ T.card * (3 / 5 : ℝ) ^ (Z * T.card)) := by
  let lam : ℝ := Real.log (5 / 3)
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by norm_num)
  have hlam2 : lam < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hexp_lam : Real.exp lam = 5 / 3 := Real.exp_log (by norm_num)
  let thr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * ((Z * T.card + R : ℕ) : ℝ)))
  have hsub_thr : {st : PathORAMState L N Val | subtreeLoad T st > Z * T.card + R} ⊆
      {st | thr ≤ ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))} := fun st hst => by
    change subtreeLoad T st > Z * T.card + R at hst
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam0))
    exact_mod_cast Nat.le_of_lt hst
  have hm : thr * (infORAMRunDist (L := L) mem₀ ops).toOuterMeasure
        {st | subtreeLoad T st > Z * T.card + R} ≤
      ENNReal.ofReal ((3 : ℝ) ^ (T.card + 1)) := by
    have hts := infORAM_subtree_mgf_le hN mem₀ ops T hlam0 hlam2
    rw [show (2 : ℝ) - Real.exp lam = 1 / 3 by linarith, one_div, inv_zpow, zpow_neg, inv_inv,
      show ((T.card : ℤ) + 1) = ↑(T.card + 1) from rfl, zpow_natCast] at hts
    exact ((show thr * _ ≤ thr * _ by gcongr).trans (mul_toOuterMeasure_le_tsum _ _ thr)).trans hts
  have hm_real : (5 / 3 : ℝ) ^ (Z * T.card + R) *
      ((infORAMRunDist (L := L) mem₀ ops).toOuterMeasure
        {st | subtreeLoad T st > Z * T.card + R}).toReal ≤ (3 : ℝ) ^ (T.card + 1) := by
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    dsimp only [thr] at hm'
    ennreal_to_real at hm'
    rwa [mul_comm lam, Real.exp_natCast_mul, hexp_lam] at hm'
  calc _ ≤ (3 : ℝ) ^ (T.card + 1) / (5 / 3 : ℝ) ^ (Z * T.card + R) :=
        (le_div_iff₀' (by positivity)).mpr hm_real
    _ = 3 * (3 / 5 : ℝ) ^ R * ((3 : ℝ) ^ T.card * (3 / 5 : ℝ) ^ (Z * T.card)) := by
        rw [pow_add, pow_one, pow_add, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow,
          show ((5 / 3 : ℝ)⁻¹) = 3 / 5 by norm_num]
        ring

/-- **Pre-populated Path ORAM Stash-Overflow Bound** (step toward [StefanovEtAl2013] /
[StefanovEtAl2018] `arXiv:1202.5150v3` §5, Theorem 1, p. 10, at exact rational parameter
`lam = log (5 / 3)`): for `N ≤ 2 ^ L` and bucket capacity `Z ≥ 5`, after any sequence of `q`
operations from the pre-populated initial state `initPathORAMState Z pm₀ mem₀` with a uniform
initial position map and independent uniform fresh leaves,
`Pr[stash.length > R] ≤ 42 * (3 / 5 : ℝ) ^ R`.

This is not yet the full Theorem 1 with empty-tree lazy initialization (`arXiv:1202.5150v3` §3.4 /
§5) or full §3.6 encrypted/padded ORAM security (tracked in #13384, #5293). -/
theorem pathORAM_stash_overflow_bound {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (hZ : 5 ≤ Z) (mem₀ : Fin N → Val)
    (ops : Fin q → ORAMOp N Val) (R : ℕ) :
    ((pathORAMRunDist (L := L) Z mem₀ ops).toOuterMeasure {st | st.stash.length > R}).toReal ≤
      42 * (3 / 5 : ℝ) ^ R := by
  have hev : (pathORAMRunDist (L := L) Z mem₀ ops).toOuterMeasure {st | st.stash.length > R} =
      (infORAMRunDist (L := L) mem₀ ops).toOuterMeasure
        {st | overflow Z (fun v => (st.tree v).length) > R} := by
    rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
    dsimp only [pathORAMRunDist, infORAMRunDist]
    rw [tsum_bind_mul, tsum_bind_mul]
    refine tsum_congr fun pm₀ => congrArg _ ?_
    rw [tsum_map_mul, tsum_map_mul]
    refine tsum_congr fun fresh => ?_
    congr 1
    obtain ⟨_, _, _, _, heq⟩ := pathORAM_eq_postProcess_infORAM (Z := Z) pm₀ mem₀ ops fresh
    by_cases h : overflow Z (fun v =>
        ((oramRun none (initInfState pm₀ mem₀) ops fresh).finalState.tree v).length) > R <;>
      simp [heq, h]
  have hsub_union : {st : PathORAMState L N Val | overflow Z (fun v => (st.tree v).length) > R} ⊆
      ⋃ T ∈ (Finset.univ : Finset (RootSubtree L)),
        {st | subtreeLoad T st > Z * T.card + R} := fun st hst =>
    Set.mem_iUnion₂.mpr ⟨_, Finset.mem_univ _, (postProcess_stash_gt_iff_exists_rootSubtree Z
      (fun v => (st.tree v).length) R).mp hst |>.choose_spec⟩
  let M := Fintype.card (PathNode L)
  have hmaps : ∀ T ∈ (Finset.univ : Finset (RootSubtree L)), T.card ∈ Finset.Ico 1 (M + 1) :=
    fun T _ => Finset.mem_Ico.mpr
      ⟨Finset.card_pos.mpr T.nonempty, Nat.lt_succ_of_le (Finset.card_le_univ T.nodes)⟩
  have hbase : (12 : ℝ) * (3 / 5 : ℝ) ^ Z ≤ 2916 / 3125 := by
    have hZle : (3 / 5 : ℝ) ^ Z ≤ (3 / 5 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hZ
    linarith [hZle, show (12 : ℝ) * (3 / 5 : ℝ) ^ 5 = 2916 / 3125 by norm_num]
  have hbound : (∑ T : RootSubtree L,
        ((infORAMRunDist (L := L) mem₀ ops).toOuterMeasure
          {st | subtreeLoad T st > Z * T.card + R}).toReal) ≤ 42 * (3 / 5 : ℝ) ^ R := by
    calc _ ≤ ∑ T : RootSubtree L,
          3 * (3 / 5 : ℝ) ^ R * ((3 : ℝ) ^ T.card * (3 / 5 : ℝ) ^ (Z * T.card)) :=
          Finset.sum_le_sum fun T _ => subtree_tail_bound hN mem₀ ops T R
      _ = ∑ k ∈ Finset.Ico 1 (M + 1),
            ∑ T ∈ Finset.univ.filter (fun T : RootSubtree L => T.card = k),
              3 * (3 / 5 : ℝ) ^ R * ((3 : ℝ) ^ T.card * (3 / 5 : ℝ) ^ (Z * T.card)) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ k ∈ Finset.Ico 1 (M + 1), 3 * (3 / 5 : ℝ) ^ R * (2916 / 3125 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2],
            Finset.sum_const, nsmul_eq_mul]
          have hcard4 : ((Finset.univ.filter fun T : RootSubtree L => T.card = k).card : ℝ) ≤
              (4 : ℝ) ^ k := by exact_mod_cast card_rootSubtree_le_four_pow L k
          calc _ ≤ (4 : ℝ) ^ k * (3 * (3 / 5 : ℝ) ^ R * ((3 : ℝ) ^ k * (3 / 5 : ℝ) ^ (Z * k))) :=
                mul_le_mul_of_nonneg_right hcard4 (by positivity)
            _ = 3 * (3 / 5 : ℝ) ^ R * ((12 * (3 / 5 : ℝ) ^ Z) ^ k) := by
                have h12 : (12 : ℝ) ^ k = (4 * 3 : ℝ) ^ k := by norm_num
                rw [mul_pow, ← pow_mul, h12, mul_pow]
                ring
            _ ≤ 3 * (3 / 5 : ℝ) ^ R * (2916 / 3125 : ℝ) ^ k := by gcongr
      _ = 3 * (3 / 5 : ℝ) ^ R *
            (((2916 / 3125 : ℝ) ^ 1 - (2916 / 3125 : ℝ) ^ (M + 1)) / (1 - 2916 / 3125)) := by
          rw [← Finset.mul_sum, geom_sum_Ico' (by norm_num) (Nat.succ_pos M)]
      _ ≤ 42 * (3 / 5 : ℝ) ^ R := by
          have h1 : (((2916 / 3125 : ℝ) ^ 1 - (2916 / 3125 : ℝ) ^ (M + 1)) /
              (1 - 2916 / 3125)) ≤ 14 := by
            rw [pow_one, div_le_iff₀ (by norm_num)]
            linarith [show (0 : ℝ) ≤ (2916 / 3125 : ℝ) ^ (M + 1) by positivity]
          nlinarith [show (0 : ℝ) ≤ (3 / 5 : ℝ) ^ R by positivity]
  rw [congrArg ENNReal.toReal hev]
  exact ((ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((infORAMRunDist (L := L) mem₀ ops).toOuterMeasure.mono hsub_union)).trans
      (toOuterMeasure_toReal_biUnion_finset_le _ _ _)).trans hbound

end Cslib.Crypto.Protocols.ORAM.PathORAM
