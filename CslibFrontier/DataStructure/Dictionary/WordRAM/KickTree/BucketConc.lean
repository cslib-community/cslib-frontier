/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedConc
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.FallingMoment
import CslibFrontier.Probability.KWiseIndependent.Restriction
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bucket Table-Space and Per-Facility Overflow Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). This module establishes the `Seed 2` conditioned
`sPref`-bucket mini-table cell-sum bound (`bktCubeSum`, `toOuterMeasure_bktCubeSum_gt_le`) and
per-facility `bktCapKick` bucket-overflow count bound (`facBktOverflowCount`,
`toOuterMeasure_facBktOverflow_gt_le`) over uniformly sampled 32-seed prefixes
`KickSeedPrefix c U n_max 32`, supporting the large-capacity quotiented `k`-kick tree for
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (Section 5.1, printed p. 27 / PDF p. 28) over Thorup's
double tabulation ([Thorup2013]) and Naor–Reingold permutations ([NaorReingold1999]). The seeded
`KickSeedPrefix` bucket-table and overflow concentration bounds are original formalization
adaptations toward #5186 rather than verbatim transcriptions of standalone paper lemmas.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bktCapKick`, `bktTableExp`, `bktTableCells`:
  per-bucket router capacity `4 * Dynamic.logLogFactor n_max + 4` and power-of-two salted
  mini-table cell count `2 ^ (3 * ⌈log₂ (max m 2)⌉ + 2)`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sPrefLoad`, `bktCubeSum`, `facBktOverflowCount`:
  per-bucket `sPref` key counts, total multi-item mini-table cell allocation across Zone 1, and
  per-facility overflow counts above `bktCapKick n_max`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bktTableCells_bounds`: cubic mini-table sizing
  `4 * m ^ 3 ≤ bktTableCells m ≤ 32 * m ^ 3` (for every `1 ≤ m`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_bktCubeSum_gt_le`,
  `toOuterMeasure_facBktOverflow_gt_le`: conditioned `Seed 2` high-probability bounds
  `bktCubeSum ≤ 256 * n_max` and `∀ f, facBktOverflowCount ≤ (slabScale n_max) ^ 10`, each holding
  outside probability `1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.1, printed p. 27 / PDF p. 28).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Bucket capacities, mini-table sizing, and large-regime geometry -/

/-- Per-bucket router capacity `4 * Dynamic.logLogFactor n_max + 4`. -/
@[expose] def bktCapKick (n_max : ℕ) : ℕ :=
  4 * Dynamic.logLogFactor n_max + 4

/-- Base-2 logarithm `3 * ⌈log₂ (max m 2)⌉ + 2` of the salted intra-bucket mini-table size for a
bucket of `m` keys (`4 * m ^ 3 ≤ bktTableCells m ≤ 32 * m ^ 3` when `1 ≤ m`). -/
@[expose] def bktTableExp (m : ℕ) : ℕ :=
  3 * Nat.clog 2 (max m 2) + 2

/-- Power-of-two cell count `2 ^ bktTableExp m` of a salted intra-bucket mini-table. -/
@[expose] def bktTableCells (m : ℕ) : ℕ :=
  2 ^ bktTableExp m

/-- Cubic sizing bounds `4 * m ^ 3 ≤ bktTableCells m ≤ 32 * m ^ 3` for every `1 ≤ m`. -/
theorem bktTableCells_bounds {m : ℕ} (hm : 1 ≤ m) :
    4 * m ^ 3 ≤ bktTableCells m ∧ bktTableCells m ≤ 32 * m ^ 3 := by
  rcases hm.eq_or_lt with rfl | hm2
  · decide
  · unfold bktTableCells bktTableExp
    rw [max_eq_left hm2]
    set r := Nat.clog 2 m
    have hm_le : m ≤ 2 ^ r := Nat.le_pow_clog Nat.one_lt_two m
    have h2m : 2 ^ r ≤ 2 * m := (Nat.pow_clog_lt_mul Nat.one_lt_two (by omega)).le
    have hexp : 2 ^ (3 * r + 2) = 4 * (2 ^ r) ^ 3 := by
      rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 3 r]
      ring
    rw [hexp]
    refine ⟨Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm_le 3), ?_⟩
    calc 4 * (2 ^ r) ^ 3 ≤ 4 * (2 * m) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2m 3)
      _ = 32 * m ^ 3 := by ring

private theorem pow_three_le_choose : ∀ m : ℕ, 2 ≤ m → m ^ 3 ≤ 6 * m.choose 3 + 8 * m.choose 2
  | 0, hm => absurd hm (by decide)
  | 1, hm => absurd hm (by decide)
  | 2, _ => by decide
  | m + 3, _ => by
    have ih := pow_three_le_choose (m + 2) (by omega)
    have hc3 : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 :=
      Nat.choose_succ_succ (m + 2) 2
    have hc2 : (m + 3).choose 2 = (m + 2) + (m + 2).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (m + 2) 1
    have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      rfl
    nlinarith

/-- Cubic-to-falling-binomial cell bound for salted mini-tables. -/
theorem bktTableCells_le_choose (m : ℕ) :
    (if 2 ≤ m then bktTableCells m else 0) ≤ 192 * m.choose 3 + 256 * m.choose 2 := by
  split_ifs with hm
  · calc bktTableCells m ≤ 32 * m ^ 3 := (bktTableCells_bounds (by omega)).2
      _ ≤ 32 * (6 * m.choose 3 + 8 * m.choose 2) :=
          Nat.mul_le_mul_left 32 (pow_three_le_choose m hm)
      _ = 192 * m.choose 3 + 256 * m.choose 2 := by ring
  · exact Nat.zero_le _

/-- Above `kickThreshold c`, `(slabScale n_max) ^ r ≤ n_max` for `r ≤ 2560`. -/
private theorem scale_pow_le_nMax {c n_max r : ℕ} (hth : kickThreshold c ≤ n_max) (hr : r ≤ 2560) :
    (slabScale n_max) ^ r ≤ n_max := by
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have h640 := bCharWhp_ge_mul_ell hth
  have hmul : Dynamic.logLogFactor n_max * r ≤ Nat.log 2 n_max := by
    unfold SuccinctWhp.bCharWhp at h640
    have h1 : Dynamic.logLogFactor n_max * r ≤ Dynamic.logLogFactor n_max * 2560 :=
      Nat.mul_le_mul_left _ hr
    omega
  calc (slabScale n_max) ^ r
      = 2 ^ (Dynamic.logLogFactor n_max * r) := by
        unfold slabScale
        rw [← Nat.pow_mul]
    _ ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos hmul
    _ ≤ n_max := Nat.pow_log_le_self 2 hn0

/-! ## Section 2: Coordinate projections for `KickSeedPrefix` -/

private theorem map_triple_uniformOfFintype_kickSeedPrefix (c U n_max : ℕ) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).map (fun θ => ((θ 0, θ 1), θ 2)) =
      PMF.uniformOfFintype
        ((SingleKickSeed c U n_max × SingleKickSeed c U n_max) × SingleKickSeed c U n_max) := by
  let idxs : Fin 3 ↪ Fin 32 :=
    ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (by simpa only [Fin.ext_iff] using h)⟩
  let e : KickSeedPrefix c U n_max 3 ≃
      (SingleKickSeed c U n_max × SingleKickSeed c U n_max) × SingleKickSeed c U n_max :=
    { toFun := fun g => ((g 0, g 1), g 2)
      invFun := fun ⟨⟨s0, s1⟩, s2⟩ j =>
        match j with
        | ⟨0, _⟩ => s0
        | ⟨1, _⟩ => s1
        | ⟨2, _⟩ => s2
      left_inv := fun g => funext fun j => by fin_cases j <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hcomp : (fun θ : KickSeedPrefix c U n_max 32 => ((θ 0, θ 1), θ 2)) =
      e ∘ (fun θ j => θ (idxs j)) := rfl
  rw [hcomp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding idxs,
    PMF.uniformOfFintype_map_equiv e]

/-! ## Section 3: Two-seed coordinate maps and `sPrefLoad` pre-permutation identity -/

/-- `(Seed 0, Seed 1)`-determined intra-facility cubby index `cLocal` for key `u`. -/
@[expose] def cLoc01Seed {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  let inCub :=
    facOfSeed0 hs5 s0 u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))
  (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s1
      (⟨0, Nat.two_pow_pos _⟩,
        ⟨inCub % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).val %
      cubbiesPerFac n_max) % cubbiesPerFac n_max

/-- Above `kickThreshold c`, `Dynamic.logLogFactor n_max` is at least `65`. -/
theorem sixtyFive_le_logLogFactor {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    65 ≤ Dynamic.logLogFactor n_max :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((by decide : 2 ^ 65 ≤ 64000000000000000000).trans (le_slabScale_of_kickThreshold hth))

/-- Upper bound `cLoc01Seed < 2 ^ (cubbyExp n_max + 1)` above `kickThreshold c`. -/
private theorem cLoc01Seed_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    cLoc01Seed hs5 s0 s1 u < 2 ^ (cubbyExp n_max + 1) :=
  (Nat.mod_lt _ (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))).trans (cubbiesPerFac_lt n_max)

/-- Pre-permutation input word fed to `Seed 2`, determined purely by `(Seed 0, Seed 1)`. -/
@[expose] def inPre01Seed {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
    ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) <<<
      (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) |||
    ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
      (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))

private theorem bWrap_lt_two {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max) (u : Fin U) :
    ((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max <
      2 ^ 1 := by
  have huCub_lt : (u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1) <
      (slabScale n_max) ^ 6 :=
    cubbySize_eq_slabScale_pow n_max ▸ Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)
  have hcf_lo := cubbiesPerFac_bounds hth
  exact Nat.div_lt_of_lt_mul (by omega)

private theorem pfx01_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) <
      2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) :=
  Nat.or_lt_two_pow
    ((facOfSeed0_lt hs5 s0 u).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    ((Nat.shiftLeft_lt (cLoc01Seed_lt hth hs5 s0 s1 u)).trans_le
      (Nat.pow_le_pow_right two_pos (by omega)))

/-- Bound `inPre01Seed < 2 ^ SuccinctWhp.w0Whp U` when `keyBits U` fits `bWhp + cubbyExp + 2`. -/
theorem inPre01Seed_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    inPre01Seed hs5 s0 s1 u < 2 ^ SuccinctWhp.w0Whp U := by
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hell65 := sixtyFive_le_logLogFactor hth
  have hquot_lt : (((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <
      2 ^ (keyBits U - Nat.log 2 n_max) := by
    have hsh : ((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max =
        u.val >>> Nat.log 2 n_max := by
      rw [← Nat.shiftRight_add, ← Nat.shiftRight_add]
      congr 1
      unfold SuccinctWhp.bWhp cubbyExp
      omega
    rw [hsh, Nat.shiftRight_eq_div_pow]
    by_cases hm : Nat.log 2 n_max ≤ keyBits U
    · refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, Nat.add_sub_of_le hm]
      exact u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
    · have hu_lt : u.val < 2 ^ Nat.log 2 n_max :=
        (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans
          (Nat.pow_lt_pow_right Nat.one_lt_two (not_le.mp hm))
      rw [Nat.div_eq_of_lt hu_lt]
      exact Nat.two_pow_pos _
  have hbw_lt := (Nat.shiftLeft_lt (bWrap_lt_two hth u)).trans_le
    (Nat.pow_le_pow_right two_pos (by omega :
      1 + (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) ≤
        SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))
  have hq_exp :
      keyBits U - Nat.log 2 n_max + (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) ≤ keyBits U := by
    unfold SuccinctWhp.bWhp cubbyExp at hkey ⊢
    omega
  have hq_sh := (Nat.shiftLeft_lt hquot_lt).trans_le (Nat.pow_le_pow_right two_pos hq_exp)
  have hcomb1 :
      ((facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) <<<
          (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) < 2 ^ keyBits U :=
    (Nat.or_lt_two_pow
      ((pfx01_lt hth hs5 s0 s1 u).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      hbw_lt).trans_le
      (Nat.pow_le_pow_right two_pos hkey)
  exact (Nat.or_lt_two_pow hcomb1 hq_sh).trans_le
    (Nat.pow_le_pow_right two_pos (le_max_right 1 _))

/-- `(encodeKey ... u).cLocal` depends only on `Seeds 0, 1` and equals `cLoc01Seed`. -/
theorem encodeKey_cLocal_eq_cLoc01Seed {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).cLocal = cLoc01Seed hs5 (θ 0) (θ 1) u := by
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max :=
    max_eq_right (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))
  have hf : ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
      evalFacSeed c U n_max θ (u.val >>> SuccinctWhp.bWhp n_max)) = facOfSeed0 hs5 (θ 0) u :=
    encodeKey_fac_eq_facOfSeed0 hs5 θ u
  unfold encodeKey
  dsimp only
  rw [hmax_cf, hf]
  unfold evalSingleSeed cLoc01Seed
  dsimp only
  have hs0 : (⟨0 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
      Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (Nat.zero_mod _)
  have hand_eq (v : Fin (2 ^ SuccinctWhp.bCharWhp n_max)) :
      (v.val &&& (2 ^ SuccinctWhp.bCharWhp n_max - 1)) = v.val := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]
  rw [hs0, hand_eq]

/-- `(encodeKey ... u).sPref` equals `intraNREquiv` applied to the `Seed 2` pre-masked slot. -/
theorem encodeKey_sPref_eq_prePerm {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).sPref =
      (intraNREquiv c U n_max θ
        (facOfSeed0 hs5 (θ 0) u ||| (cLoc01Seed hs5 (θ 0) (θ 1) u <<< SuccinctWhp.bWhp n_max))
        ⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
          evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) u) (cubbyExp n_max)) %
            cubbySize n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val := by
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max :=
    max_eq_right (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))
  change (intraNREquiv c U n_max θ
    ((encodeKey c U n_max θ u).fac |||
      ((encodeKey c U n_max θ u).cLocal <<< SuccinctWhp.bWhp n_max))
    ⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
      evalSingleSeed c U n_max 2 θ 0
        (((encodeKey c U n_max θ u).fac |||
          ((encodeKey c U n_max θ u).cLocal <<< SuccinctWhp.bWhp n_max)) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
            max 1 (cubbiesPerFac n_max)) <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
            (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)))
        (cubbyExp n_max)) % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val = _
  simp only [encodeKey_fac_eq_facOfSeed0 hs5 θ u, encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u,
    hmax_cf, inPre01Seed]

private theorem or_shift_inj {a₁ b₁ a₂ b₂ sh : ℕ} (ha₁ : a₁ < 2 ^ sh) (ha₂ : a₂ < 2 ^ sh)
    (heq : (a₁ ||| (b₁ <<< sh)) = (a₂ ||| (b₂ <<< sh))) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Nat.or_shiftLeft_eq_add_mul ha₁, Nat.or_shiftLeft_eq_add_mul ha₂] at heq
  have hmod := congrArg (· % 2 ^ sh) heq
  have hdiv := congrArg (· / 2 ^ sh) heq
  have hpos : 0 < 2 ^ sh := Nat.two_pow_pos sh
  simp only [Nat.mul_comm (2 ^ sh), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha₁,
    Nat.mod_eq_of_lt ha₂, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ha₁,
    Nat.div_eq_of_lt ha₂, Nat.zero_add] at hmod hdiv
  exact ⟨hmod, hdiv⟩

private theorem inPre01Seed_split {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    inPre01Seed hs5 s0 s1 u =
      (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
        (((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<< 1)) <<<
          (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) := by
  unfold inPre01Seed
  rw [Nat.or_assoc (_ ||| _), Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.add_comm 1]

private theorem inPre01Seed_parts_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    {u₁ u₂ : Fin U} (heq : inPre01Seed hs5 s0 s1 u₁ = inPre01Seed hs5 s0 s1 u₂) :
    facOfSeed0 hs5 s0 u₁ = facOfSeed0 hs5 s0 u₂ ∧
    cLoc01Seed hs5 s0 s1 u₁ = cLoc01Seed hs5 s0 s1 u₂ ∧
    ((u₁.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max =
      ((u₂.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max ∧
    (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) =
      (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) := by
  rw [inPre01Seed_split hs5 s0 s1 u₁, inPre01Seed_split hs5 s0 s1 u₂] at heq
  obtain ⟨hpfx, htail⟩ := or_shift_inj (pfx01_lt hth hs5 s0 s1 u₁) (pfx01_lt hth hs5 s0 s1 u₂) heq
  obtain ⟨hf, hc⟩ := or_shift_inj (facOfSeed0_lt hs5 s0 u₁) (facOfSeed0_lt hs5 s0 u₂) hpfx
  obtain ⟨hbw, hq⟩ := or_shift_inj (bWrap_lt_two hth u₁) (bWrap_lt_two hth u₂) htail
  exact ⟨hf, hc, hbw, hq⟩

private theorem inPre01Seed_inj {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (u₁ u₂ : Fin U) (hpeq : inPre01Seed hs5 s0 s1 u₁ = inPre01Seed hs5 s0 s1 u₂)
    (hseq : (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) =
      (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1))) :
    u₁ = u₂ := by
  obtain ⟨hfeq, hceq, hbw_eq, hq_eq⟩ := inPre01Seed_parts_eq hth hs5 s0 s1 hpeq
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max :=
    max_eq_right (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))
  let θ : KickSeedPrefix c U n_max 32 := fun i => if i = 1 then s1 else s0
  have hθ0 : θ 0 = s0 := rfl
  have hθ1 : θ 1 = s1 := rfl
  refine encodeKey_injective c U n_max θ ?_
  have hfac : (encodeKey c U n_max θ u₁).fac = (encodeKey c U n_max θ u₂).fac := by
    rw [encodeKey_fac_eq_facOfSeed0 hs5 θ, encodeKey_fac_eq_facOfSeed0 hs5 θ, hθ0, hfeq]
  have hcl : (encodeKey c U n_max θ u₁).cLocal = (encodeKey c U n_max θ u₂).cLocal := by
    rw [encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ, encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ,
      hθ0, hθ1, hceq]
  have hbw : (encodeKey c U n_max θ u₁).bWrap = (encodeKey c U n_max θ u₂).bWrap := by
    change ((u₁.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
        max 1 (cubbiesPerFac n_max) =
      ((u₂.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
        max 1 (cubbiesPerFac n_max)
    rw [hmax_cf, hbw_eq]
  have hsp : (encodeKey c U n_max θ u₁).sPref = (encodeKey c U n_max θ u₂).sPref := by
    rw [encodeKey_sPref_eq_prePerm hth hs5 θ u₁, encodeKey_sPref_eq_prePerm hth hs5 θ u₂,
      hθ0, hθ1]
    simp only [hfeq, hceq, hpeq, hseq]
  have hq : (encodeKey c U n_max θ u₁).quot = (encodeKey c U n_max θ u₂).quot := hq_eq
  cases h1 : encodeKey c U n_max θ u₁
  cases h2 : encodeKey c U n_max θ u₂
  simp only [h1, h2] at hfac hcl hbw hsp hq
  congr

/-- Cross-cubby separation and intra-cubby `(inPre01Seed, uSlot)` injectivity. -/
theorem inPre01Seed_disj_and_inj {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) :
    (∀ u₁ u₂ : Fin U,
      (facOfSeed0 hs5 s0 u₁ ≠ facOfSeed0 hs5 s0 u₂ ∨
        cLoc01Seed hs5 s0 s1 u₁ ≠ cLoc01Seed hs5 s0 s1 u₂) →
      (⟨inPre01Seed hs5 s0 s1 u₁, inPre01Seed_lt hth hkey hs5 s0 s1 u₁⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ≠
      ⟨inPre01Seed hs5 s0 s1 u₂, inPre01Seed_lt hth hkey hs5 s0 s1 u₂⟩) ∧
    (∀ u₁ u₂ : Fin U,
      (⟨inPre01Seed hs5 s0 s1 u₁, inPre01Seed_lt hth hkey hs5 s0 s1 u₁⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) =
      ⟨inPre01Seed hs5 s0 s1 u₂, inPre01Seed_lt hth hkey hs5 s0 s1 u₂⟩ →
      (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) =
        (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) →
      u₁ = u₂) :=
  ⟨fun _ _ hdiff heq => by
    obtain ⟨hf, hc, _, _⟩ := inPre01Seed_parts_eq hth hs5 s0 s1 (congrArg Fin.val heq)
    exact hdiff.elim (fun h => h hf) (fun h => h hc),
   fun u₁ u₂ hpeq hseq => inPre01Seed_inj hth hs5 s0 s1 u₁ u₂ (congrArg Fin.val hpeq) hseq⟩

/-- Load of `sPref`-bucket `(f, cl, r)` in `Z`. -/
@[expose] def sPrefLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) : ℕ :=
  #{u ∈ Z | (encodeKey c U n_max θ u).fac = f.val ∧
    (encodeKey c U n_max θ u).cLocal = cl.val ∧
    (encodeKey c U n_max θ u).sPref = r.val}

/-- Total `bktTableCells` allocated across all multi-item Zone-1 `(f, cl, sPref)` buckets. -/
@[expose] def bktCubeSum (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U)) :
    ℕ :=
  ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
    ∑ r : Fin (cubbySize n_max),
      if 2 ≤ sPrefLoad c U n_max θ Z f cl r then
        bktTableCells (sPrefLoad c U n_max θ Z f cl r)
      else 0

/-- Per-facility count of items in `S` falling into `sPref`-buckets exceeding `bktCapKick`. -/
@[expose] def facBktOverflowCount (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (S : Finset (Fin U)) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : ℕ :=
  ∑ cl : Fin (cubbiesPerFac n_max), ∑ r : Fin (cubbySize n_max),
    if bktCapKick n_max < sPrefLoad c U n_max θ S f cl r then
      sPrefLoad c U n_max θ S f cl r
    else 0

/-- Rewrites `cubbyLoad` in terms of `facOfSeed0` and `cLoc01Seed`. -/
theorem cubbyLoad_eq_fac0_cLoc01 {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    cubbyLoad c U n_max θ S f cl =
      #{u ∈ S | facOfSeed0 hs5 (θ 0) u = f.val ∧ cLoc01Seed hs5 (θ 0) (θ 1) u = cl.val} := by
  unfold cubbyLoad
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  rw [encodeKey_fac_eq_facOfSeed0 hs5 θ u, encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u]

private theorem encodeKey_sPref_iff {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (s : Fin (cubbySize n_max)) (u : Fin U)
    (hf : facOfSeed0 hs5 (θ 0) u = f.val) (hc : cLoc01Seed hs5 (θ 0) (θ 1) u = cl.val) :
    let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
    ((encodeKey c U n_max θ u).sPref = (intraNREquiv c U n_max θ pfx s).val) ↔
      (((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
          (⟨0, Nat.two_pow_pos _⟩,
            ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u⟩)).val &&&
          (cubbySize n_max - 1))) = s.val) := by
  intro pfx
  have hev_eq : evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) u) (cubbyExp n_max) =
      ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
        (⟨0, Nat.two_pow_pos _⟩,
          ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u⟩)).val &&&
        (cubbySize n_max - 1)) := by
    unfold evalSingleSeed cubbySize
    dsimp only
    have hs0 : (⟨0 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
        Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (Nat.zero_mod _)
    have hx : (⟨inPre01Seed hs5 (θ 0) (θ 1) u % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
        ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u))
    rw [hs0, hx]
  have hlt_K :
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
        evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) u) (cubbyExp n_max)) <
      cubbySize n_max := by
    rw [hev_eq]
    exact Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (Nat.and_two_pow_sub_one_lt _ _)
  have hsPref_eq : (encodeKey c U n_max θ u).sPref =
      (intraNREquiv c U n_max θ pfx
        ⟨(((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
          evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) u) (cubbyExp n_max),
          hlt_K⟩).val := by
    rw [encodeKey_sPref_eq_prePerm hth hs5 θ u]
    simp only [hf, hc, Nat.mod_eq_of_lt hlt_K, pfx]
  rw [hsPref_eq, ← hev_eq]
  exact ⟨fun hsp => congrArg Fin.val ((intraNREquiv c U n_max θ pfx).injective (Fin.ext hsp)),
    fun hxor => congrArg (fun x => (intraNREquiv c U n_max θ pfx x).val) (Fin.ext hxor)⟩

/-- Rewrites `sPrefLoad` at `intraNREquiv` image `s` in terms of the pre-permutation XOR slot. -/
theorem sPrefLoad_intraNREquiv_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (s : Fin (cubbySize n_max)) :
    let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
    sPrefLoad c U n_max θ Z f cl (intraNREquiv c U n_max θ pfx s) =
      #{u ∈ Z.attach | facOfSeed0 hs5 (θ 0) u.val = f.val ∧
        cLoc01Seed hs5 (θ 0) (θ 1) u.val = cl.val ∧
        ((((u.val.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
          ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
            (⟨0, Nat.two_pow_pos _⟩,
              ⟨inPre01Seed hs5 (θ 0) (θ 1) u.val,
                inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u.val⟩)).val &&&
            (cubbySize n_max - 1))) = s.val} := by
  unfold sPrefLoad
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_
    (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  · intro u hu
    obtain ⟨_, hf, hc, hsp⟩ := Finset.mem_filter.mp hu
    have hf0 := (encodeKey_fac_eq_facOfSeed0 hs5 θ u).symm.trans hf
    have hc0 := (encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u).symm.trans hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf0, hc0,
      (encodeKey_sPref_iff hth hkey hs5 θ f cl s u hf0 hc0).mp hsp⟩
  · intro u hu
    obtain ⟨_, hf0, hc0, hxor⟩ := Finset.mem_filter.mp hu
    exact ⟨u.val, Finset.mem_filter.mpr ⟨u.property,
      (encodeKey_fac_eq_facOfSeed0 hs5 θ u.val).trans hf0,
      (encodeKey_cLocal_eq_cLoc01Seed hth hs5 θ u.val).trans hc0,
      (encodeKey_sPref_iff hth hkey hs5 θ f cl s u.val hf0 hc0).mpr hxor⟩, Subtype.ext rfl⟩

/-! ## Section 4: Shared slot-load falling-moment and disjoint-restriction concentration helpers -/

/-- Raw intra-cubby slot field extracted from `u : Fin U` before `Seed 2` masking. -/
@[expose] def uSlotOf (n_max : ℕ) {U : ℕ} (u : Fin U) : ℕ :=
  ((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)

/-- Upper bound `uSlotOf n_max u < cubbySize n_max`. -/
theorem uSlotOf_lt (n_max : ℕ) {U : ℕ} (u : Fin U) : uSlotOf n_max u < cubbySize n_max :=
  Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)

/-- XOR-masked slot load across `Zsub` under pre-image map `inPre`. -/
@[expose] def slotLoad {α W : Type*} [DecidableEq W] {K : ℕ} (uSlot : α → ℕ)
    (Zsub : Finset α) (inPre : α → W) (ρ : (Zsub.image inPre) → Fin K) (s : Fin K) : ℕ :=
  #{u ∈ Zsub.attach |
    (uSlot u.val ^^^ (ρ ⟨inPre u.val, Finset.mem_image_of_mem inPre u.property⟩).val) = s.val}

/-- Collision-hit predicate matching `FallingMoment` on pre-image `z` and XOR-masked slot `s`. -/
@[expose] def slotHitPred {α W : Type*} {K : ℕ} (uSlot : α → ℕ)
    (Zsub : Finset α) (inPre : α → W) (s : Fin K) (z : W) (v : Fin K) : Prop :=
  ∃ u ∈ Zsub, inPre u = z ∧ (uSlot u ^^^ v.val) = s.val

private theorem sum_slotLoad_eq {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < 2 ^ kExp)
    (Zsub : Finset α) (inPre : α → W) (ρ : (Zsub.image inPre) → Fin (2 ^ kExp)) :
    ∑ s : Fin (2 ^ kExp), slotLoad uSlot Zsub inPre ρ s = #Zsub := by
  let slotFn (u : {u // u ∈ Zsub}) : Fin (2 ^ kExp) :=
    ⟨uSlot u.val ^^^ (ρ ⟨inPre u.val, Finset.mem_image_of_mem inPre u.property⟩).val,
      Nat.xor_lt_two_pow (huSlot u.val) (ρ _).isLt⟩
  have hfib := (Finset.card_eq_sum_card_fiberwise (f := slotFn) (s := Zsub.attach)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
  calc ∑ s : Fin (2 ^ kExp), slotLoad uSlot Zsub inPre ρ s
      = ∑ s : Fin (2 ^ kExp), #{u ∈ Zsub.attach | slotFn u = s} :=
        Finset.sum_congr rfl fun s _ => congrArg Finset.card
          (Finset.filter_congr fun u _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩)
    _ = #(Zsub.attach) := hfib
    _ = #Zsub := Finset.card_attach

/-- Rewrites restricted `slotLoad` as the count of hitting pre-images in `Zsub.image inPre`. -/
theorem slotLoad_restrict_eq_card_hit {α W : Type*} [DecidableEq W] {K : ℕ}
    (uSlot : α → ℕ) (Zsub : Finset α) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (h : W → Fin K) (s : Fin K) [DecidablePred (fun z => slotHitPred uSlot Zsub inPre s z (h z))] :
    slotLoad uSlot Zsub inPre ((Zsub.image inPre).restrict h) s =
      #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (h z)} := by
  unfold slotLoad
  refine Finset.card_bij (fun u _ => inPre u.val) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem inPre u.property,
      ⟨u.val, u.property, rfl, (Finset.mem_filter.mp hu).2⟩⟩
  · intro u₁ hu₁ u₂ hu₂ hz
    have hx₁ : uSlot u₁.val ^^^ (h (inPre u₁.val)).val = s.val := (Finset.mem_filter.mp hu₁).2
    have hx₂ : uSlot u₂.val ^^^ (h (inPre u₂.val)).val = s.val := (Finset.mem_filter.mp hu₂).2
    rw [hz] at hx₁
    have hus : uSlot u₁.val = uSlot u₂.val := by
      have hc := congrArg (· ^^^ (h (inPre u₂.val)).val) (hx₁.trans hx₂.symm)
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
    exact Subtype.ext (hinj u₁.val u₁.property u₂.val u₂.property hz hus)
  · intro z hz
    obtain ⟨_, u, huZ, rfl, hhit⟩ := Finset.mem_filter.mp hz
    exact ⟨⟨u, huZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hhit⟩, rfl⟩

private theorem expect_slotHitPred_eq {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < 2 ^ kExp)
    (Zsub : Finset α) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (s : Fin (2 ^ kExp)) (z : W) [DecidablePred (slotHitPred uSlot Zsub inPre s z)] :
    (𝔼 v : Fin (2 ^ kExp), if slotHitPred uSlot Zsub inPre s z v then (1 : ℝ) else 0) =
      (#{u ∈ Zsub | inPre u = z} : ℝ) / ((2 ^ kExp : ℕ) : ℝ) := by
  rw [Fintype.expect_boole, nnratCast_dens, Fintype.card_fin]
  congr 1
  norm_cast
  refine (Finset.card_bij
    (fun u _ => (⟨uSlot u ^^^ s.val, Nat.xor_lt_two_pow (huSlot u) s.isLt⟩ : Fin (2 ^ kExp)))
    ?_ ?_ ?_).symm
  · intro u hu
    obtain ⟨huZ, hz⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huZ, hz, ?_⟩
    dsimp only
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro u₁ hu₁ u₂ hu₂ hv
    have hus : uSlot u₁ = uSlot u₂ := by
      have hc := congrArg (· ^^^ s.val) (congrArg Fin.val hv)
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
    obtain ⟨hu₁Z, hz₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨hu₂Z, hz₂⟩ := Finset.mem_filter.mp hu₂
    exact hinj u₁ hu₁Z u₂ hu₂Z (hz₁.trans hz₂.symm) hus
  · intro v hv
    obtain ⟨_, u, huZ, hz, hhit⟩ := Finset.mem_filter.mp hv
    refine ⟨u, Finset.mem_filter.mpr ⟨huZ, hz⟩, Fin.ext ?_⟩
    dsimp only
    rw [← hhit, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Total expected hit count across `Zsub.image inPre` equals `#Zsub / 2 ^ kExp`. -/
theorem sum_expect_slotHitPred_eq {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < 2 ^ kExp)
    (Zsub : Finset α) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (s : Fin (2 ^ kExp)) [DecidableRel (slotHitPred uSlot Zsub inPre s)] :
    ∑ z ∈ Zsub.image inPre,
        (𝔼 v : Fin (2 ^ kExp), if slotHitPred uSlot Zsub inPre s z v then (1 : ℝ) else 0) =
      (#Zsub : ℝ) / ((2 ^ kExp : ℕ) : ℝ) := by
  have hpt (z : W) :
      (𝔼 v : Fin (2 ^ kExp), if slotHitPred uSlot Zsub inPre s z v then (1 : ℝ) else 0) =
        (#{u ∈ Zsub | inPre u = z} : ℝ) / ((2 ^ kExp : ℕ) : ℝ) :=
    expect_slotHitPred_eq uSlot huSlot Zsub inPre hinj s z
  simp_rw [hpt, ← Finset.sum_div, ← Nat.cast_sum]
  rw [← Finset.card_eq_sum_card_fiberwise (f := inPre) (s := Zsub) (t := Zsub.image inPre)
    (fun u hu => Finset.mem_image_of_mem inPre hu)]

private theorem slotLoad_filter_and_eq {α W : Type*} [DecidableEq W] {K : ℕ}
    (uSlot : α → ℕ) (Z : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (inPre : α → W) (h : W → Fin K) (s : Fin K) :
    slotLoad uSlot (Z.filter fun u => P u ∧ Q u) inPre
        (((Z.filter fun u => P u ∧ Q u).image inPre).restrict h) s =
      #{u ∈ Z | P u ∧ Q u ∧ (uSlot u ^^^ (h (inPre u)).val) = s.val} := by
  unfold slotLoad
  refine Finset.card_bij (fun u _ => u.val) ?_ (fun _ _ _ _ heq => Subtype.ext heq) ?_
  · intro u hu
    obtain ⟨huZ, hP, hQ⟩ := Finset.mem_filter.mp u.property
    exact Finset.mem_filter.mpr ⟨huZ, hP, hQ, (Finset.mem_filter.mp hu).2⟩
  · intro u hu
    obtain ⟨huZ, hP, hQ, hxor⟩ := Finset.mem_filter.mp hu
    exact ⟨⟨u, Finset.mem_filter.mpr ⟨huZ, hP, hQ⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxor⟩, rfl⟩

private theorem cubby_inj_on_filter {U n_max w₂ : ℕ} (Z : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ) (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂) (f cl : ℕ) :
    ∀ u₁ ∈ Z.attach.filter (fun u => facFn u.val = f ∧ cLocalFn u.val = cl),
      ∀ u₂ ∈ Z.attach.filter (fun u => facFn u.val = f ∧ cLocalFn u.val = cl),
        (⟨inPreFn u₁.val, hmem_W₂ u₁.val u₁.property⟩ : W₂) =
          ⟨inPreFn u₂.val, hmem_W₂ u₂.val u₂.property⟩ →
        uSlotOf n_max u₁.val = uSlotOf n_max u₂.val → u₁ = u₂ :=
  fun u₁ _ u₂ _ hp hs =>
    Subtype.ext (hinj_uSlot u₁.val u₁.property u₂.val u₂.property (congrArg Subtype.val hp) hs)

/-- Bounded-score `2 * m * K`-wise independent tail bound `2 * (1 / 2) ^ m`. -/
theorem dens_sum_restrict_gt_le_two_pow {ι α β Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {m K kIndep : ℕ} (hm : 1 ≤ m)
    {H : ι → α → Y} (hh : IsKWiseIndependentHash kIndep H) (hk : 2 * m * K ≤ kIndep)
    (R : Finset β) (B : β → Finset α) (hB : ∀ b ∈ R, #(B b) ≤ K)
    (hdisj : (R : Set β).Pairwise fun b₁ b₂ => Disjoint (B b₁) (B b₂))
    (score : (b : β) → (B b → Y) → ℝ) (hscore : ∀ b ∈ R, ∀ u, score b u ∈ Set.Icc 0 1)
    {μ a : ℝ} (hmean : ∑ b ∈ R, (𝔼 t, score b ((B b).restrict (H t))) ≤ μ)
    (ha : 0 < a) (haμ : a ≤ μ) (h6 : 6 * (m : ℝ) * μ ≤ a ^ 2)
    [DecidablePred (fun t : ι => μ + a < ∑ b ∈ R, score b ((B b).restrict (H t)))] :
    (dens ({t : ι | μ + a < ∑ b ∈ R, score b ((B b).restrict (H t))} : Finset ι) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ m := by
  classical
  have hmμ : 2 * (m : ℝ) ≤ 3 * μ := by
    have hμ_pos : 0 < μ := ha.trans_le haμ
    have h6' : (6 * (m : ℝ)) * μ ≤ μ * μ :=
      h6.trans ((sq a).le.trans (mul_self_le_mul_self ha.le haμ))
    have h6m : 6 * (m : ℝ) ≤ μ := le_of_mul_le_mul_right h6' hμ_pos
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hconc := dens_abs_sum_restrict_sub_expect_le hm hh hk R B hB hdisj score hscore hmean
    hmμ ha
  have hrat : 3 * (m : ℝ) * μ / a ^ 2 ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (pow_pos ha 2)]
    linarith
  have hsub : ({t : ι | μ + a < ∑ b ∈ R, score b ((B b).restrict (H t))} : Finset ι) ⊆
      ({t : ι | a ≤ |∑ b ∈ R,
        (score b ((B b).restrict (H t)) - 𝔼 t', score b ((B b).restrict (H t')))|} : Finset ι) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_sub_distrib]
    exact (by linarith [ht.2, hmean] : a ≤ _).trans (le_abs_self _)
  have hμ0 : 0 ≤ μ := ha.le.trans haμ
  exact (NNRat.cast_le.mpr (Finset.dens_le_dens hsub)).trans
    (hconc.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (by positivity) (sq_nonneg a)) hrat m) (by norm_num)))

/-! ## Section 5: `bktCubeSum` bottom-table concentration (`Seed 2`) -/

private theorem rawBktCube_le {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < 2 ^ kExp)
    (Zsub : Finset α) (hZ : #Zsub ≤ 2 ^ kExp) (inPre : α → W)
    (ρ : (Zsub.image inPre) → Fin (2 ^ kExp)) :
    (∑ s : Fin (2 ^ kExp),
      let ms := slotLoad uSlot Zsub inPre ρ s
      if 2 ≤ ms then bktTableCells ms else 0) ≤ 32 * (2 ^ kExp) ^ 3 := by
  have hsum : ∑ s : Fin (2 ^ kExp), slotLoad uSlot Zsub inPre ρ s ≤ 2 ^ kExp :=
    (sum_slotLoad_eq uSlot huSlot Zsub inPre ρ).le.trans hZ
  calc (∑ s : Fin (2 ^ kExp),
        let ms := slotLoad uSlot Zsub inPre ρ s
        if 2 ≤ ms then bktTableCells ms else 0)
      ≤ ∑ s : Fin (2 ^ kExp), 32 * slotLoad uSlot Zsub inPre ρ s * (2 ^ kExp) ^ 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        dsimp only
        have hms : slotLoad uSlot Zsub inPre ρ s ≤ 2 ^ kExp :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hsum
        split_ifs with h2
        · calc bktTableCells (slotLoad uSlot Zsub inPre ρ s)
              ≤ 32 * (slotLoad uSlot Zsub inPre ρ s) ^ 3 := (bktTableCells_bounds (by omega)).2
            _ = 32 * slotLoad uSlot Zsub inPre ρ s * (slotLoad uSlot Zsub inPre ρ s) ^ 2 := by ring
            _ ≤ 32 * slotLoad uSlot Zsub inPre ρ s * (2 ^ kExp) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hms 2)
        · exact Nat.zero_le _
    _ = 32 * (∑ s : Fin (2 ^ kExp), slotLoad uSlot Zsub inPre ρ s) * (2 ^ kExp) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 32 * 2 ^ kExp * (2 ^ kExp) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hsum)
    _ = 32 * (2 ^ kExp) ^ 3 := by ring

private theorem expect_bktCube_cubby_le {Bot₂ α W : Type*} [Fintype Bot₂] [DecidableEq W]
    {kExp kIndep : ℕ} (hk3 : 3 ≤ kIndep) (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < 2 ^ kExp)
    (Zsub : Finset α) (hZ : #Zsub ≤ 2 ^ kExp) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (H : Bot₂ → W → Fin (2 ^ kExp)) (hh : IsKWiseIndependentHash kIndep H) :
    𝔼 t2 : Bot₂, ((∑ s : Fin (2 ^ kExp),
      let ms := slotLoad uSlot Zsub inPre ((Zsub.image inPre).restrict (H t2)) s
      if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) ≤ 160 * ((2 ^ kExp : ℕ) : ℝ) := by
  classical
  have hmean_s (s : Fin (2 ^ kExp)) :
      ∑ z ∈ Zsub.image inPre,
        (𝔼 v : Fin (2 ^ kExp), if slotHitPred uSlot Zsub inPre s z v then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_expect_slotHitPred_eq uSlot huSlot Zsub inPre hinj s,
      div_le_one (Nat.cast_pos.mpr (Nat.two_pow_pos kExp))]
    exact_mod_cast hZ
  have hexp_s (s : Fin (2 ^ kExp)) :
      𝔼 t2 : Bot₂, ((if 2 ≤ #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)} then
        bktTableCells #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)}
        else 0 : ℕ) : ℝ) ≤ 160 := by
    have h2 := expect_choose_hit_le (hh.mono (by omega : 2 ≤ kIndep)) (Zsub.image inPre)
      (slotHitPred uSlot Zsub inPre s) (hmean_s s)
    have h3 := expect_choose_hit_le (hh.mono hk3) (Zsub.image inPre)
      (slotHitPred uSlot Zsub inPre s) (hmean_s s)
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, one_pow] at h2
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, one_pow] at h3
    have hpt (t2 : Bot₂) :
        ((if 2 ≤ #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)} then
          bktTableCells #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)}
          else 0 : ℕ) : ℝ) ≤
        192 * (((#{z ∈ Zsub.image inPre |
          slotHitPred uSlot Zsub inPre s z (H t2 z)}).choose 3 : ℕ) : ℝ) +
        256 * (((#{z ∈ Zsub.image inPre |
          slotHitPred uSlot Zsub inPre s z (H t2 z)}).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast bktTableCells_le_choose _
    refine (Finset.expect_le_expect fun t2 _ => hpt t2).trans ?_
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
    linarith
  have hrew (t2 : Bot₂) :
      ((∑ s : Fin (2 ^ kExp),
        let ms := slotLoad uSlot Zsub inPre ((Zsub.image inPre).restrict (H t2)) s
        if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) =
      ∑ s : Fin (2 ^ kExp),
        ((if 2 ≤ #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)} then
          bktTableCells #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)}
          else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ => by
      dsimp only
      rw [slotLoad_restrict_eq_card_hit uSlot Zsub inPre hinj (H t2) s]
  simp_rw [hrew]
  rw [Finset.expect_sum_comm]
  calc ∑ s : Fin (2 ^ kExp), _
      ≤ ∑ _s : Fin (2 ^ kExp), (160 : ℝ) := Finset.sum_le_sum fun s _ => hexp_s s
    _ = 160 * ((2 ^ kExp : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private theorem bktCube_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let K := cubbySize n_max
    let μ : ℝ := 5 * (n_max : ℝ) / (K : ℝ) ^ 3
    let a : ℝ := 3 * (n_max : ℝ) / (K : ℝ) ^ 3
    0 < a ∧ a ≤ μ ∧ 6 * (mConc c n_max : ℝ) * μ ≤ a ^ 2 := by
  intro K μ a
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hK3_pos : (0 : ℝ) < (K : ℝ) ^ 3 := pow_pos hK_pos 3
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hK_eq : K = (slabScale n_max) ^ 6 := cubbySize_eq_slabScale_pow n_max
  have hm_L2 : 20 * mConc c n_max ≤ (slabScale n_max) ^ 2 :=
    mConc_scaled_le_slabScale_sq hth (by decide)
  have hnat : 30 * mConc c n_max * K ^ 3 ≤ 9 * n_max := by
    calc 30 * mConc c n_max * K ^ 3
        = 30 * mConc c n_max * (slabScale n_max) ^ 18 := by
          rw [hK_eq]
          ring
      _ ≤ (2 * (20 * mConc c n_max)) * (slabScale n_max) ^ 18 :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * (slabScale n_max) ^ 2) * (slabScale n_max) ^ 18 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm_L2)
      _ = 2 * (slabScale n_max) ^ 20 := by ring
      _ ≤ slabScale n_max * (slabScale n_max) ^ 20 := Nat.mul_le_mul_right _ (by omega)
      _ = (slabScale n_max) ^ 21 := by ring
      _ ≤ n_max := scale_pow_le_nMax hth (by decide)
      _ ≤ 9 * n_max := by omega
  refine ⟨div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn_pos)) hK3_pos,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n_max))
      hK3_pos.le, ?_⟩
  have hK6_pos : (0 : ℝ) < ((K : ℝ) ^ 3) ^ 2 := pow_pos hK3_pos 2
  have hrew : 6 * (mConc c n_max : ℝ) * μ =
      (30 * (mConc c n_max : ℝ) * (K : ℝ) ^ 3 * (n_max : ℝ)) / ((K : ℝ) ^ 3) ^ 2 := by
    dsimp only [μ]
    field_simp [hK3_pos.ne']
    ring
  have ha_sq : a ^ 2 = (9 * (n_max : ℝ) * (n_max : ℝ)) / ((K : ℝ) ^ 3) ^ 2 := by
    dsimp only [a]
    rw [div_pow]
    ring
  rw [hrew, ha_sq]
  refine div_le_div_of_nonneg_right ?_ hK6_pos.le
  have hr : 30 * (mConc c n_max : ℝ) * (K : ℝ) ^ 3 ≤ 9 * (n_max : ℝ) := by exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n_max)

private theorem numFac_mul_cubbies_mul_cubbySize_le (n_max : ℕ) :
    SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max ≤ n_max := by
  calc SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max
      = SuccinctWhp.numBucketsWhp n_max * (cubbiesPerFac n_max * cubbySize n_max) := by ring
    _ ≤ SuccinctWhp.numBucketsWhp n_max * (n_max / SuccinctWhp.numBucketsWhp n_max) :=
        Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
    _ ≤ n_max := Nat.mul_div_le n_max _

private theorem bktCubeSum_mean_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * cubbySize n_max) H) :
    let F := SuccinctWhp.numBucketsWhp n_max
    let Cf := cubbiesPerFac n_max
    let K := cubbySize n_max
    let uSlot (u : {v : Fin U // v ∈ Z}) : ℕ := uSlotOf n_max u.val
    let inPre (u : {v : Fin U // v ∈ Z}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
    let Zfc (fc : Fin F × Fin Cf) :=
      Z.attach.filter fun u => facFn u.val = fc.1.val ∧ cLocalFn u.val = fc.2.val
    ∑ fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)),
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := slotLoad uSlot (Zfc fc) inPre (((Zfc fc).image inPre).restrict (H t2)) s
        if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3)) ≤
      5 * (n_max : ℝ) / (K : ℝ) ^ 3 := by
  intro F Cf K uSlot inPre Zfc
  have hk3 : 3 ≤ 2 * mConc c n_max * K := by
    have hm1 := one_le_mConc c n_max
    have hK4 : 4 ≤ K := by
      rw [show K = (slabScale n_max) ^ 6 from cubbySize_eq_slabScale_pow n_max]
      have hL := le_slabScale_of_kickThreshold hth
      exact (by decide : 4 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left (by omega) 6)
    nlinarith
  have hper (fc : Fin F × Fin Cf) :
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := slotLoad uSlot (Zfc fc) inPre (((Zfc fc).image inPre).restrict (H t2)) s
        if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3)) ≤
        5 / (K : ℝ) ^ 2 := by
    have hcard : #(Zfc fc) ≤ K := by
      have h := hcub_le fc.1 fc.2
      rwa [← attach_map_val (s := Z), filter_map, card_map] at h
    have hexp := expect_bktCube_cubby_le hk3 uSlot (fun u => uSlotOf_lt n_max u.val)
      (Zfc fc) hcard inPre (cubby_inj_on_filter Z facFn cLocalFn inPreFn hinj_uSlot W₂ hmem_W₂
        fc.1.val fc.2.val) H hh_ind
    simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← div_eq_mul_inv]
    calc _ ≤ (160 * (K : ℝ)) / (32 * (K : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right hexp (by positivity)
      _ = 5 / (K : ℝ) ^ 2 := by
            have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.two_pow_pos _)).ne'
            field_simp [hKne]
            ring
  have hFCK : F * Cf * K ≤ n_max := numFac_mul_cubbies_mul_cubbySize_le n_max
  calc ∑ fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)), _
      ≤ ∑ _fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)), (5 / (K : ℝ) ^ 2) :=
        Finset.sum_le_sum fun fc _ => hper fc
    _ = ((F * Cf : ℕ) : ℝ) * (5 / (K : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((n_max : ℝ) / (K : ℝ)) * (5 / (K : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))]
        exact_mod_cast hFCK
    _ = 5 * (n_max : ℝ) / (K : ℝ) ^ 3 := by ring

private theorem cubby_image_pairwiseDisjoint {U w₂ : ℕ} {ι : Type*} [Fintype ι]
    (Z : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ) (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (toFac toCl : ι → ℕ)
    (hinjIdx : ∀ i₁ i₂ : ι, toFac i₁ = toFac i₂ → toCl i₁ = toCl i₂ → i₁ = i₂) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i₁ i₂ =>
      Disjoint
        ((Z.attach.filter fun u => facFn u.val = toFac i₁ ∧ cLocalFn u.val = toCl i₁).image
          fun u => (⟨inPreFn u.val, hmem_W₂ u.val u.property⟩ : W₂))
        ((Z.attach.filter fun u => facFn u.val = toFac i₂ ∧ cLocalFn u.val = toCl i₂).image
          fun u => (⟨inPreFn u.val, hmem_W₂ u.val u.property⟩ : W₂)) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨u₂, hu₂, hzeq⟩ := Finset.mem_image.mp hz₂
  obtain ⟨_, hf₁, hc₁⟩ := Finset.mem_filter.mp hu₁
  obtain ⟨_, hf₂, hc₂⟩ := Finset.mem_filter.mp hu₂
  have hdiff : facFn u₁.val ≠ facFn u₂.val ∨ cLocalFn u₁.val ≠ cLocalFn u₂.val := by
    by_contra hnot
    push Not at hnot
    exact hne (hinjIdx i₁ i₂ (hf₁.symm.trans (hnot.1.trans hf₂))
      (hc₁.symm.trans (hnot.2.trans hc₂)))
  exact hdisj_cub u₁.val u₁.property u₂.val u₂.property hdiff (congrArg Subtype.val hzeq.symm)

private theorem bktCubeSum_bot_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U))
    (facFn : Fin U → ℕ) (cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * cubbySize n_max) H)
    [inst : DecidablePred (fun t2 : Bot₂ => 256 * n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
        ∑ s : Fin (cubbySize n_max),
          let ms := #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
            (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
          if 2 ≤ ms then bktTableCells ms else 0)] :
    (dens ({t2 : Bot₂ | 256 * n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
        ∑ s : Fin (cubbySize n_max),
          let ms := #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
            (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
          if 2 ≤ ms then bktTableCells ms else 0} : Finset Bot₂) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty (Fin (cubbySize n_max)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hK_pos : (0 : ℝ) < cubbySize n_max := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  let F := SuccinctWhp.numBucketsWhp n_max
  let Cf := cubbiesPerFac n_max
  let K := cubbySize n_max
  let uSlot (u : {v : Fin U // v ∈ Z}) : ℕ := uSlotOf n_max u.val
  let inPre (u : {v : Fin U // v ∈ Z}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
  let Zfc (fc : Fin F × Fin Cf) : Finset {v : Fin U // v ∈ Z} :=
    Z.attach.filter fun u => facFn u.val = fc.1.val ∧ cLocalFn u.val = fc.2.val
  let Bfc (fc : Fin F × Fin Cf) : Finset W₂ := (Zfc fc).image inPre
  have hZfc_card (fc : Fin F × Fin Cf) : #(Zfc fc) ≤ K := by
    have h := hcub_le fc.1 fc.2
    rwa [← attach_map_val (s := Z), filter_map, card_map] at h
  have hB_disj := cubby_image_pairwiseDisjoint Z facFn cLocalFn inPreFn hdisj_cub W₂ hmem_W₂
    (fun fc : Fin F × Fin Cf => fc.1.val) (fun fc => fc.2.val)
    (fun _ _ hf hc => Prod.ext (Fin.ext hf) (Fin.ext hc))
  let score (fc : Fin F × Fin Cf) (ρ : Bfc fc → Fin K) : ℝ :=
    ((∑ s : Fin K, let ms := slotLoad uSlot (Zfc fc) inPre ρ s
      if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3)
  have hscore_Icc : ∀ fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)), ∀ ρ,
      score fc ρ ∈ Set.Icc 0 1 := fun fc _ ρ => ⟨by positivity, by
    rw [div_le_one (by positivity : (0 : ℝ) < 32 * (K : ℝ) ^ 3)]
    exact_mod_cast rawBktCube_le uSlot (fun u => uSlotOf_lt n_max u.val) (Zfc fc) (hZfc_card fc)
      inPre ρ⟩
  obtain ⟨ha_pos, haμ, h6⟩ := bktCube_moment_budget hth
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh_ind le_rfl
    Finset.univ Bfc (fun fc _ => Finset.card_image_le.trans (hZfc_card fc))
    hB_disj score hscore_Icc
    (bktCubeSum_mean_le hth Z facFn cLocalFn hcub_le inPreFn hinj_uSlot W₂ hmem_W₂ H hh_ind)
    ha_pos haμ h6
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t2 ht2 => ?_)).trans
    (hconc.trans ?_)
  · rw [Finset.mem_filter] at ht2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hthresh : 5 * (n_max : ℝ) / (K : ℝ) ^ 3 + 3 * (n_max : ℝ) / (K : ℝ) ^ 3 =
        ((256 * n_max : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3) := by
      push_cast
      ring
    rw [hthresh]
    dsimp only [score]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    refine div_lt_div_of_pos_right (Nat.cast_lt.mpr ?_) (by positivity)
    rw [Fintype.sum_prod_type]
    exact ht2.2.trans_eq (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun cl _ =>
      Finset.sum_congr rfl fun s _ => by rw [slotLoad_filter_and_eq])
  · refine (two_mul_half_pow_mConc_le hth).trans ?_
    have hn1 : (1 : ℝ) ≤ n_max := by exact_mod_cast hn_pos
    gcongr
    omega

/-! ## Section 6: `facBktOverflowCount` bottom-table concentration (`Seed 2`) -/

private theorem six_pow_mul_L12_le_factorial {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    6 ^ (4 * Dynamic.logLogFactor n_max) * (slabScale n_max) ^ 12 ≤
      (4 * Dynamic.logLogFactor n_max).factorial := by
  have hell := sixtyFive_le_logLogFactor hth
  set r := 4 * Dynamic.logLogFactor n_max
  have hr_ge : 3 * 48 ≤ r := by
    dsimp only [r]
    omega
  have h1 : (3 * 48) ^ r ≤ 3 ^ r * r.factorial :=
    (Nat.pow_le_pow_left hr_ge r).trans (Nat.pow_self_le_three_pow_mul_factorial r)
  rw [Nat.mul_pow] at h1
  have h48 : 48 ^ r ≤ r.factorial := Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h6L : 6 ^ r * (slabScale n_max) ^ 12 = 6 ^ r * 8 ^ r := by
    congr 1
    dsimp only [r]
    unfold slabScale
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    ring
  rw [h6L, ← Nat.mul_pow]
  exact h48

private theorem expect_ovfSlot_le {Bot₂ α W : Type*} [Fintype Bot₂] [DecidableEq W]
    {c n_max kIndep : ℕ} (hth : kickThreshold c ≤ n_max)
    (hr_ind : 4 * Dynamic.logLogFactor n_max ≤ kIndep)
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < cubbySize n_max)
    (Zsub : Finset α) (hZ : #Zsub ≤ 6 * cubbySize n_max) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (H : Bot₂ → W → Fin (cubbySize n_max)) (hh : IsKWiseIndependentHash kIndep H)
    (s : Fin (cubbySize n_max)) [instHit : DecidableRel (slotHitPred uSlot Zsub inPre s)] :
    let B := Zsub.image inPre
    𝔼 t2 : Bot₂, ((if bktCapKick n_max < #{z ∈ B | slotHitPred uSlot Zsub inPre s z (H t2 z)} then
      #{z ∈ B | slotHitPred uSlot Zsub inPre s z (H t2 z)} else 0 : ℕ) : ℝ) ≤
      6 / (cubbySize n_max : ℝ) := by
  intro B
  let K := cubbySize n_max
  let r := 4 * Dynamic.logLogFactor n_max
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hmean : ∑ z ∈ B, (𝔼 v : Fin K, if slotHitPred uSlot Zsub inPre s z v then (1 : ℝ) else 0) ≤
      6 := by
    have hsum : ∑ z ∈ B,
        (𝔼 v : Fin K, if slotHitPred uSlot Zsub inPre s z v then (1 : ℝ) else 0) =
        (#Zsub : ℝ) / (K : ℝ) :=
      @sum_expect_slotHitPred_eq _ _ _ (cubbyExp n_max) uSlot huSlot Zsub inPre hinj s instHit
    rw [hsum, div_le_iff₀ hK_pos]
    exact_mod_cast hZ
  have hd := dens_card_hit_ge_le (hh.mono hr_ind) B (slotHitPred uSlot Zsub inPre s) hmean
  let evR : Finset Bot₂ := {t2 : Bot₂ | r ≤ #{z ∈ B | slotHitPred uSlot Zsub inPre s z (H t2 z)}}
  have hd_le : (dens evR : ℝ) ≤ 1 / (K : ℝ) ^ 2 := by
    have hK2 : (K : ℝ) ^ 2 = (slabScale n_max : ℝ) ^ 12 := by
      dsimp only [K]
      rw [cubbySize_eq_slabScale_pow n_max]
      push_cast
      ring
    have h6r_pos : (0 : ℝ) < (6 : ℝ) ^ r := by positivity
    have hreal_fac : (6 : ℝ) ^ r * (slabScale n_max : ℝ) ^ 12 ≤ (r.factorial : ℝ) := by
      exact_mod_cast six_pow_mul_L12_le_factorial hth
    rw [hK2, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (slabScale_pos n_max)) 12)]
    calc (dens evR : ℝ) * (slabScale n_max : ℝ) ^ 12
        = ((dens evR : ℝ) * ((6 : ℝ) ^ r * (slabScale n_max : ℝ) ^ 12)) / (6 : ℝ) ^ r := by
          field_simp [h6r_pos.ne']
      _ ≤ ((dens evR : ℝ) * (r.factorial : ℝ)) / (6 : ℝ) ^ r :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hreal_fac (NNRat.cast_nonneg _)) h6r_pos.le
      _ ≤ 1 := by
          refine (div_le_one h6r_pos).mpr ?_
          dsimp only [evR, r]
          linarith
  have hpt (t2 : Bot₂) :
      ((if bktCapKick n_max < #{z ∈ B | slotHitPred uSlot Zsub inPre s z (H t2 z)} then
        #{z ∈ B | slotHitPred uSlot Zsub inPre s z (H t2 z)} else 0 : ℕ) : ℝ) ≤
      (6 * (K : ℝ)) *
        (if r ≤ #{z ∈ B | slotHitPred uSlot Zsub inPre s z (H t2 z)} then 1 else 0) := by
    split_ifs with hgt hge
    · rw [mul_one]
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hZ)
    · exfalso
      unfold bktCapKick at hgt
      dsimp only [r] at hge
      omega
    · rw [Nat.cast_zero, mul_one]
      positivity
    · norm_num
  refine (Finset.expect_le_expect fun t2 _ => hpt t2).trans ?_
  rw [← Finset.mul_expect, Fintype.expect_boole]
  calc (6 * (K : ℝ)) * (dens evR : ℝ) ≤ (6 * (K : ℝ)) * (1 / (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hd_le (by positivity)
    _ = 6 / (K : ℝ) := by field_simp [hK_pos.ne']

private theorem expect_ovfCubby_le {Bot₂ α W : Type*} [Fintype Bot₂] [DecidableEq W]
    {c n_max kIndep : ℕ} (hth : kickThreshold c ≤ n_max)
    (hr_ind : 4 * Dynamic.logLogFactor n_max ≤ kIndep)
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < cubbySize n_max)
    (Zsub : Finset α) (hZ : #Zsub ≤ 6 * cubbySize n_max) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (H : Bot₂ → W → Fin (cubbySize n_max)) (hh : IsKWiseIndependentHash kIndep H) :
    𝔼 t2 : Bot₂, ((∑ s : Fin (cubbySize n_max),
      let ms := slotLoad uSlot Zsub inPre ((Zsub.image inPre).restrict (H t2)) s
      if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) ≤ 6 := by
  classical
  have hK_pos : (0 : ℝ) < cubbySize n_max := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hrew (t2 : Bot₂) :
      ((∑ s : Fin (cubbySize n_max),
        let ms := slotLoad uSlot Zsub inPre ((Zsub.image inPre).restrict (H t2)) s
        if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) =
      ∑ s : Fin (cubbySize n_max),
        ((if bktCapKick n_max < #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)}
          then #{z ∈ Zsub.image inPre | slotHitPred uSlot Zsub inPre s z (H t2 z)}
          else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun s _ => by
      dsimp only
      rw [slotLoad_restrict_eq_card_hit uSlot Zsub inPre hinj (H t2) s]
  simp_rw [hrew]
  rw [Finset.expect_sum_comm]
  calc ∑ s : Fin (cubbySize n_max), _
      ≤ ∑ _s : Fin (cubbySize n_max), (6 / (cubbySize n_max : ℝ)) :=
        Finset.sum_le_sum fun s _ =>
          expect_ovfSlot_le hth hr_ind uSlot huSlot Zsub hZ inPre hinj H hh s
    _ = 6 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ 6 hK_pos.ne']

private theorem facOvf_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let L := slabScale n_max
    let μ : ℝ := (L : ℝ) ^ 4 / 12
    0 < μ ∧ 2 ≤ μ ∧ 6 * (mConc c n_max : ℝ) * μ ≤ μ ^ 2 := by
  intro L μ
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hm_L4 : 72 * mConc c n_max ≤ L ^ 4 := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ (by omega)
    calc 72 * mConc c n_max ≤ L ^ 2 := mConc_scaled_le_slabScale_sq hth (by decide)
      _ = L ^ 2 * 1 := (mul_one _).symm
      _ ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_left _ hL2
      _ = L ^ 4 := by ring
  refine ⟨div_pos (pow_pos hL_pos 4) (by norm_num), ?_, ?_⟩
  · have h24 : 24 ≤ L ^ 4 :=
      (by decide : 24 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left (by omega : 3 ≤ L) 4)
    dsimp only [μ]
    cast_linarith [h24]
  · have hr : 72 * (mConc c n_max : ℝ) ≤ (L : ℝ) ^ 4 := by exact_mod_cast hm_L4
    dsimp only [μ]
    rw [show 6 * (mConc c n_max : ℝ) * ((L : ℝ) ^ 4 / 12) =
          (72 * (mConc c n_max : ℝ) * (L : ℝ) ^ 4) / 144 by ring,
        show ((L : ℝ) ^ 4 / 12) ^ 2 = ((L : ℝ) ^ 4 * (L : ℝ) ^ 4) / 144 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) (by norm_num)

private theorem facBktOverflow_mean_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ S, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (12 * mConc c n_max * cubbySize n_max) H)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    let Cf := cubbiesPerFac n_max
    let K := cubbySize n_max
    let uSlot (u : {v : Fin U // v ∈ S}) : ℕ := uSlotOf n_max u.val
    let inPre (u : {v : Fin U // v ∈ S}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
    let Zcl (cl : Fin Cf) :=
      S.attach.filter fun u => facFn u.val = f.val ∧ cLocalFn u.val = cl.val
    ∑ cl ∈ (Finset.univ : Finset (Fin Cf)),
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := slotLoad uSlot (Zcl cl) inPre (((Zcl cl).image inPre).restrict (H t2)) s
        if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) / (6 * (K : ℝ))) ≤
      (slabScale n_max : ℝ) ^ 4 / 12 := by
  intro Cf K uSlot inPre Zcl
  have hr_ind : 4 * Dynamic.logLogFactor n_max ≤ 12 * mConc c n_max * K := by
    have hell_K : Dynamic.logLogFactor n_max ≤ K := by
      have hexp : Dynamic.logLogFactor n_max ≤ cubbyExp n_max := by
        unfold cubbyExp
        omega
      exact (@Nat.lt_two_pow_self (Dynamic.logLogFactor n_max)).le.trans
        (Nat.pow_le_pow_right two_pos hexp)
    have hm1 := one_le_mConc c n_max
    nlinarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hper (cl : Fin Cf) :
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := slotLoad uSlot (Zcl cl) inPre (((Zcl cl).image inPre).restrict (H t2)) s
        if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) / (6 * (K : ℝ))) ≤ 1 / (K : ℝ) := by
    have hcard : #(Zcl cl) ≤ 6 * K := by
      have h := hcub_le f cl
      rwa [← attach_map_val (s := S), filter_map, card_map] at h
    have hexp := expect_ovfCubby_le hth hr_ind uSlot (fun u => uSlotOf_lt n_max u.val)
      (Zcl cl) hcard inPre (cubby_inj_on_filter S facFn cLocalFn inPreFn hinj_uSlot W₂ hmem_W₂
        f.val cl.val) H hh_ind
    simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← div_eq_mul_inv]
    calc _ ≤ 6 / (6 * (K : ℝ)) := div_le_div_of_nonneg_right hexp (by positivity)
      _ = 1 / (K : ℝ) := by field_simp [hK_pos.ne']
  calc ∑ cl ∈ (Finset.univ : Finset (Fin Cf)), _
      ≤ ∑ _cl ∈ (Finset.univ : Finset (Fin Cf)), (1 / (K : ℝ)) :=
        Finset.sum_le_sum fun cl _ => hper cl
    _ = (Cf : ℝ) / (K : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
          ← div_eq_mul_inv]
    _ ≤ 2 := by
        rw [div_le_iff₀ hK_pos]
        have hCf_le : Cf ≤ 2 * K := by
          have h := (cubbiesPerFac_lt n_max).le
          rwa [Nat.pow_succ', ← show K = 2 ^ cubbyExp n_max from rfl] at h
        exact_mod_cast hCf_le
    _ ≤ (slabScale n_max : ℝ) ^ 4 / 12 := (facOvf_moment_budget hth).2.1

private theorem facBktOverflow_per_fac_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn : Fin U → ℕ) (cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (hinj_uSlot : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ S, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (12 * mConc c n_max * cubbySize n_max) H)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    (dens ({t2 : Bot₂ | (slabScale n_max) ^ 10 <
      ∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0} : Finset Bot₂) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ mConc c n_max := by
  classical
  have : Nonempty (Fin (cubbySize n_max)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let L := slabScale n_max
  let Cf := cubbiesPerFac n_max
  let K := cubbySize n_max
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  let uSlot (u : {v : Fin U // v ∈ S}) : ℕ := uSlotOf n_max u.val
  let inPre (u : {v : Fin U // v ∈ S}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
  let Zcl (cl : Fin Cf) : Finset {v : Fin U // v ∈ S} :=
    S.attach.filter fun u => facFn u.val = f.val ∧ cLocalFn u.val = cl.val
  let Bcl (cl : Fin Cf) : Finset W₂ := (Zcl cl).image inPre
  have hZcl_card (cl : Fin Cf) : #(Zcl cl) ≤ 6 * K := by
    have h := hcub_le f cl
    rwa [← attach_map_val (s := S), filter_map, card_map] at h
  have hB_disj := cubby_image_pairwiseDisjoint S facFn cLocalFn inPreFn hdisj_cub W₂ hmem_W₂
    (fun _ : Fin Cf => f.val) (fun cl => cl.val) (fun _ _ _ hc => Fin.ext hc)
  let score (cl : Fin Cf) (ρ : Bcl cl → Fin K) : ℝ :=
    ((∑ s : Fin K, let ms := slotLoad uSlot (Zcl cl) inPre ρ s
      if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) / (6 * (K : ℝ))
  have hscore_Icc : ∀ cl ∈ (Finset.univ : Finset (Fin Cf)), ∀ ρ,
      score cl ρ ∈ Set.Icc 0 1 := fun cl _ ρ => ⟨by positivity,
    (div_le_one (by positivity : (0 : ℝ) < 6 * (K : ℝ))).mpr <| by
      exact_mod_cast (Finset.sum_le_sum fun s _ => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _).trans
        ((sum_slotLoad_eq uSlot (fun u => uSlotOf_lt n_max u.val) (Zcl cl) inPre ρ).le.trans
          (hZcl_card cl))⟩
  obtain ⟨hμ_pos, _, h6⟩ := facOvf_moment_budget hth
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh_ind
    (le_of_eq (by ring : 2 * mConc c n_max * (6 * K) = 12 * mConc c n_max * K))
    Finset.univ Bcl (fun cl _ => Finset.card_image_le.trans (hZcl_card cl))
    hB_disj score hscore_Icc
    (facBktOverflow_mean_le hth S facFn cLocalFn hcub_le inPreFn hinj_uSlot W₂ hmem_W₂ H hh_ind f)
    hμ_pos le_rfl h6
  refine (NNRat.cast_le.mpr (Finset.dens_le_dens fun t2 ht2 => ?_)).trans hconc
  rw [Finset.mem_filter] at ht2 ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hL6_ne : (L : ℝ) ^ 6 ≠ 0 := (pow_pos (Nat.cast_pos.mpr (slabScale_pos n_max)) 6).ne'
  have hK_eq : (K : ℝ) = (L : ℝ) ^ 6 := by exact_mod_cast cubbySize_eq_slabScale_pow n_max
  have hthresh : (L : ℝ) ^ 4 / 12 + (L : ℝ) ^ 4 / 12 = ((L ^ 10 : ℕ) : ℝ) / (6 * (K : ℝ)) := by
    rw [hK_eq]
    push_cast
    field_simp [hL6_ne]
    ring
  rw [hthresh]
  dsimp only [score]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  refine div_lt_div_of_pos_right (Nat.cast_lt.mpr ?_) (by positivity)
  exact ht2.2.trans_eq (Finset.sum_congr rfl fun cl _ => Finset.sum_congr rfl fun s _ => by
    rw [slotLoad_filter_and_eq])

private theorem facBktOverflow_bot_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn : Fin U → ℕ) (cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (hinj_uSlot : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ S, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (12 * mConc c n_max * cubbySize n_max) H)
    [inst : DecidablePred (fun t2 : Bot₂ => ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      (∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0) ≤ (slabScale n_max) ^ 10)] :
    (dens ({t2 : Bot₂ | ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      (∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0) ≤ (slabScale n_max) ^ 10} : Finset Bot₂) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hF_le_n : SuccinctWhp.numBucketsWhp n_max ≤ n_max :=
    (Nat.le_mul_of_pos_right _ (pow_pos (slabScale_pos n_max) 12)).trans
      (numFac_mul_scale_pow12_le hth)
  have hsub : (@Finset.filter Bot₂ _ inst Finset.univ) ⊆
      (Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max))).biUnion (fun f =>
        {t2 : Bot₂ | (slabScale n_max) ^ 10 <
          ∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
            let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
              (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) =
                s.val}
            if bktCapKick n_max < ms then ms else 0}) := by
    intro t2 ht2
    obtain ⟨f, hf⟩ := Classical.not_forall.mp (Finset.mem_filter.mp ht2).2
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hf⟩⟩
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans ?_
  calc (((Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max))).biUnion _).dens : ℝ)
      ≤ ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), _ :=
        ((NNRat.cast_le (K := ℝ)).2 Finset.dens_biUnion_le).trans_eq (NNRat.cast_sum _ _)
    _ ≤ ∑ _f : Fin (SuccinctWhp.numBucketsWhp n_max), (2 * ((1 : ℝ) / 2) ^ mConc c n_max) :=
        Finset.sum_le_sum fun f _ =>
          facBktOverflow_per_fac_dens_le hth S facFn cLocalFn hcub_le inPreFn hdisj_cub
            hinj_uSlot W₂ hmem_W₂ H hh_ind f
    _ = (SuccinctWhp.numBucketsWhp n_max : ℝ) * (2 * ((1 : ℝ) / 2) ^ mConc c n_max) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n_max : ℝ) * (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5))) :=
        mul_le_mul (by exact_mod_cast hF_le_n) (two_mul_half_pow_mConc_le hth)
          (by positivity) (Nat.cast_nonneg _)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [pow_succ (n_max : ℝ) (SuccinctWhp.cEff c + 4), mul_one_div,
          div_eq_div_iff (by positivity) (by positivity)]
        ring

/-! ## Section 7: Conditioned `Seed 2` pipeline and main concentration theorems -/

/-- `Seed 2` XOR-masked `cubbySize n_max`-bit hash evaluation. -/
@[expose] def maskSaltedSeed2 {c U n_max : ℕ} (s2 : SingleKickSeed c U n_max)
    (x : Fin (2 ^ SuccinctWhp.w0Whp U)) : Fin (cubbySize n_max) :=
  ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s2
      (⟨0, Nat.two_pow_pos _⟩, x)).val &&& (cubbySize n_max - 1),
    Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)⟩

/-- Bit-masking `Fin (2 ^ b)` to `sOut ≤ b` low bits preserves `k`-wise independence. -/
theorem isKWiseIndependentHash_mask_le {ι X : Type*} [Fintype ι]
    {b sOut k : ℕ} (hle : sOut ≤ b) {H : ι → X → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash k H) :
    IsKWiseIndependentHash k (fun t x =>
      (⟨(H t x).val &&& (2 ^ sOut - 1),
        Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos sOut) Nat.one_pos)⟩ :
        Fin (2 ^ sOut))) := by
  convert hh.mod_two_pow hle using 1
  funext t x
  exact Fin.ext (Nat.and_two_pow_sub_one_eq_mod (H t x).val sOut)

/-- Conditioned `(Seed 0, Seed 1) → Seed 2` two-stage wrapper reducing `KickSeedPrefix`
concentration to bottom-table density. -/
theorem toOuterMeasure_seed2_of_bot_dens_le {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (hk : kDeg ≤ kIndepKick n_max)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (P01 : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Prop)
    (hZ : ∀ s0 s1, P01 s0 s1 → #(ZOf s0 s1) ≤ 8 * n_max)
    (Bad2 : ∀ (s0 s1 : SingleKickSeed c U n_max),
      ({x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (fun u =>
        (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) → Prop)
    (hbot : ∀ (s0 s1 : SingleKickSeed c U n_max), P01 s0 s1 →
      ∀ {Bot₂ : Type} [Fintype Bot₂]
        (H : Bot₂ → {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (fun u =>
          (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
            Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)),
        IsKWiseIndependentHash kDeg H →
        ∀ [DecidablePred (fun t2 : Bot₂ => Bad2 s0 s1 (H t2))],
          (dens ({t2 : Bot₂ | Bad2 s0 s1 (H t2)} : Finset Bot₂) : ℝ) ≤
            1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | P01 (θ 0) (θ 1) ∧ Bad2 (θ 0) (θ 1) (fun z => maskSaltedSeed2 (θ 2) z.val)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have h640 := bCharWhp_ge_mul_ell hth
  have hsix_le_b : cubbyExp n_max ≤ SuccinctWhp.bCharWhp n_max := by
    unfold cubbyExp
    omega
  have hcov_in : min (SuccinctWhp.w0Whp U) (redBitsKick c n_max) ≤
      cTabKick c * SuccinctWhp.bCharWhp n_max :=
    (min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)
  rw [show (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
        {θ | P01 (θ 0) (θ 1) ∧ Bad2 (θ 0) (θ 1) (fun z => maskSaltedSeed2 (θ 2) z.val)} =
      (PMF.uniformOfFintype
        ((SingleKickSeed c U n_max × SingleKickSeed c U n_max) ×
          SingleKickSeed c U n_max)).toOuterMeasure
        {q | P01 q.1.1 q.1.2 ∧ Bad2 q.1.1 q.1.2 (fun z => maskSaltedSeed2 q.2 z.val)} by
    rw [← map_triple_uniformOfFintype_kickSeedPrefix c U n_max, PMF.toOuterMeasure_map_apply]
    rfl]
  rw [← PMF.uniformOfFintype_prod]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ⟨s0, s1⟩ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hp01 : P01 s0 s1
  · have hsub : (Prod.mk (s0, s1) ⁻¹' {q : (SingleKickSeed c U n_max × SingleKickSeed c U n_max) ×
        SingleKickSeed c U n_max | P01 q.1.1 q.1.2 ∧
          Bad2 q.1.1 q.1.2 (fun z => maskSaltedSeed2 q.2 z.val)}) ⊆
        {s2 | Bad2 s0 s1 (fun z => maskSaltedSeed2 s2 z.val)} := fun _ hb => hb.2
    refine (MeasureTheory.measure_mono hsub).trans ?_
    let toW₂ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
      ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩
    let W₂ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := (ZOf s0 s1).image toW₂
    have hW₂_card : #W₂ ≤ 8 * n_max := Finset.card_image_le.trans (hZ s0 s1 hp01)
    refine toOuterMeasure_seed_bad_of_goodTop_le W₂ _
      (toOuterMeasure_not_goodTop_single_le hth W₂ hW₂_card) fun α t1 hp _ => ?_
    have hsalted := BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
      (M_out := SuccinctWhp.bCharWhp n_max) (s_max := 2 ^ SuccinctWhp.bCharWhp n_max) le_rfl
      hcov_in ⟨hp.1, hp.2.mono hk⟩
    have hh_raw : IsKWiseIndependentHash kDeg
        (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max)) (z : W₂) =>
          BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max)
            (α, (t1, t2)) (⟨0, Nat.two_pow_pos _⟩, z.val)) :=
      hsalted.comp (e := fun z : W₂ => (⟨0, Nat.two_pow_pos _⟩, z)) (fun _ _ h => (Prod.mk.inj h).2)
    exact hbot s0 s1 hp01 (fun t2 z => maskSaltedSeed2 (α, (t1, t2)) z.val)
      (isKWiseIndependentHash_mask_le hsix_le_b hh_raw)
  · simp [Set.preimage, hp01]

/-- Limb-count admissibility `5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max` above `kickThreshold c`. -/
theorem bkt_hs5 {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max := by
  have hm := log_ge_of_kickThreshold hth
  have hb4 : 4 ≤ SuccinctWhp.bCharWhp n_max := by
    unfold SuccinctWhp.bCharWhp
    omega
  exact (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos hb4)

private theorem kIndep_mul_le {c n_max k : ℕ} (hth : kickThreshold c ≤ n_max) (hk : k ≤ 20) :
    k * mConc c n_max * cubbySize n_max ≤ kIndepKick n_max := by
  rw [cubbySize_eq_slabScale_pow]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)).trans (mConc_mul_le_kIndepKick hth)

/-- Derives global `#Z ≤ M * n_max` from per-cubby load bound `≤ M * cubbySize n_max`. -/
theorem card_le_mul_nMax_of_cubbyLoad_le {c U n_max M : ℕ}
    (hth : kickThreshold c ≤ n_max) (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (Z : Finset (Fin U))
    (hcub : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤
        M * cubbySize n_max) :
    #Z ≤ M * n_max := by
  let θ : KickSeedPrefix c U n_max 32 := fun i => if i = 1 then s1 else s0
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  calc #Z
      = ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), facLoad c U n_max θ Z f :=
        (sum_facLoad c U n_max θ Z).symm
    _ = ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          ∑ cl : Fin (cubbiesPerFac n_max), cubbyLoad c U n_max θ Z f cl :=
        Finset.sum_congr rfl fun f _ => (sum_cubbyLoad hcf_pos θ Z f).symm
    _ ≤ ∑ _f : Fin (SuccinctWhp.numBucketsWhp n_max),
          ∑ _cl : Fin (cubbiesPerFac n_max), (M * cubbySize n_max) := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ => ?_
        rw [cubbyLoad_eq_fac0_cLoc01 hth hs5 θ Z f cl]
        exact hcub f cl
    _ = M * (SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ M * n_max := Nat.mul_le_mul_left M (numFac_mul_cubbies_mul_cubbySize_le n_max)

private theorem keyBits_lt_log_of_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) :
    keyBits U < Nat.log 2 n_max := by
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hell := sixtyFive_le_logLogFactor hth
  unfold SuccinctWhp.bWhp cubbyExp at hkey
  omega

private theorem sum_sPrefLoad {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U)) :
    ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
      ∑ r : Fin (cubbySize n_max), sPrefLoad c U n_max θ Z f cl r = #Z := by
  let keyFn (u : Fin U) :
      (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ×
        Fin (cubbySize n_max) :=
    let hv := valid_encodeKey hth θ u
    ((⟨_, hv.1⟩, ⟨_, hv.2.1⟩), ⟨_, hv.2.2.2.1⟩)
  have heq : (∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
      ∑ r : Fin (cubbySize n_max), sPrefLoad c U n_max θ Z f cl r) =
      ∑ x ∈ Finset.univ, #{u ∈ Z | keyFn u = x} := by
    unfold sPrefLoad
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun x _ => congrArg Finset.card ?_
    ext u
    simp only [keyFn, Finset.mem_filter, Prod.ext_iff, Fin.ext_iff, eq_comm, and_assoc]
  rw [heq]
  exact (Finset.card_eq_sum_card_fiberwise (f := keyFn) (s := Z) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

/-- In the tiny-universe edge case `keyBits U < bWhp + cubbyExp + 2`, `sPrefLoad ≤ 2`. -/
theorem sPrefLoad_le_two_of_lt_keyBits {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) :
    sPrefLoad c U n_max θ S f cl r ≤ 2 := by
  have hlt_log := keyBits_lt_log_of_lt hth hkey
  have hquot0 : ∀ u : Fin U, (encodeKey c U n_max θ u).quot = 0 := by
    intro u
    have hq := (valid_encodeKey hth θ u).2.2.2.2
    have hfb : fullQuotBits U n_max = 0 := by
      unfold fullQuotBits bucketIndexBits
      omega
    rw [hfb, pow_zero] at hq
    omega
  let g (u : Fin U) : Fin 2 := ⟨(encodeKey c U n_max θ u).bWrap, (valid_encodeKey hth θ u).2.2.1⟩
  refine (Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) fun u₁ hu₁ u₂ hu₂ h =>
    ?_).trans_eq (Fintype.card_fin 2)
  obtain ⟨_, hf₁, hcl₁, hr₁⟩ := Finset.mem_filter.mp hu₁
  obtain ⟨_, hf₂, hcl₂, hr₂⟩ := Finset.mem_filter.mp hu₂
  refine encodeKey_injective c U n_max θ ?_
  have hbw : (encodeKey c U n_max θ u₁).bWrap = (encodeKey c U n_max θ u₂).bWrap :=
    congrArg Fin.val h
  have hq : (encodeKey c U n_max θ u₁).quot = (encodeKey c U n_max θ u₂).quot := by
    rw [hquot0 u₁, hquot0 u₂]
  cases h1 : encodeKey c U n_max θ u₁
  cases h2 : encodeKey c U n_max θ u₂
  simp only [h1, h2] at hf₁ hf₂ hcl₁ hcl₂ hr₁ hr₂ hbw hq
  congr
  · exact hf₁.trans hf₂.symm
  · exact hcl₁.trans hcl₂.symm
  · exact hr₁.trans hr₂.symm

private theorem bktCubeSum_le_of_lt_keyBits {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U)) :
    bktCubeSum c U n_max θ Z ≤ 256 * n_max := by
  have hlt_log := keyBits_lt_log_of_lt hth hkey
  have hZ_le_n : #Z ≤ n_max := by
    have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
    calc #Z ≤ Fintype.card (Fin U) := Finset.card_le_univ Z
      _ = U := Fintype.card_fin U
      _ ≤ 2 ^ keyBits U := Nat.le_pow_clog Nat.one_lt_two U
      _ ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos hlt_log.le
      _ ≤ n_max := Nat.pow_log_le_self 2 hn0
  have hcell_le (m : ℕ) (hm : m ≤ 2) : (if 2 ≤ m then bktTableCells m else 0) ≤ 16 * m := by
    rcases Nat.lt_or_eq_of_le hm with hm2 | rfl
    · simp [show ¬ (2 ≤ m) by omega]
    · decide
  calc bktCubeSum c U n_max θ Z
      ≤ ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
          ∑ r : Fin (cubbySize n_max), 16 * sPrefLoad c U n_max θ Z f cl r :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ =>
          Finset.sum_le_sum fun r _ =>
            hcell_le _ (sPrefLoad_le_two_of_lt_keyBits hth hkey θ Z f cl r)
    _ = 16 * ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
          ∑ r : Fin (cubbySize n_max), sPrefLoad c U n_max θ Z f cl r := by
        simp only [← Finset.mul_sum]
    _ = 16 * #Z := by rw [sum_sPrefLoad hth θ Z]
    _ ≤ 256 * n_max := by omega

private theorem facBktOverflowCount_eq_zero_of_lt_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    facBktOverflowCount c U n_max θ S f = 0 := by
  unfold facBktOverflowCount
  refine Finset.sum_eq_zero fun cl _ => Finset.sum_eq_zero fun r _ => ?_
  have hle := sPrefLoad_le_two_of_lt_keyBits hth hkey θ S f cl r
  have hcap : 4 ≤ bktCapKick n_max := by
    unfold bktCapKick
    omega
  split_ifs <;> omega

private theorem toOuterMeasure_bktCubeSum_gt_le_of_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ |
        let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hs5 := bkt_hs5 hth
  let P01 (s0 s1 : SingleKickSeed c U n_max) : Prop :=
    ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ ZOf s0 s1 | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤
        cubbySize n_max
  let Bad2 (s0 s1 : SingleKickSeed c U n_max)
      (h : {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (fun u =>
        (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) : Prop :=
    256 * n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
        ∑ s : Fin (cubbySize n_max),
          let ms := #{u ∈ (ZOf s0 s1).attach | facOfSeed0 hs5 s0 u.val = f.val ∧
            cLoc01Seed hs5 s0 s1 u.val = cl.val ∧
            (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
              inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
              Finset.mem_image_of_mem _ u.property⟩).val) = s.val}
          if 2 ≤ ms then bktTableCells ms else 0
  have hset :
      ({θ : KickSeedPrefix c U n_max 32 | let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} : Set _) =
      {θ | P01 (θ 0) (θ 1) ∧ Bad2 (θ 0) (θ 1) (fun z => maskSaltedSeed2 (θ 2) z.val)} := by
    ext θ
    have hcube : bktCubeSum c U n_max θ (ZOf (θ 0) (θ 1)) =
        ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
          ∑ s : Fin (cubbySize n_max),
            let ms := #{u ∈ (ZOf (θ 0) (θ 1)).attach | facOfSeed0 hs5 (θ 0) u.val = f.val ∧
              cLoc01Seed hs5 (θ 0) (θ 1) u.val = cl.val ∧
              (uSlotOf n_max u.val ^^^ (maskSaltedSeed2 (θ 2)
                ⟨inPre01Seed hs5 (θ 0) (θ 1) u.val,
                  inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u.val⟩).val) = s.val}
            if 2 ≤ ms then bktTableCells ms else 0 := by
      unfold bktCubeSum
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun cl _ => ?_
      rw [← Equiv.sum_comp
        (intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)))]
      exact Finset.sum_congr rfl fun s _ => by
        rw [sPrefLoad_intraNREquiv_eq hth hkey hs5 θ (ZOf (θ 0) (θ 1)) f cl s]
        rfl
    simp only [Set.mem_ofPred_eq, P01, Bad2, hcube]
    refine and_congr_left fun _ => forall₂_congr fun f cl => ?_
    rw [cubbyLoad_eq_fac0_cLoc01 hth hs5 θ (ZOf (θ 0) (θ 1)) f cl]
  rw [hset]
  refine toOuterMeasure_seed2_of_bot_dens_le hth hkey hs5 (kIndep_mul_le hth (by decide : 2 ≤ 20))
    ZOf P01 (fun s0 s1 hcub => (card_le_mul_nMax_of_cubbyLoad_le hth hs5 s0 s1 (ZOf s0 s1)
      fun f cl => (hcub f cl).trans_eq (one_mul _).symm).trans (by omega))
    Bad2 fun s0 s1 hcub _ _ H hh _ => ?_
  obtain ⟨hdisj, hinj⟩ := inPre01Seed_disj_and_inj hth hkey hs5 s0 s1
  exact bktCubeSum_bot_dens_le hth (ZOf s0 s1) (facOfSeed0 hs5 s0) (cLoc01Seed hs5 s0 s1) hcub
    (fun u => ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩)
    (fun u₁ _ u₂ _ hd => hdisj u₁ u₂ hd) (fun u₁ _ u₂ _ => hinj u₁ u₂) _
    (fun u hu => Finset.mem_image_of_mem _ hu) H hh

/-- **High-probability `sPref`-bucket table space (`Seed 2` conditioned on `Seeds 0, 1`)**: for any
`(Seed 0, Seed 1)`-determined `ZOf s0 s1 : Finset (Fin U)`, when every cubby has load at most
`cubbySize n_max`, `bktCubeSum c U n_max θ (ZOf (θ 0) (θ 1)) ≤ 256 * n_max` holds outside
probability `1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))`. -/
theorem toOuterMeasure_bktCubeSum_gt_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ |
        let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · exact toOuterMeasure_bktCubeSum_gt_le_of_keyBits hth hkey ZOf
  · have hlt : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 := not_le.mp hkey
    have hempty : {θ : KickSeedPrefix c U n_max 32 |
        let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      exact bktCubeSum_le_of_lt_keyBits hth hlt θ _
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

private theorem toOuterMeasure_facBktOverflow_gt_le_of_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (S : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
        ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hs5 := bkt_hs5 hth
  let P01 (s0 s1 : SingleKickSeed c U n_max) : Prop :=
    ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤ 6 * cubbySize n_max
  let Bad2 (s0 s1 : SingleKickSeed c U n_max)
      (h : {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ S.image (fun u =>
        (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) : Prop :=
    ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      (∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facOfSeed0 hs5 s0 u.val = f.val ∧
          cLoc01Seed hs5 s0 s1 u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
            inPre01Seed_lt hth hkey hs5 s0 s1 u.val⟩,
            Finset.mem_image_of_mem _ u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0) ≤ (slabScale n_max) ^ 10
  have hset :
      ({θ : KickSeedPrefix c U n_max 32 |
        (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
          ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
            facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} : Set _) =
      {θ | P01 (θ 0) (θ 1) ∧ Bad2 (θ 0) (θ 1) (fun z => maskSaltedSeed2 (θ 2) z.val)} := by
    ext θ
    have hovf (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : facBktOverflowCount c U n_max θ S f =
        ∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
          let ms := #{u ∈ S.attach | facOfSeed0 hs5 (θ 0) u.val = f.val ∧
            cLoc01Seed hs5 (θ 0) (θ 1) u.val = cl.val ∧
            (uSlotOf n_max u.val ^^^ (maskSaltedSeed2 (θ 2)
              ⟨inPre01Seed hs5 (θ 0) (θ 1) u.val,
                inPre01Seed_lt hth hkey hs5 (θ 0) (θ 1) u.val⟩).val) = s.val}
          if bktCapKick n_max < ms then ms else 0 := by
      unfold facBktOverflowCount
      refine Finset.sum_congr rfl fun cl _ => ?_
      rw [← Equiv.sum_comp
        (intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)))]
      exact Finset.sum_congr rfl fun s _ => by
        rw [sPrefLoad_intraNREquiv_eq hth hkey hs5 θ S f cl s]
        rfl
    simp only [Set.mem_ofPred_eq, P01, Bad2, hovf]
    refine and_congr_left fun _ => forall₂_congr fun f cl => ?_
    rw [cubbyLoad_eq_fac0_cLoc01 hth hs5 θ S f cl]
  rw [hset]
  refine toOuterMeasure_seed2_of_bot_dens_le hth hkey hs5 (kIndep_mul_le hth (by decide : 12 ≤ 20))
    (fun _ _ => S) P01 (fun s0 s1 hcub =>
      (card_le_mul_nMax_of_cubbyLoad_le hth hs5 s0 s1 S hcub).trans (by omega))
    Bad2 fun s0 s1 hcub _ _ H hh _ => ?_
  obtain ⟨hdisj, hinj⟩ := inPre01Seed_disj_and_inj hth hkey hs5 s0 s1
  exact facBktOverflow_bot_dens_le hth S (facOfSeed0 hs5 s0) (cLoc01Seed hs5 s0 s1) hcub
    (fun u => ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey hs5 s0 s1 u⟩)
    (fun u₁ _ u₂ _ hd => hdisj u₁ u₂ hd) (fun u₁ _ u₂ _ => hinj u₁ u₂) _
    (fun u hu => Finset.mem_image_of_mem _ hu) H hh

/-- **High-probability per-facility bucket-overflow bound (`Seed 2` conditioned on `Seeds 0, 1`)**:
for any `S : Finset (Fin U)`, when every cubby has load at most `6 * cubbySize n_max`, every
facility has `facBktOverflowCount ≤ (slabScale n_max) ^ 10` outside probability
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))`. -/
theorem toOuterMeasure_facBktOverflow_gt_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
        ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · exact toOuterMeasure_facBktOverflow_gt_le_of_keyBits hth hkey S
  · have hlt : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 := not_le.mp hkey
    have hempty : {θ : KickSeedPrefix c U n_max 32 |
        (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
          ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
            facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ f
      rw [facBktOverflowCount_eq_zero_of_lt_keyBits hth hlt θ S f]
      exact Nat.zero_le _
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
