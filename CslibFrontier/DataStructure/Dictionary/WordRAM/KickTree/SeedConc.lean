/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Finset.Density
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seed-Prefix Facility and Cubby Load Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). This module establishes the high-probability facility
load concentration (`FacConc`, `toOuterMeasure_not_facConc_le`), high-probability joint failure
bound on `FacConc ∧ ¬ CubbyConc` (`CubbyConc`, `toOuterMeasure_facConc_and_not_cubbyConc_le`),
and deterministic 3-case cubby-level Zone-2 spillover conservation
(`sum_cubbySpillover_le_zone2Slots`) over uniformly sampled 32-seed prefixes
`KickSeedPrefix c U n_max 32` for the large-capacity quotiented `k`-kick tree supporting
Section 5.1 (printed p. 27 / PDF p. 28) of [BenderFarachColtonKuszmaulKuszmaulLiu2022]
(`arXiv:2111.00602v2`) over Thorup's double tabulation ([Thorup2013]).

The concrete `KickSeedPrefix` facility/cubby load-concentration bounds and deterministic 3-case
cubby-level Zone-2 spillover accounting in this file are **original** formalization adaptations for
seeded Word-RAM execution toward #5186 rather than verbatim transcriptions of standalone paper
lemmas.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.deltaFac`, `deltaCub`, `zone2Slots`,
  `capBackFac`, `kIndepKick`, `mConc`: per-facility and per-cubby concentration margins, Zone-2
  overflow slot budget, per-facility spillover cap, seed independence degree, and moment exponent.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.facLoad`, `cubbyLoad`, `FacConc`, `CubbyConc`:
  per-facility and per-cubby key counts under `encodeKey` and their concentration predicates.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sum_cubbySpillover_le_zone2Slots`: deterministic
  3-case cubby-level spillover conservation bounding total Zone-2 overflow by `zone2Slots n_max`
  and per-facility spillover by `capBackFac n_max + deltaFac n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_not_facConc_le`,
  `toOuterMeasure_facConc_and_not_cubbyConc_le`, `cubbyLoad_le_three_of_conc`,
  `toOuterMeasure_cubbyLoad_gt_six_le`: inverse-polynomial upper bounds
  `≤ 1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` on `¬ FacConc` (`Seed 0`) and
  `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`), plus the `≤ 6 * cubbySize n_max` cubby-load
  concentration bound for `#Z_pot ≤ 2 * n_max`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.one_le_mConc`, `le_slabScale_of_kickThreshold`,
  `mConc_scaled_le_slabScale_sq`, `mConc_mul_scale_pow_le_kIndepKick`, `mConc_mul_le_kIndepKick`,
  `two_mul_half_pow_mConc_le`, `redBitsKick_le_cTab_mul_bChar`: positivity of `mConc` and
  large-regime scale, moment-budget, tail, and input-width bounds reused by downstream concentration
  modules.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.facOfSeed0`, `facOfSeed0_lt`,
  `encodeKey_fac_eq_facOfSeed0`: single-seed (`Seed 0`) facility coordinate map, range bound, and
  `encodeKey` projection identity reused by downstream `Seed 2` bucket-concentration modules.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sum_facLoad`, `sum_cubbyLoad`: exact partition
  sum identities connecting `facLoad` and `cubbyLoad` to `sum_cubbySpillover_le_zone2Slots`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_seed_bad_of_goodTop_le`,
  `toOuterMeasure_not_goodTop_single_le`: two-stage double-tabulation union bound and single-seed
  `GoodTop` failure bound `≤ 1 / (256 * n_max ^ (SuccinctWhp.cEff c + 4))`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.1, printed p. 27 / PDF p. 28).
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

/-! ## Section 1: Concentration margins, scale separation, and moment budget -/

/-- Per-facility load concentration margin
`n_max / (SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2))`. -/
@[expose] def deltaFac (n_max : ℕ) : ℕ :=
  n_max / (SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2))

/-- Per-cubby load concentration margin `(slabScale n_max) ^ 4 / 64`. -/
@[expose] def deltaCub (n_max : ℕ) : ℕ :=
  (slabScale n_max) ^ 4 / 64

/-- Total Zone-2 shared backyard overflow slots
`n_max - SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max`. -/
@[expose] def zone2Slots (n_max : ℕ) : ℕ :=
  n_max - SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max

/-- Per-facility Zone-2 spillover budget `8 * deltaFac n_max + cubbySize n_max` before cubby-level
margin slack. -/
@[expose] def capBackFac (n_max : ℕ) : ℕ :=
  8 * deltaFac n_max + cubbySize n_max

/-- Required `k`-wise independence degree `(slabScale n_max) ^ 28` for large-regime
double-tabulation seeds. -/
@[expose] def kIndepKick (n_max : ℕ) : ℕ :=
  (slabScale n_max) ^ 28

/-- Moment exponent `(SuccinctWhp.cEff c + 6) * (⌊log₂ n_max⌋ + 1)` for `2m`-th moment
concentration. -/
@[expose] def mConc (c n_max : ℕ) : ℕ :=
  (SuccinctWhp.cEff c + 6) * (Nat.log 2 n_max + 1)

/-- Positivity `1 ≤ mConc c n_max`. -/
theorem one_le_mConc (c n_max : ℕ) : 1 ≤ mConc c n_max := by
  unfold mConc
  have hc : 1 ≤ SuccinctWhp.cEff c := SuccinctWhp.one_le_cEff c
  exact Nat.mul_pos (by omega) (Nat.succ_pos _)

/-- Above `kickThreshold c`, `64000000000000000000 ≤ slabScale n_max`. -/
theorem le_slabScale_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    64000000000000000000 ≤ slabScale n_max :=
  (log_ge_big_of_kickThreshold hth).trans (SuccinctWhp.log_le_scaleWhp n_max)

private theorem deltaFac_bounds {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (slabScale n_max) ^ 10 / 8 ≤ deltaFac n_max ∧
      deltaFac n_max < 2 * (slabScale n_max) ^ 10 + 1 := by
  have hFL12 := numFac_mul_scale_pow12_le hth
  have hn_le := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
  set F := SuccinctWhp.numBucketsWhp n_max
  set L := slabScale n_max
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hL_pos : 0 < L := slabScale_pos n_max
  refine ⟨?_, ?_⟩
  · unfold deltaFac
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hrem := Nat.div_add_mod (L ^ 10) 8
    calc L ^ 10 / 8 * (F * (8 * L ^ 2)) = F * L ^ 2 * (8 * (L ^ 10 / 8)) := by ring
      _ ≤ F * L ^ 2 * L ^ 10 := Nat.mul_le_mul_left _ (by omega)
      _ = F * L ^ 12 := by ring
      _ ≤ n_max := hFL12
  · unfold deltaFac
    have hmul : n_max < (2 * L ^ 10 + 1) * (F * (8 * L ^ 2)) := by
      have hpos : 0 < F * (8 * L ^ 2) := by positivity
      have h1 : 2 * F * L ^ 12 < (2 * L ^ 10 + 1) * (F * (8 * L ^ 2)) := by nlinarith
      omega
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hmul

private theorem cEff_mul_le_slabScale {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    512000000 * (SuccinctWhp.cEff c + 6) ≤ slabScale n_max := by
  have hC1 : 448 ≤ cTabKick c + 4 := by
    unfold cTabKick SuccinctWhp.cTabWhp SuccinctWhp.cEff
    omega
  have hQ : 32 * (SuccinctWhp.cEff c + 6) ≤ qTabKick c := by
    unfold qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff
    omega
  set M := 16 * (cTabKick c + 4) ^ 2 * qTabKick c
  have hM_ge : 512000000 * (SuccinctWhp.cEff c + 6) ≤ 16 * M :=
    calc 512000000 * (SuccinctWhp.cEff c + 6)
        ≤ 16 * (16 * 448 ^ 2 * (32 * (SuccinctWhp.cEff c + 6))) := by omega
      _ ≤ 16 * M := Nat.mul_le_mul_left 16
            (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hC1 2)) hQ)
  have hM_sq : 16 * M ≤ bMinKick c := by
    have h16 : 16 ≤ M := by
      dsimp only [M]
      nlinarith
    have hsq : 16 * M ≤ M ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right M h16
    have hle_b : M ^ 2 ≤ bMinKick c := by
      rw [bMinKick_eq]
      calc M ^ 2 ≤ (640 + M) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_left M 640) 2
        _ ≤ 64 * (640 + M) ^ 2 + 16 * (640 + M) := by omega
    exact hsq.trans hle_b
  exact (hM_ge.trans hM_sq).trans
    ((Nat.le_log_of_pow_le Nat.one_lt_two hth).trans (SuccinctWhp.log_le_scaleWhp n_max))

/-- Above `kickThreshold c`, any `k ≤ 256000000` satisfies
`k * mConc c n_max ≤ (slabScale n_max) ^ 2`. -/
theorem mConc_scaled_le_slabScale_sq {c n_max k : ℕ} (hth : kickThreshold c ≤ n_max)
    (hk : k ≤ 256000000) :
    k * mConc c n_max ≤ (slabScale n_max) ^ 2 := by
  have hcEff := cEff_mul_le_slabScale hth
  have hm_le := SuccinctWhp.log_le_scaleWhp n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  set L := slabScale n_max
  have h1 : k * mConc c n_max ≤ 256000000 * mConc c n_max := Nat.mul_le_mul_right _ hk
  have h2 : 256000000 * mConc c n_max ≤ L ^ 2 := by
    unfold mConc
    calc 256000000 * ((SuccinctWhp.cEff c + 6) * (Nat.log 2 n_max + 1))
        ≤ 256000000 * ((SuccinctWhp.cEff c + 6) * (2 * L)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (512000000 * (SuccinctWhp.cEff c + 6)) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hcEff
      _ = L ^ 2 := (sq L).symm
  exact h1.trans h2

/-- Above `kickThreshold c`, `2 * mConc c n_max * (a * (slabScale n_max) ^ p) ≤ kIndepKick n_max`
whenever `2 * a ≤ 256000000` and `p + 2 ≤ 28`. -/
theorem mConc_mul_scale_pow_le_kIndepKick {c n_max a p : ℕ} (hth : kickThreshold c ≤ n_max)
    (ha : 2 * a ≤ 256000000) (hp : p + 2 ≤ 28) :
    2 * mConc c n_max * (a * (slabScale n_max) ^ p) ≤ kIndepKick n_max := by
  have hm := mConc_scaled_le_slabScale_sq hth ha
  calc 2 * mConc c n_max * (a * (slabScale n_max) ^ p)
      = (2 * a * mConc c n_max) * (slabScale n_max) ^ p := by ring
    _ ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ p := Nat.mul_le_mul_right _ hm
    _ = (slabScale n_max) ^ (p + 2) := by rw [← Nat.pow_add, Nat.add_comm]
    _ ≤ (slabScale n_max) ^ 28 :=
        Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.zero_lt_two (two_le_slabScale n_max)) hp
    _ = kIndepKick n_max := rfl

private theorem mul_512_pow_le_two_pow {n_max k m : ℕ}
    (hexp : 9 + k * (Nat.log 2 n_max + 1) ≤ m) :
    512 * n_max ^ k ≤ 2 ^ m := by
  have hn_lt : n_max ≤ 2 ^ (Nat.log 2 n_max + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le
  calc 512 * n_max ^ k
      ≤ 2 ^ 9 * (2 ^ (Nat.log 2 n_max + 1)) ^ k :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hn_lt _)
    _ = 2 ^ (9 + k * (Nat.log 2 n_max + 1)) := by
        rw [← Nat.pow_mul, Nat.mul_comm (Nat.log 2 n_max + 1), ← Nat.pow_add]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hexp

/-- Independence budget bound `20 * mConc c n_max * (slabScale n_max) ^ 6 ≤ kIndepKick n_max`. -/
theorem mConc_mul_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    20 * mConc c n_max * (slabScale n_max) ^ 6 ≤ kIndepKick n_max :=
  (mConc_mul_scale_pow_le_kIndepKick hth (a := 10) (p := 6) (by decide) (by decide)).trans_eq'
    (by ring)

/-- Tail bound `2 * (1 / 2) ^ mConc c n_max ≤ 1 / (256 * n_max ^ (SuccinctWhp.cEff c + 5))`. -/
theorem two_mul_half_pow_mConc_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * ((1 : ℝ) / 2) ^ mConc c n_max ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) := by
  have hm := log_ge_of_kickThreshold hth
  have hexp : 9 + (SuccinctWhp.cEff c + 5) * (Nat.log 2 n_max + 1) ≤ mConc c n_max := by
    unfold mConc
    nlinarith
  have hpow_nat : 512 * n_max ^ (SuccinctWhp.cEff c + 5) ≤ 2 ^ mConc c n_max :=
    mul_512_pow_le_two_pow hexp
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hden_pos : (0 : ℝ) < 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5) := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ mConc c n_max := by positivity
  have hreal : 2 * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) ≤ (2 : ℝ) ^ mConc c n_max := by
    have heq : (2 : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) =
        ((512 * n_max ^ (SuccinctWhp.cEff c + 5) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact_mod_cast hpow_nat
  calc 2 * ((1 : ℝ) / 2) ^ mConc c n_max
      = 2 / (2 : ℝ) ^ mConc c n_max := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) := by
        rw [div_le_div_iff₀ hpow_pos hden_pos, one_mul]
        exact hreal

/-! ## Section 2: Facility and cubby loads and deterministic 3-case spillover conservation -/

/-- Facility load count of `S` at facility `f` under `encodeKey`. -/
@[expose] def facLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : ℕ :=
  #{u ∈ S | (encodeKey c U n_max θ u).fac = f.val}

/-- Cubby load count of `S` at `(f, cl)` under `encodeKey`. -/
@[expose] def cubbyLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) : ℕ :=
  #{u ∈ S | (encodeKey c U n_max θ u).fac = f.val ∧ (encodeKey c U n_max θ u).cLocal = cl.val}

/-- Per-facility load concentration event: every facility load lies within `deltaFac n_max + 1`
of `n / SuccinctWhp.numBucketsWhp n_max`. -/
@[expose] def FacConc (n_max n : ℕ) (load : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ) : Prop :=
  ∀ f, load f ≤ n / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 ∧
    n / SuccinctWhp.numBucketsWhp n_max ≤ load f + deltaFac n_max + 1

/-- Per-cubby load concentration event: every cubby load at facility `f` lies within
`deltaCub n_max + 1` of `loadF f / cubbiesPerFac n_max`. -/
@[expose] def CubbyConc (n_max : ℕ) (loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ)
    (loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ) : Prop :=
  ∀ f cl, loadC f cl ≤ loadF f / cubbiesPerFac n_max + deltaCub n_max + 1 ∧
    loadF f / cubbiesPerFac n_max ≤ loadC f cl + deltaCub n_max + 1

private theorem sum_card_fiber_eq {α β : Type*} [DecidableEq β]
    (S : Finset α) (toW : α → β) (W : Finset β) (hW : ∀ u ∈ S, toW u ∈ W) :
    ∑ z : W, #(S.filter fun u => toW u = z.val) = #S := by
  rw [Finset.sum_coe_sort W (fun z => #(S.filter fun u => toW u = z))]
  exact (Finset.card_eq_sum_card_fiberwise (f := toW) (s := S) (t := W)
    fun u hu => Finset.mem_coe.mpr (hW u hu)).symm

private theorem sum_card_fiber_filter_eq {α β : Type*} [DecidableEq β]
    (S : Finset α) (toW : α → β) (W : Finset β) (hW : ∀ u ∈ S, toW u ∈ W)
    (hit : α → Prop) [DecidablePred hit] :
    ∑ z : W, #((S.filter fun u => toW u = z.val).filter hit) = #(S.filter hit) := by
  have hcongr (z : W) :
      (S.filter fun u => toW u = z.val).filter hit =
        (S.filter hit).filter fun u => toW u = z.val := by
    ext u
    simp only [Finset.mem_filter]
    exact and_right_comm
  simp_rw [hcongr]
  exact sum_card_fiber_eq (S.filter hit) toW W (fun u hu => hW u (Finset.mem_filter.mp hu).1)

private theorem sum_fiber_hit_card_eq {α β γ : Type*} [DecidableEq β]
    (S : Finset α) (toW : α → β) (W : Finset β) (hW : ∀ u ∈ S, toW u ∈ W)
    (hVal : β → γ) (hit : α → γ → Prop) [∀ y, DecidablePred (fun u => hit u y)]
    [DecidablePred (fun u => hit u (hVal (toW u)))] :
    ∑ z : W, (#((S.filter fun u => toW u = z.val).filter fun u => hit u (hVal z.val)) : ℝ) =
      (#(S.filter fun u => hit u (hVal (toW u))) : ℝ) := by
  have hterm (z : W) :
      #((S.filter fun u => toW u = z.val).filter fun u => hit u (hVal z.val)) =
        #((S.filter fun u => toW u = z.val).filter fun u => hit u (hVal (toW u))) :=
    congrArg Finset.card (Finset.filter_congr fun u hu => by rw [(Finset.mem_filter.mp hu).2])
  rw [← Nat.cast_sum]
  simp_rw [hterm]
  exact congrArg (Nat.cast : ℕ → ℝ) (sum_card_fiber_filter_eq S toW W hW _)

/-- Facility loads partition `S`: `∑ f, facLoad c U n_max θ S f = #S` for every `c, U, n_max, θ`.
-/
theorem sum_facLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) :
    ∑ f, facLoad c U n_max θ S f = #S := by
  have hfac_lt (u : Fin U) : (encodeKey c U n_max θ u).fac < SuccinctWhp.numBucketsWhp n_max :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (evalFacSeed_lt c U n_max θ _)
  let toF (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ u).fac, hfac_lt u⟩
  have heq : (∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), facLoad c U n_max θ S f) =
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), #{u ∈ S | toF u = f} :=
    Finset.sum_congr rfl fun f _ => congrArg Finset.card
      (Finset.filter_congr fun u _ => (Fin.ext_iff (a := toF u) (b := f)).symm)
  rw [heq]
  exact (Finset.card_eq_sum_card_fiberwise (f := toF) (s := S) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

/-- Cubby loads partition each facility whenever `0 < cubbiesPerFac n_max`:
`∑ cl, cubbyLoad c U n_max θ S f cl = facLoad c U n_max θ S f`. -/
theorem sum_cubbyLoad {c U n_max : ℕ} (hcf : 0 < cubbiesPerFac n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    ∑ cl, cubbyLoad c U n_max θ S f cl = facLoad c U n_max θ S f := by
  have hcl_lt (u : Fin U) : (encodeKey c U n_max θ u).cLocal < cubbiesPerFac n_max := by
    unfold encodeKey
    dsimp only
    rw [max_eq_right hcf]
    exact Nat.mod_lt _ hcf
  let Sf := S.filter fun u => (encodeKey c U n_max θ u).fac = f.val
  let toCl (u : Fin U) : Fin (cubbiesPerFac n_max) :=
    ⟨(encodeKey c U n_max θ u).cLocal, hcl_lt u⟩
  have heq : (∑ cl : Fin (cubbiesPerFac n_max), cubbyLoad c U n_max θ S f cl) =
      ∑ cl : Fin (cubbiesPerFac n_max), #{u ∈ Sf | toCl u = cl} := by
    refine Finset.sum_congr rfl fun cl _ => congrArg Finset.card ?_
    ext u
    simp only [Sf, toCl, Finset.mem_filter, Fin.ext_iff, and_assoc]
  rw [heq]
  exact (Finset.card_eq_sum_card_fiberwise (f := toCl) (s := Sf) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

private theorem cubbiesPerFac_mul_deltaCub_le_deltaFac {c n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) :
    cubbiesPerFac n_max * (deltaCub n_max + 1) + 4 ≤ deltaFac n_max := by
  have hcf_ub : cubbiesPerFac n_max < 2 * (slabScale n_max) ^ 6 := by
    have h := cubbiesPerFac_lt n_max
    rw [Nat.pow_succ, Nat.mul_comm, ← cubbySize, cubbySize_eq_slabScale_pow] at h
    exact h
  have hδ_ge := (deltaFac_bounds hth).1
  set L := slabScale n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ (by omega)
  have hdiv64 : 64 * (L ^ 4 / 64) ≤ L ^ 4 := Nat.mul_div_le (L ^ 4) 64
  have hL4 : 1024 ≤ L ^ 4 :=
    (by omega : 1024 ≤ L).trans (Nat.le_self_pow (by decide : 4 ≠ 0) L)
  have hroom : 16 * (L ^ 4 / 64) + 48 ≤ L ^ 4 := by omega
  have h1 : cubbiesPerFac n_max * (deltaCub n_max + 1) + 4 ≤
      (2 * L ^ 6) * (L ^ 4 / 64 + 1) + 4 :=
    Nat.add_le_add_right (Nat.mul_le_mul hcf_ub.le le_rfl) 4
  have h2 : (2 * L ^ 6) * (L ^ 4 / 64 + 1) + 4 ≤ L ^ 10 / 8 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc ((2 * L ^ 6) * (L ^ 4 / 64 + 1) + 4) * 8
        = L ^ 6 * (16 * (L ^ 4 / 64) + 16) + 32 * 1 := by ring
      _ ≤ L ^ 6 * (16 * (L ^ 4 / 64) + 16) + 32 * L ^ 6 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 32 hL6) _
      _ = L ^ 6 * (16 * (L ^ 4 / 64) + 48) := by ring
      _ ≤ L ^ 6 * L ^ 4 := Nat.mul_le_mul_left _ hroom
      _ = L ^ 10 := by ring
  exact (h1.trans h2).trans hδ_ge

private theorem four_mul_fac_deltaFac_le (n_max : ℕ) :
    SuccinctWhp.numBucketsWhp n_max * (cubbiesPerFac n_max * cubbySize n_max) +
      4 * (SuccinctWhp.numBucketsWhp n_max * deltaFac n_max) ≤ n_max := by
  set F := SuccinctWhp.numBucketsWhp n_max
  set L := slabScale n_max
  set δ := deltaFac n_max
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hCfK_le : cubbiesPerFac n_max * cubbySize n_max ≤ n_max / F - 4 * δ :=
    Nat.div_mul_le_self _ _
  have h1 : F * (8 * L ^ 2) * δ ≤ n_max := Nat.mul_div_le n_max (F * (8 * L ^ 2))
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ (slabScale_pos n_max)
  have h4δ_le : 4 * δ ≤ n_max / F := (Nat.le_div_iff_mul_le hF_pos).mpr (by nlinarith)
  have hmul_le : F * (4 * δ) ≤ F * (n_max / F) := Nat.mul_le_mul_left F h4δ_le
  have hmul1 : F * (cubbiesPerFac n_max * cubbySize n_max) ≤ F * (n_max / F) - F * (4 * δ) := by
    rw [← Nat.mul_sub]
    exact Nat.mul_le_mul_left F hCfK_le
  have hFdiv : F * (n_max / F) ≤ n_max := Nat.mul_div_le n_max F
  have heq4 : F * (4 * δ) = 4 * (F * δ) := by ring
  omega

private theorem facSpillover_le_capBackFac {n_max n : ℕ} (hδ : 1 ≤ deltaFac n_max)
    (hn : n ≤ n_max) {loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ}
    (hfac : FacConc n_max n loadF) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    loadF f - cubbiesPerFac n_max * cubbySize n_max ≤ capBackFac n_max := by
  have hK_pos : 0 < cubbySize n_max := Nat.two_pow_pos _
  have hCfK_lo : n_max / SuccinctWhp.numBucketsWhp n_max ≤
      cubbiesPerFac n_max * cubbySize n_max + 4 * deltaFac n_max + cubbySize n_max := by
    unfold cubbiesPerFac
    dsimp only
    change n_max / SuccinctWhp.numBucketsWhp n_max ≤
      (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) / cubbySize n_max *
        cubbySize n_max + 4 * deltaFac n_max + cubbySize n_max
    have hmod := Nat.div_add_mod
      (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) (cubbySize n_max)
    have hlt := Nat.mod_lt
      (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) hK_pos
    have hcomm : cubbySize n_max *
        ((n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) / cubbySize n_max) =
        (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) / cubbySize n_max *
          cubbySize n_max := Nat.mul_comm _ _
    have hsub : n_max / SuccinctWhp.numBucketsWhp n_max ≤
        (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) + 4 * deltaFac n_max :=
      le_tsub_add
    omega
  have hhi := (hfac f).1
  have hdiv_le : n / SuccinctWhp.numBucketsWhp n_max ≤ n_max / SuccinctWhp.numBucketsWhp n_max :=
    Nat.div_le_div_right hn
  unfold capBackFac
  omega

private theorem sum_cubbySpillover_fac_le {n_max : ℕ} (hcf_pos : 0 < cubbiesPerFac n_max)
    {loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ}
    {loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ}
    (hcub : CubbyConc n_max loadF loadC) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    (∑ cl, (loadC f cl - cubbySize n_max)) ≤
      (loadF f - cubbiesPerFac n_max * cubbySize n_max) +
        cubbiesPerFac n_max * (deltaCub n_max + 1) := by
  by_cases hle : loadF f ≤ cubbiesPerFac n_max * cubbySize n_max
  · have hdiv_le : loadF f / cubbiesPerFac n_max ≤ cubbySize n_max :=
      (Nat.div_le_div_right hle).trans_eq (Nat.mul_div_cancel_left (cubbySize n_max) hcf_pos)
    calc ∑ cl : Fin (cubbiesPerFac n_max), (loadC f cl - cubbySize n_max)
        ≤ ∑ _cl : Fin (cubbiesPerFac n_max), (deltaCub n_max + 1) :=
          Finset.sum_le_sum fun cl _ => by
            have hc1 := (hcub f cl).1
            omega
      _ = cubbiesPerFac n_max * (deltaCub n_max + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ (loadF f - cubbiesPerFac n_max * cubbySize n_max) +
            cubbiesPerFac n_max * (deltaCub n_max + 1) := Nat.le_add_left _ _
  · have hgt : cubbiesPerFac n_max * cubbySize n_max < loadF f := not_le.mp hle
    have hdiv_eq : loadF f / cubbiesPerFac n_max =
        (loadF f - cubbiesPerFac n_max * cubbySize n_max) / cubbiesPerFac n_max +
          cubbySize n_max := by
      have hsplit : loadF f =
          (loadF f - cubbiesPerFac n_max * cubbySize n_max) +
            cubbySize n_max * cubbiesPerFac n_max := by
        rw [Nat.mul_comm (cubbySize n_max) (cubbiesPerFac n_max)]
        omega
      conv_lhs => rw [hsplit]
      exact Nat.add_mul_div_right _ _ hcf_pos
    calc ∑ cl : Fin (cubbiesPerFac n_max), (loadC f cl - cubbySize n_max)
        ≤ ∑ _cl : Fin (cubbiesPerFac n_max),
            ((loadF f - cubbiesPerFac n_max * cubbySize n_max) / cubbiesPerFac n_max +
              (deltaCub n_max + 1)) :=
          Finset.sum_le_sum fun cl _ => by
            have hc1 := (hcub f cl).1
            exact Nat.sub_le_iff_le_add.mpr (by linarith [hc1, hdiv_eq])
      _ = cubbiesPerFac n_max *
            ((loadF f - cubbiesPerFac n_max * cubbySize n_max) / cubbiesPerFac n_max) +
            cubbiesPerFac n_max * (deltaCub n_max + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_add]
      _ ≤ (loadF f - cubbiesPerFac n_max * cubbySize n_max) +
            cubbiesPerFac n_max * (deltaCub n_max + 1) := by
          refine Nat.add_le_add_right ?_ _
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self _ _

/-- **3-case cubby-level spillover conservation**: for `kickThreshold c ≤ n_max`, `n ≤ n_max`,
facility loads summing to `n` (`∑ f, loadF f = n`), and cubby loads partitioning each facility
(`∀ f, ∑ cl, loadC f cl = loadF f`), whenever `FacConc n_max n loadF` and
`CubbyConc n_max loadF loadC` hold, total cubby-full spillover across all Zone-1 cubbies is at
most `zone2Slots n_max`, and every facility's cubby-full spillover is at most
`capBackFac n_max + deltaFac n_max`. -/
theorem sum_cubbySpillover_le_zone2Slots {c n_max n : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n ≤ n_max)
    (loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ)
    (loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ)
    (hsumF : ∑ f, loadF f = n)
    (hsumC : ∀ f, ∑ cl, loadC f cl = loadF f)
    (hfac : FacConc n_max n loadF)
    (hcub : CubbyConc n_max loadF loadC) :
    (∑ f, ∑ cl, (loadC f cl - cubbySize n_max)) ≤ zone2Slots n_max ∧
      ∀ f, (∑ cl, (loadC f cl - cubbySize n_max)) ≤ capBackFac n_max + deltaFac n_max := by
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  have hCf_half := cubbiesPerFac_mul_deltaCub_le_deltaFac hth
  have h4Fδ := four_mul_fac_deltaFac_le n_max
  have hstep := sum_cubbySpillover_fac_le hcf_pos hcub
  refine ⟨?_, fun f => (hstep f).trans
    (Nat.add_le_add (facSpillover_le_capBackFac (by omega) hn hfac f) (by omega))⟩
  have hz2_eq : zone2Slots n_max =
      n_max - SuccinctWhp.numBucketsWhp n_max * (cubbiesPerFac n_max * cubbySize n_max) := by
    unfold zone2Slots
    ring_nf
  rw [hz2_eq]
  by_cases hcase3 : cubbiesPerFac n_max * cubbySize n_max + 2 * deltaFac n_max ≤
      n / SuccinctWhp.numBucketsWhp n_max
  · have hgeF (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
        cubbiesPerFac n_max * (cubbySize n_max + deltaCub n_max + 1) ≤ loadF f := by
      have hloF := (hfac f).2
      calc cubbiesPerFac n_max * (cubbySize n_max + deltaCub n_max + 1)
          = cubbiesPerFac n_max * cubbySize n_max +
              cubbiesPerFac n_max * (deltaCub n_max + 1) := by ring
        _ ≤ cubbiesPerFac n_max * cubbySize n_max + (deltaFac n_max - 1) := by omega
        _ ≤ loadF f := by omega
    have hall_ge (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
        cubbySize n_max ≤ loadC f cl := by
      have hdiv_ge : cubbySize n_max + deltaCub n_max + 1 ≤ loadF f / cubbiesPerFac n_max :=
        (Nat.le_div_iff_mul_le hcf_pos).mpr (by
          rw [Nat.mul_comm]
          exact hgeF f)
      have hloC := (hcub f cl).2
      omega
    have hper_eq (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
        ∑ cl, (loadC f cl - cubbySize n_max) =
          loadF f - cubbiesPerFac n_max * cubbySize n_max := by
      rw [Finset.sum_tsub_distrib Finset.univ fun cl _ => hall_ge f cl, hsumC f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hper_le (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
        cubbiesPerFac n_max * cubbySize n_max ≤ loadF f :=
      (Nat.mul_le_mul_left _ (by omega)).trans (hgeF f)
    simp_rw [hper_eq]
    rw [Finset.sum_tsub_distrib Finset.univ fun f _ => hper_le f, hsumF,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.sub_le_sub_right hn _
  · have hmid : ∀ f, ∑ cl, (loadC f cl - cubbySize n_max) ≤ 4 * deltaFac n_max := fun f => by
      have hhiF := (hfac f).1
      have hsub_le := Nat.sub_le_sub_right hhiF (cubbiesPerFac n_max * cubbySize n_max)
      have hsf := hstep f
      omega
    calc ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl, (loadC f cl - cubbySize n_max)
        ≤ ∑ _f : Fin (SuccinctWhp.numBucketsWhp n_max), 4 * deltaFac n_max :=
          Finset.sum_le_sum fun f _ => hmid f
      _ = 4 * (SuccinctWhp.numBucketsWhp n_max * deltaFac n_max) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ n_max - SuccinctWhp.numBucketsWhp n_max * (cubbiesPerFac n_max * cubbySize n_max) := by
          omega

/-! ## Section 3: Seed-prefix projections and two-stage `GoodTop` union bound -/

private theorem map_pair_uniformOfFintype_kickSeedPrefix (c U n_max k : ℕ)
    {idx₁ idx₂ : Fin k} (hne : idx₁ ≠ idx₂) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max k)).map (fun θ => (θ idx₁, θ idx₂)) =
      PMF.uniformOfFintype (SingleKickSeed c U n_max × SingleKickSeed c U n_max) := by
  let emb : Bool ↪ Fin k :=
    ⟨fun b => if b then idx₂ else idx₁, by
      rintro (_ | _) (_ | _) h
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl⟩
  let e : (Bool → SingleKickSeed c U n_max) ≃
      SingleKickSeed c U n_max × SingleKickSeed c U n_max :=
    Equiv.boolArrowEquivProd (SingleKickSeed c U n_max)
  have hcomp : (fun θ : KickSeedPrefix c U n_max k => (θ idx₁, θ idx₂)) =
      e ∘ (fun θ b => θ (emb b)) := rfl
  rw [hcomp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
    PMF.uniformOfFintype_map_equiv e]

private theorem one_div_two_mul_add_self (x : ℝ≥0∞) :
    1 / (2 * x) + 1 / (2 * x) = 1 / x := by
  rw [one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← add_mul, ← one_div, ENNReal.add_halves 1, one_mul, ← one_div]

/-- Two-stage double-tabulation union bound combining `GoodTop` failure with a bottom-table
density bound. -/
theorem toOuterMeasure_seed_bad_of_goodTop_le {c n_max w₀ R c_tab d b : ℕ}
    (W : Finset (Fin (2 ^ w₀)))
    (Bad : BitPackedDoubleTabulation.Seed w₀ c_tab d b b → Prop)
    (hm : (PMF.uniformOfFintype (BitPackedDoubleTabulation.Seed w₀ c_tab d b b)).toOuterMeasure
      {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max)
        W s.alpha s.top} ≤
      1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞))
    (hbot : ∀ (α : Fin (2 ^ (w₀ - 1))) (t1 : DoubleTabTopSeed (c_tab + 1) d b),
      BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max) W α t1 →
      ∀ [DecidablePred (fun t2 : DoubleTabBotSeed d b b => Bad (α, (t1, t2)))],
        (dens ({t2 : DoubleTabBotSeed d b b | Bad (α, (t1, t2))} : Finset _) : ℝ) ≤
          1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (BitPackedDoubleTabulation.Seed w₀ c_tab d b b)).toOuterMeasure
      {s | Bad s} ≤ 1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  rcases Nat.eq_zero_or_pos n_max with rfl | hn_pos
  · have hne : SuccinctWhp.cEff c + 3 ≠ 0 := by omega
    rw [Nat.cast_zero, zero_pow hne, mul_zero, ENNReal.div_zero (by norm_num)]
    exact le_top
  let e := (Equiv.prodAssoc (Fin (2 ^ (w₀ - 1)))
    (DoubleTabTopSeed (c_tab + 1) d b) (DoubleTabBotSeed d b b)).symm
  let Good (p : Fin (2 ^ (w₀ - 1)) × DoubleTabTopSeed (c_tab + 1) d b) : Prop :=
    BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max) W p.1 p.2
  have htop : (PMF.uniformOfFintype _).toOuterMeasure {p | ¬ Good p} ≤
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
    rw [← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (fun p => ¬ Good p)]
    have hset : {z : BitPackedDoubleTabulation.Seed w₀ c_tab d b b | ¬ Good (e z).1} =
        {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max)
          W s.alpha s.top} := by
      ext ⟨_, _, _⟩
      rfl
    rw [hset]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hm
  have hbot_enn : ∀ p, Good p →
      (PMF.uniformOfFintype (DoubleTabBotSeed d b b)).toOuterMeasure
        {t2 | Bad (e.symm (p, t2))} ≤
        1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
    rintro ⟨α, t1⟩ hp
    have hle := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_dens_le
      {t2 : DoubleTabBotSeed d b b | Bad (α, (t1, t2))}
      ({t2 : DoubleTabBotSeed d b b | Bad (α, (t1, t2))} : Finset _)
      (fun _ ht => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
      (hbot α t1 hp)
    refine hle.trans_eq ?_
    have hpos : (0 : ℝ) < 256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4) := by positivity
    rw [one_div, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (Nat.cast_nonneg n_max),
      ENNReal.ofReal_natCast, one_div]
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le e Good Bad htop
    hbot_enn).trans ?_
  rw [show (256 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) =
      2 * (128 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) by ring,
    one_div_two_mul_add_self]
  have hn1 : (1 : ℝ≥0∞) ≤ n_max := by exact_mod_cast hn_pos
  have hden : 64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) ≤
      128 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) := by
    have hpow : (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) ≤
        (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) := by
      rw [show SuccinctWhp.cEff c + 4 = (SuccinctWhp.cEff c + 3) + 1 by omega, pow_succ]
      exact le_mul_of_one_le_right zero_le hn1
    calc 64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)
        ≤ 128 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) := by
          gcongr
          norm_num
      _ ≤ 128 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) := by gcongr
  exact ENNReal.div_le_div_left hden 1

/-- Above `kickThreshold c`, the stage-1 reduced width `redBitsKick c n_max` fits inside
`cTabKick c * SuccinctWhp.bCharWhp n_max`. -/
theorem redBitsKick_le_cTab_mul_bChar {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    redBitsKick c n_max ≤ cTabKick c * SuccinctWhp.bCharWhp n_max := by
  have hm := log_ge_of_kickThreshold hth
  have hbm := le_bMinKick c
  have hn4 : 4 ≤ n_max :=
    (by decide : 4 ≤ 2 ^ 2).trans ((Nat.pow_le_pow_right two_pos (by omega)).trans hth)
  have hlt : max n_max 4 ≤ 2 ^ (8 * SuccinctWhp.bCharWhp n_max) := by
    rw [max_eq_left hn4]
    have h1 : n_max < 2 ^ (Nat.log 2 n_max + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n_max
    have h2 : Nat.log 2 n_max + 1 ≤ 8 * SuccinctWhp.bCharWhp n_max := by
      unfold SuccinctWhp.bCharWhp
      omega
    exact h1.le.trans (Nat.pow_le_pow_right two_pos h2)
  have hcl : Nat.clog 2 (max n_max 4) ≤ 8 * SuccinctWhp.bCharWhp n_max :=
    Nat.clog_le_of_le_pow hlt
  calc redBitsKick c n_max
      = (8 * (max c 1 + 6) + 6) * Nat.clog 2 (max n_max 4) := rfl
    _ ≤ (8 * (max c 1 + 6) + 6) * (8 * SuccinctWhp.bCharWhp n_max) := Nat.mul_le_mul_left _ hcl
    _ = cTabKick c * SuccinctWhp.bCharWhp n_max := by
        unfold cTabKick SuccinctWhp.cTabWhp SuccinctWhp.cEff
        have hmax : max (8 * (max c 1 + 6) + 1) 1 = 8 * (max c 1 + 6) + 1 := by omega
        rw [hmax]
        ring

private theorem two_mul_doubleTabCodeBound_c1_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c) (kIndepKick n_max) ≤
      2 ^ SuccinctWhp.bCharWhp n_max := by
  have hmono : doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c) (kIndepKick n_max) ≤
      doubleTabCodeBound (cTabKick c + 4) (2 * qTabKick c * (cTabKick c + 4)) (qTabKick c)
        (kIndepKick n_max) := by
    unfold doubleTabCodeBound
    have hk_pos : 0 < kIndepKick n_max := pow_pos (slabScale_pos n_max) 28
    have h1 : (cTabKick c + 1) * kIndepKick n_max ≤ (cTabKick c + 4) * kIndepKick n_max :=
      Nat.mul_le_mul_right _ (by omega)
    have hpos : 1 ≤ (cTabKick c + 4) * kIndepKick n_max := Nat.mul_pos (by omega) hk_pos
    have h2 : ((cTabKick c + 1) * kIndepKick n_max) ^ (2 * (cTabKick c + 1)) ≤
        ((cTabKick c + 4) * kIndepKick n_max) ^ (2 * (cTabKick c + 4)) :=
      (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hpos (by omega))
    have hd : dTabKick c ≤ 2 * qTabKick c * (cTabKick c + 4) := by
      unfold dTabKick
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (Nat.mul_le_mul h2 hd) _)
  exact (Nat.mul_le_mul_left 2 hmono).trans (two_mul_doubleTabCodeBound_kick_le hth)

private theorem goodTop_stage1_term_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    ((#W * (#W - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ redBitsKick c n_max ≤
      1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  have hbm := le_bMinKick c
  have hn_ge29 : 2 ^ 9 ≤ n_max :=
    (Nat.pow_le_pow_right two_pos (by omega : 9 ≤ bMinKick c)).trans hth
  have hn4 : 4 ≤ n_max := (by decide : 4 ≤ 2 ^ 9).trans hn_ge29
  have hW2 : #W * (#W - 1) ≤ 64 * n_max ^ 2 := by
    calc #W * (#W - 1) ≤ #W * #W := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ (8 * n_max) * (8 * n_max) := Nat.mul_le_mul hW hW
      _ = 64 * n_max ^ 2 := by ring
  have hn_le_2cl : n_max ≤ 2 ^ Nat.clog 2 (max n_max 4) := by
    rw [max_eq_left hn4]
    exact Nat.le_pow_clog Nat.one_lt_two n_max
  have hnat : (#W * (#W - 1)) * (512 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤
      2 ^ redBitsKick c n_max := by
    have hpow_R : 64 * n_max ^ 2 * (512 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤
        2 ^ redBitsKick c n_max := by
      calc 64 * n_max ^ 2 * (512 * n_max ^ (SuccinctWhp.cEff c + 4))
          = 32768 * n_max ^ (SuccinctWhp.cEff c + 6) := by ring
        _ ≤ n_max ^ 2 * n_max ^ (SuccinctWhp.cEff c + 6) :=
            Nat.mul_le_mul_right _
              ((by decide : 32768 ≤ (2 ^ 9) ^ 2).trans (Nat.pow_le_pow_left hn_ge29 2))
        _ = n_max ^ (SuccinctWhp.cEff c + 8) := by
            rw [← Nat.pow_add]
            ring_nf
        _ ≤ n_max ^ (8 * (max c 1 + 6) + 6) :=
            Nat.pow_le_pow_right (by omega) (by
              unfold SuccinctWhp.cEff
              omega)
        _ ≤ (2 ^ Nat.clog 2 (max n_max 4)) ^ (8 * (max c 1 + 6) + 6) :=
            Nat.pow_le_pow_left hn_le_2cl _
        _ = 2 ^ redBitsKick c n_max := by
            unfold redBitsKick
            rw [← Nat.pow_mul, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ hW2).trans hpow_R
  have hn_pos : 0 < n_max := by omega
  have hcast :
      ((#W * (#W - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ redBitsKick c n_max ≤
        1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) ↔
      ((#W * (#W - 1) : ℕ) : ℝ≥0∞) / ((2 ^ redBitsKick c n_max : ℕ) : ℝ≥0∞) ≤
        ((1 : ℕ) : ℝ≥0∞) / ((512 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hcast, ENNReal.natCast_div_le_natCast_div_iff (by positivity) (by positivity)]
  simpa only [one_mul] using hnat

private theorem goodTop_stage2_term_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (2 * (doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c)
        (kIndepKick n_max) : ℝ≥0∞) ^ 2) /
      ((2 : ℝ≥0∞) ^ ((qTabKick c - 1) * SuccinctWhp.bCharWhp n_max)) ^ 2 ≤
      1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  have hm := log_ge_of_kickThreshold hth
  have hcode_c1 := two_mul_doubleTabCodeBound_c1_le hth
  have hq2 : 2 ≤ qTabKick c := by
    unfold qTabKick SuccinctWhp.qTabWhp
    omega
  set C_bd := doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c) (kIndepKick n_max)
  set b := SuccinctWhp.bCharWhp n_max
  have h2C_sq : 2 * C_bd ^ 2 ≤ (2 ^ b) ^ 2 := by
    calc 2 * C_bd ^ 2 ≤ (2 * C_bd) ^ 2 := by
          ring_nf
          omega
      _ ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left hcode_c1 2
  have hexp_b : 9 + (SuccinctWhp.cEff c + 4) * (Nat.log 2 n_max + 1) ≤
      2 * ((qTabKick c - 2) * b) := by
    have hq_sub : qTabKick c - 2 = 4 * (8 * (SuccinctWhp.cEff c + 6) + 6) := by
      unfold qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff
      omega
    rw [hq_sub]
    have h4b : Nat.log 2 n_max ≤ 4 * b + 3 := by
      dsimp only [b, SuccinctWhp.bCharWhp]
      omega
    have hb_big : 1000 ≤ b := by
      dsimp only [b, SuccinctWhp.bCharWhp]
      omega
    have h2 : (SuccinctWhp.cEff c + 4) * (Nat.log 2 n_max + 1) ≤
        (SuccinctWhp.cEff c + 4) * (5 * b) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hnat : (2 * C_bd ^ 2) * (512 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤
      (2 ^ ((qTabKick c - 1) * b)) ^ 2 := by
    have h512 : 512 * n_max ^ (SuccinctWhp.cEff c + 4) ≤ 2 ^ (2 * ((qTabKick c - 2) * b)) :=
      mul_512_pow_le_two_pow hexp_b
    calc (2 * C_bd ^ 2) * (512 * n_max ^ (SuccinctWhp.cEff c + 4))
        ≤ (2 ^ b) ^ 2 * 2 ^ (2 * ((qTabKick c - 2) * b)) := Nat.mul_le_mul h2C_sq h512
      _ = (2 ^ ((qTabKick c - 1) * b)) ^ 2 := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1
          have hq1_eq : qTabKick c - 1 = 1 + (qTabKick c - 2) := by omega
          rw [hq1_eq]
          ring
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hcast :
      (2 * (C_bd : ℝ≥0∞) ^ 2) / ((2 : ℝ≥0∞) ^ ((qTabKick c - 1) * b)) ^ 2 ≤
        1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) ↔
      ((2 * C_bd ^ 2 : ℕ) : ℝ≥0∞) / (((2 ^ ((qTabKick c - 1) * b)) ^ 2 : ℕ) : ℝ≥0∞) ≤
        ((1 : ℕ) : ℝ≥0∞) / ((512 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hcast, ENNReal.natCast_div_le_natCast_div_iff (by positivity) (by positivity)]
  simpa only [one_mul] using hnat

/-- Single-seed `GoodTop` failure bound on any subset `W` of size `≤ 8 * n_max`. -/
theorem toOuterMeasure_not_goodTop_single_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) W s.alpha s.top} ≤
      1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
  have hq2 : 2 ≤ qTabKick c := by
    unfold qTabKick SuccinctWhp.qTabWhp
    omega
  have hbound_qb : 2 * doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c)
      (kIndepKick n_max) ≤ 2 ^ ((qTabKick c - 1) * SuccinctWhp.bCharWhp n_max) :=
    (two_mul_doubleTabCodeBound_c1_le hth).trans
      (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by omega : 0 < qTabKick c - 1)))
  refine (BitPackedDoubleTabulation.toOuterMeasure_not_goodTop_le
    (M_out := SuccinctWhp.bCharWhp n_max) (SuccinctWhp.w0Whp_pos U) le_rfl (by omega)
    rfl hbound_qb W).trans ?_
  calc _ ≤ 1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) +
          1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) :=
          add_le_add (goodTop_stage1_term_le hth W hW) (goodTop_stage2_term_le hth)
    _ = 1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
          rw [show (512 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) =
              2 * (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) by ring,
            one_div_two_mul_add_self]
          push_cast
          rfl

/-! ## Section 4: Shared moment-concentration helpers -/

private theorem nat_div_bounds_of_real_abs_lt {load total D δ : ℕ} (hD : 0 < D)
    {mean a scale err : ℝ} (hs : 0 < scale)
    (hlo : ((total : ℝ) / (D : ℝ) - err) / scale ≤ mean)
    (hhi : mean ≤ ((total : ℝ) / (D : ℝ) + err) / scale)
    (habs : |(load : ℝ) / scale - mean| < a)
    (hmargin : scale * a + err ≤ (δ : ℝ) + 1) :
    load ≤ total / D + δ + 1 ∧ total / D ≤ load + δ + 1 := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hdiv_lo : ((total / D : ℕ) : ℝ) ≤ (total : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hD_pos]
    exact_mod_cast Nat.div_mul_le_self total D
  have hdiv_hi : (total : ℝ) / (D : ℝ) < ((total / D : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hD_pos]
    have hrem := Nat.div_add_mod total D
    have hlt := Nat.mod_lt total hD
    have hc : D * (total / D) = total / D * D := Nat.mul_comm _ _
    have hnat : total < (total / D + 1) * D := by
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast hnat
  have ⟨hneg, hpos⟩ := abs_lt.mp habs
  have hupper_s : (load : ℝ) < (total : ℝ) / (D : ℝ) + err + scale * a := by
    have h1 : (load : ℝ) / scale < ((total : ℝ) / (D : ℝ) + err + scale * a) / scale := by
      have : ((total : ℝ) / (D : ℝ) + err + scale * a) / scale =
          ((total : ℝ) / (D : ℝ) + err) / scale + a := by field_simp [hs.ne']
      linarith
    exact (div_lt_div_iff_of_pos_right hs).mp h1
  have hlower_s : (total : ℝ) / (D : ℝ) - err - scale * a < (load : ℝ) := by
    have h1 : ((total : ℝ) / (D : ℝ) - err - scale * a) / scale < (load : ℝ) / scale := by
      have : ((total : ℝ) / (D : ℝ) - err - scale * a) / scale =
          ((total : ℝ) / (D : ℝ) - err) / scale - a := by field_simp [hs.ne']
      linarith
    exact (div_lt_div_iff_of_pos_right hs).mp h1
  have hhi_nat : load ≤ total / D + δ + 1 := by
    have hr : (load : ℝ) < ((total / D + δ + 2 : ℕ) : ℝ) := by cast_linarith
    have hlt := Nat.cast_lt.mp hr
    omega
  have hlo_nat : total / D ≤ load + δ + 1 := by
    have hr : ((total / D : ℕ) : ℝ) < ((load + δ + 1 : ℕ) : ℝ) := by cast_linarith
    exact (Nat.cast_lt.mp hr).le
  exact ⟨hhi_nat, hlo_nat⟩

private theorem dens_not_forall_le_inv {c n_max : ℕ} {Bot ι : Type*}
    [Fintype Bot] [Fintype ι]
    (hth : kickThreshold c ≤ n_max) (hcard : Fintype.card ι ≤ n_max)
    (P : Bot → ι → Prop) [∀ t, DecidablePred (P t)]
    [DecidablePred (fun t : Bot => ¬ ∀ i : ι, P t i)]
    (hper : ∀ i : ι, (dens ({t : Bot | ¬ P t i} : Finset Bot) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ mConc c n_max) :
    (dens ({t : Bot | ¬ ∀ i : ι, P t i} : Finset Bot) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hbi_sub : ({t : Bot | ¬ ∀ i : ι, P t i} : Finset Bot) ⊆
      (Finset.univ : Finset ι).biUnion (fun i => ({t : Bot | ¬ P t i} : Finset Bot)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨i, hi⟩ := Classical.not_forall.mp ht.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, hi⟩⟩
  calc (dens ({t : Bot | ¬ ∀ i : ι, P t i} : Finset Bot) : ℝ)
      ≤ (((Finset.univ : Finset ι).biUnion (fun i => ({t : Bot | ¬ P t i} : Finset Bot))).dens :
          ℝ) := by
          exact_mod_cast Finset.dens_le_dens hbi_sub
    _ ≤ ∑ i : ι, (dens ({t : Bot | ¬ P t i} : Finset Bot) : ℝ) :=
          ((NNRat.cast_le (K := ℝ)).2 Finset.dens_biUnion_le).trans_eq (NNRat.cast_sum _ _)
    _ ≤ ∑ _i : ι, (2 * ((1 : ℝ) / 2) ^ mConc c n_max) := Finset.sum_le_sum fun i _ => hper i
    _ = (Fintype.card ι : ℝ) * (2 * ((1 : ℝ) / 2) ^ mConc c n_max) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (n_max : ℝ) * (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5))) :=
          mul_le_mul (by exact_mod_cast hcard) (two_mul_half_pow_mConc_le hth)
            (by positivity) (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
          have hn_ne : (n_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          rw [show SuccinctWhp.cEff c + 5 = (SuccinctWhp.cEff c + 4) + 1 by omega, pow_succ]
          field_simp [hn_ne]

/-! ## Section 5: Facility load concentration (`Seed 0`) -/

private theorem facFiber_hit_card_le_one {U n_max w₀ : ℕ} (S : Finset (Fin U))
    (toW₀ : Fin U → Fin (2 ^ w₀)) (htoW₀ : ∀ u, (toW₀ u).val = u.val >>> SuccinctWhp.bWhp n_max)
    (W₀ : Finset (Fin (2 ^ w₀))) (f : Fin (SuccinctWhp.numBucketsWhp n_max))
    (z : W₀) (y : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    #((S.filter fun u => toW₀ u = z.val).filter fun u =>
      ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val) ≤ 1 := by
  refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
  rw [Finset.mem_filter, Finset.mem_filter] at hu₁ hu₂
  have hfb (u : Fin U)
      (hx : ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val) :
      feistelBucket (SuccinctWhp.bWhp n_max) (fun _ => y.val) u.val = f.val := by
    unfold feistelBucket keyLow
    dsimp only
    rw [Nat.mod_eq_of_lt (show y.val < 2 ^ SuccinctWhp.bWhp n_max from y.isLt),
      Nat.xor_comm, ← Nat.and_two_pow_sub_one_eq_mod]
    exact hx
  have hq (u : Fin U) (hz : toW₀ u = z.val) :
      keyQuotient (SuccinctWhp.bWhp n_max) u.val = z.val.val := by
    unfold keyQuotient
    rw [← Nat.shiftRight_eq_div_pow]
    exact (htoW₀ u).symm.trans (congrArg Fin.val hz)
  exact Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq
    ((hfb u₁ hu₁.2).trans (hfb u₂ hu₂.2).symm) ((hq u₁ hu₁.1.2).trans (hq u₂ hu₂.1.2).symm))

private theorem facConc_moment_params {c n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    {sCard : ℕ} (hsCard : sCard ≤ n_max) :
    0 < (deltaFac n_max : ℝ) ∧
    (deltaFac n_max : ℝ) ≤ 2 * (slabScale n_max : ℝ) ^ 12 ∧
    (sCard : ℝ) / (SuccinctWhp.numBucketsWhp n_max : ℝ) ≤ 2 * (slabScale n_max : ℝ) ^ 12 ∧
    6 * (mConc c n_max : ℝ) * (2 * (slabScale n_max : ℝ) ^ 12) ≤ (deltaFac n_max : ℝ) ^ 2 := by
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hδ_ge := (deltaFac_bounds hth).1
  have hn_le := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  set L := slabScale n_max
  set δ := deltaFac n_max
  have hδ_pos : 0 < δ := by
    have h8 : 8 ≤ L ^ 10 :=
      (by omega : 8 ≤ L).trans (Nat.le_self_pow (by decide) L)
    omega
  have hδ_ub : δ ≤ 2 * L ^ 12 := by
    have hdiv : deltaFac n_max ≤ n_max / SuccinctWhp.numBucketsWhp n_max :=
      Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (by positivity)) hF_pos
    have hdiv2 : n_max / SuccinctWhp.numBucketsWhp n_max ≤ 2 * L ^ 12 :=
      Nat.div_le_of_le_mul (by linarith)
    omega
  have hm_L2 : 12 * mConc c n_max ≤ L ^ 2 := mConc_scaled_le_slabScale_sq hth (by decide)
  have hL9_δ : L ^ 9 ≤ δ := by
    have h8 : L ^ 9 * 8 ≤ L ^ 10 :=
      (Nat.mul_le_mul_left _ (by omega : 8 ≤ L)).trans_eq (by ring)
    exact ((Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr h8).trans hδ_ge
  have hnat6 : 12 * mConc c n_max * L ^ 12 ≤ δ ^ 2 := by
    calc 12 * mConc c n_max * L ^ 12 ≤ L ^ 2 * L ^ 12 := Nat.mul_le_mul_right _ hm_L2
      _ = L ^ 14 := by ring
      _ ≤ L ^ 18 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (L ^ 9) ^ 2 := by ring
      _ ≤ δ ^ 2 := Nat.pow_le_pow_left hL9_δ 2
  refine ⟨Nat.cast_pos.mpr hδ_pos, by exact_mod_cast hδ_ub, ?_, ?_⟩
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hF_pos)]
    have hnat : sCard ≤ 2 * L ^ 12 * SuccinctWhp.numBucketsWhp n_max := by linarith
    exact_mod_cast hnat
  · have hcast : 6 * (mConc c n_max : ℝ) * (2 * (L : ℝ) ^ 12) =
        ((12 * mConc c n_max * L ^ 12 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    exact_mod_cast hnat6

private theorem facConc_per_fac_dens_le {c U n_max w₀ : ℕ} {Bot₀ : Type*} [Fintype Bot₀]
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max)
    (toW₀ : Fin U → Fin (2 ^ w₀)) (htoW₀ : ∀ u, (toW₀ u).val = u.val >>> SuccinctWhp.bWhp n_max)
    (W₀ : Finset (Fin (2 ^ w₀))) (hW₀ : ∀ u ∈ S, toW₀ u ∈ W₀)
    (H : Bot₀ → Fin (2 ^ w₀) → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max) (fun t2 (z : W₀) => H t2 z.val))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    (dens ({t2 : Bot₀ |
      ¬ (#{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
            (H t2 (toW₀ u)).val) = f.val} ≤
          #S / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 ∧
        #S / SuccinctWhp.numBucketsWhp n_max ≤
          #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
              (H t2 (toW₀ u)).val) = f.val} +
            deltaFac n_max + 1)} : Finset Bot₀) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ mConc c n_max := by
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  have : Nonempty (Fin (SuccinctWhp.numBucketsWhp n_max)) := ⟨⟨0, hF_pos⟩⟩
  let fBits := SuccinctWhp.bWhp n_max
  let Fiber (z : W₀) : Finset (Fin U) := S.filter fun u => toW₀ u = z.val
  let gFn (z : W₀) (y : Fin (SuccinctWhp.numBucketsWhp n_max)) : ℝ :=
    (#{u ∈ Fiber z | ((u.val &&& (2 ^ fBits - 1)) ^^^ y.val) = f.val} : ℝ)
  have hg_Icc (z : W₀) (_ : z ∈ (Finset.univ : Finset W₀))
      (y : Fin (SuccinctWhp.numBucketsWhp n_max)) : gFn z y ∈ Set.Icc 0 1 := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    dsimp only [gFn]
    exact_mod_cast facFiber_hit_card_le_one S toW₀ htoW₀ W₀ f z y
  have hmean_sum : ∑ z ∈ (Finset.univ : Finset W₀), (𝔼 y, gFn z y) =
      (#S : ℝ) / (SuccinctWhp.numBucketsWhp n_max : ℝ) := by
    have hpt (z : W₀) :
        (𝔼 y, gFn z y) = (#(Fiber z) : ℝ) / (SuccinctWhp.numBucketsWhp n_max : ℝ) := by
      have hcongr (y : Fin (SuccinctWhp.numBucketsWhp n_max)) :
          gFn z y = (#{u ∈ Fiber z | (y.val ^^^ keyLow fBits u.val) = f.val} : ℝ) := by
        dsimp only [gFn]
        refine congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card
          (Finset.filter_congr fun u _ => ?_))
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.xor_comm]
        rfl
      simp_rw [hcongr]
      exact expect_card_xor_keyLow_eq (𝕜 := ℝ) (Fiber z) f
    rw [Finset.sum_congr rfl fun z _ => hpt z, ← Finset.sum_div, ← Nat.cast_sum,
      sum_card_fiber_eq S toW₀ W₀ hW₀]
  obtain ⟨ha_pos, haμ, hmean_le, h6⟩ := facConc_moment_params hth hS
  have hconc := dens_abs_sum_sub_expect_le_two_pow (one_le_mConc c n_max) hh_ind Finset.univ gFn
    hg_Icc (hmean_sum.trans_le hmean_le) ha_pos haμ h6
  have hsub : ({t2 : Bot₀ |
      ¬ (#{u ∈ S | ((u.val &&& (2 ^ fBits - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val} ≤
          #S / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 ∧
        #S / SuccinctWhp.numBucketsWhp n_max ≤
          #{u ∈ S | ((u.val &&& (2 ^ fBits - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val} +
            deltaFac n_max + 1)} : Finset Bot₀) ⊆
      ({t2 : Bot₀ | (deltaFac n_max : ℝ) ≤ |∑ z ∈ (Finset.univ : Finset W₀),
        (gFn z (H t2 z.val) - 𝔼 y, gFn z y)|} : Finset Bot₀) := by
    intro t2 ht2
    rw [Finset.mem_filter] at ht2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsum_g : ∑ z ∈ (Finset.univ : Finset W₀), gFn z (H t2 z.val) =
        (#{u ∈ S | ((u.val &&& (2 ^ fBits - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val} : ℝ) :=
      sum_fiber_hit_card_eq S toW₀ W₀ hW₀ (H t2)
        (fun u y => ((u.val &&& (2 ^ fBits - 1)) ^^^ y.val) = f.val)
    rw [Finset.sum_sub_distrib, hsum_g, hmean_sum]
    by_contra hlt
    have habs :
        |((#{u ∈ S | ((u.val &&& (2 ^ fBits - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val} : ℕ) : ℝ) / 1 -
          (#S : ℝ) / (SuccinctWhp.numBucketsWhp n_max : ℝ)| < (deltaFac n_max : ℝ) := by
      simpa only [div_one] using not_le.mp hlt
    exact ht2.2 (nat_div_bounds_of_real_abs_lt hF_pos (scale := 1) (err := 0) one_pos
      (by simp only [sub_zero, div_one, le_refl]) (by simp only [add_zero, div_one, le_refl])
      habs (by linarith))
  exact (show (dens _ : ℝ) ≤ dens _ by exact_mod_cast Finset.dens_le_dens hsub).trans hconc

/-- Single-seed (`Seed 0`) facility assignment of `u`. -/
@[expose] def facOfSeed0 {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  (u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
    (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      0 5 (SuccinctWhp.bWhp n_max) (by simpa only [Nat.zero_add] using hs5) s0
      ⟨(u.val >>> SuccinctWhp.bWhp n_max) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val

/-- Projection identity `(encodeKey c U n_max θ u).fac = facOfSeed0 hs5 (θ 0) u`. -/
theorem encodeKey_fac_eq_facOfSeed0 {c U n_max : ℕ}
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).fac = facOfSeed0 hs5 (θ 0) u := by
  unfold encodeKey evalFacSeed facOfSeed0
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hs5)]

private theorem facConc_proj_eq {c U n_max : ℕ}
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (S : Finset (Fin U))
    (toW₀ : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U))
    (htoW₀ : ∀ u, (toW₀ u).val = u.val >>> SuccinctWhp.bWhp n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} =
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s0 | ¬ FacConc n_max #S (fun f =>
        #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
          (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U)
            (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
            (SuccinctWhp.bCharWhp n_max) 0 5 (SuccinctWhp.bWhp n_max)
            (show 0 + 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max from hs5) s0
            (toW₀ u)).val) = f.val})} := by
  have hproj : (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).map (fun θ => θ 0) =
      PMF.uniformOfFintype (SingleKickSeed c U n_max) := by
    rw [show PMF.uniformOfFintype (KickSeedPrefix c U n_max 32) =
        Cslib.Probability.PMF.pi (fun _ : Fin 32 => PMF.uniformOfFintype (SingleKickSeed c U n_max))
      from Cslib.Probability.PMF.pi_uniformOfFintype.symm,
      Cslib.Probability.PMF.pi_map_eval]
  rw [← hproj, PMF.toOuterMeasure_map_apply]
  congr 1
  ext θ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hfn : facLoad c U n_max θ S = fun f =>
      #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
        (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U)
          (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
          (SuccinctWhp.bCharWhp n_max) 0 5 (SuccinctWhp.bWhp n_max)
          (show 0 + 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max from hs5) (θ 0) (toW₀ u)).val) = f.val} := by
    funext f
    unfold facLoad
    congr 1
    ext u
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [encodeKey_fac_eq_facOfSeed0 hs5]
    unfold facOfSeed0
    have hlt : u.val >>> SuccinctWhp.bWhp n_max < 2 ^ SuccinctWhp.w0Whp U :=
      htoW₀ u ▸ (toW₀ u).isLt
    have hmod : (⟨(u.val >>> SuccinctWhp.bWhp n_max) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) = toW₀ u :=
      Fin.ext ((Nat.mod_eq_of_lt hlt).trans (htoW₀ u).symm)
    rw [hmod]
  rw [hfn]

/-- **High-probability facility load concentration (`Seed 0`)**: for `kickThreshold c ≤ n_max`
and any `S : Finset (Fin U)` with `#S ≤ n_max`, the event
`¬ FacConc n_max #S (facLoad c U n_max θ S)` has probability at most
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` under a uniformly random
`KickSeedPrefix c U n_max 32`. -/
theorem toOuterMeasure_not_facConc_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hm_ge := log_ge_of_kickThreshold hth
  have hb_ge : 16 ≤ SuccinctWhp.bCharWhp n_max := by
    unfold SuccinctWhp.bCharWhp
    omega
  have hb_pos : 0 < SuccinctWhp.bCharWhp n_max := by omega
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max :=
    (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hcov_out : SuccinctWhp.bWhp n_max ≤ 5 * SuccinctWhp.bCharWhp n_max := by
    unfold SuccinctWhp.bWhp SuccinctWhp.bCharWhp
    omega
  have hcov_in : min (SuccinctWhp.w0Whp U) (redBitsKick c n_max) ≤
      cTabKick c * SuccinctWhp.bCharWhp n_max :=
    (min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)
  have huRest_lt (u : Fin U) : u.val >>> SuccinctWhp.bWhp n_max < 2 ^ SuccinctWhp.w0Whp U :=
    (Nat.shiftRight_le _ _).trans_lt (u.isLt.trans_le (SuccinctWhp.le_two_pow_w0Whp U))
  let toW₀ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val >>> SuccinctWhp.bWhp n_max, huRest_lt u⟩
  let W₀ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := S.image toW₀
  have hW₀_card : #W₀ ≤ 8 * n_max := Finset.card_image_le.trans (hS.trans (by omega))
  rw [facConc_proj_eq hs5 S toW₀ (fun _ => rfl)]
  refine toOuterMeasure_seed_bad_of_goodTop_le W₀ _
    (toOuterMeasure_not_goodTop_single_le hth W₀ hW₀_card) fun α t1 hp _ => ?_
  have hk_ind : 5 * (2 * mConc c n_max) ≤ kIndepKick n_max := by
    have h20 := mConc_mul_le_kIndepKick hth
    have hL1 : 1 ≤ (slabScale n_max) ^ 6 := one_le_pow₀ (slabScale_pos n_max)
    nlinarith
  let H := fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (z : Fin (2 ^ SuccinctWhp.w0Whp U)) =>
    MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) 0 5
      (SuccinctWhp.bWhp n_max) (show 0 + 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max from hs5)
      (α, (t1, t2)) z
  have hh_ind : IsKWiseIndependentHash (2 * mConc c n_max) (fun t2 (z : W₀) => H t2 z.val) :=
    MultiLimbDoubleTabulation.isKWiseIndependentHash_evalMultiLimb_of_goodTop
      hb_pos (show 0 + 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max from hs5) hcov_out hcov_in
      ⟨hp.1, hp.2.mono hk_ind⟩
  have hF_le_n : Fintype.card (Fin (SuccinctWhp.numBucketsWhp n_max)) ≤ n_max := by
    rw [Fintype.card_fin]
    exact SuccinctWhp.numBucketsWhp_le ((Nat.two_pow_pos _).trans_le hth)
  let P (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : Prop :=
    #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val} ≤
      #S / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 ∧
    #S / SuccinctWhp.numBucketsWhp n_max ≤
      #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val} +
        deltaFac n_max + 1
  have hfilt : ({t2 | ¬ FacConc n_max #S (fun f =>
      #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val})} :
      Finset _) = ({t2 | ¬ ∀ f, P t2 f} : Finset _) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  rw [show ({t2 | ¬ FacConc n_max #S (fun f =>
      #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ (H t2 (toW₀ u)).val) = f.val})} :
      Finset _) = ({t2 | ¬ ∀ f, P t2 f} : Finset _) from hfilt]
  exact dens_not_forall_le_inv hth hF_le_n P
    (facConc_per_fac_dens_le hth S hS toW₀ (fun _ => rfl) W₀
      (fun u hu => Finset.mem_image_of_mem _ hu) H hh_ind)

/-! ## Section 6: Joint event `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`) -/

private theorem mod_shift_iff {a y C t : ℕ} (ht : t < C) :
    (a + y % C) % C = t ↔ y % C = (t + C - a % C) % C := by
  have hC : 0 < C := Nat.zero_lt_of_lt ht
  have ha : a % C < C := Nat.mod_lt a hC
  constructor
  · intro h
    have he : y % C + a ≡ t [MOD C] := by
      change (y % C + a) % C = t % C
      rw [Nat.add_comm, h, Nat.mod_eq_of_lt ht]
    exact (Nat.add_sub_mod_mod_eq_of_modEq hC (Nat.mod_lt y hC) he).symm
  · intro h
    rw [← Nat.mod_add_mod, h, Nat.add_mod_mod, Nat.add_comm,
      Nat.sub_add_cancel (by omega : a % C ≤ t + C), Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private theorem card_mod_eq_bounds {b C t : ℕ} (ht : t < C) :
    2 ^ b / C ≤ #{y : Fin (2 ^ b) | y.val % C = t} ∧
      #{y : Fin (2 ^ b) | y.val % C = t} ≤ 2 ^ b / C + 1 := by
  have hcount := Nat.count_modEq_card (b := 2 ^ b) (Nat.zero_lt_of_lt ht) t
  rw [Nat.mod_eq_of_lt ht] at hcount
  have hcard : #{y : Fin (2 ^ b) | y.val % C = t} =
      2 ^ b / C + if t < 2 ^ b % C then 1 else 0 := by
    rw [← hcount, Nat.count_eq_card_filter_range, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_eq_sum_range (fun k => if k % C = t then 1 else 0) (2 ^ b)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.ModEq, Nat.mod_eq_of_lt ht]
  rw [hcard]
  split_ifs <;> omega

private theorem expect_mod_shift_bounds {b C a t : ℕ} (ht : t < C) :
    (1 / (C : ℝ) - 1 / (2 ^ b : ℝ)) / 2 ≤
      (𝔼 y : Fin (2 ^ b), if (a + y.val % C) % C = t then (1 / 2 : ℝ) else 0) ∧
    (𝔼 y : Fin (2 ^ b), if (a + y.val % C) % C = t then (1 / 2 : ℝ) else 0) ≤
      (1 / (C : ℝ) + 1 / (2 ^ b : ℝ)) / 2 := by
  have hC : 0 < C := Nat.zero_lt_of_lt ht
  let r := (t + C - a % C) % C
  have hr : r < C := Nat.mod_lt _ hC
  have hiff (y : Fin (2 ^ b)) : ((a + y.val % C) % C = t) ↔ y.val % C = r :=
    mod_shift_iff ht
  simp_rw [hiff]
  have hrewrite : (𝔼 y : Fin (2 ^ b), if y.val % C = r then (1 / 2 : ℝ) else 0) =
      ((#{y : Fin (2 ^ b) | y.val % C = r} : ℝ) / (2 ^ b : ℝ)) / 2 := by
    have hmul : (fun y : Fin (2 ^ b) => if y.val % C = r then (1 / 2 : ℝ) else 0) =
        fun y => (1 / 2 : ℝ) * (if y.val % C = r then 1 else 0) := by
      funext y
      split_ifs <;> ring
    rw [hmul, ← Finset.mul_expect, Fintype.expect_boole, nnratCast_dens, Fintype.card_fin]
    push_cast
    ring
  rw [hrewrite]
  obtain ⟨hlo_c, hhi_c⟩ := card_mod_eq_bounds (b := b) hr
  have hB_pos : (0 : ℝ) < 2 ^ b := by positivity
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  refine ⟨div_le_div_of_nonneg_right ?_ (by norm_num),
    div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  · have hrem := Nat.div_add_mod (2 ^ b) C
    have hlt := Nat.mod_lt (2 ^ b) hC
    have h1 : (2 ^ b : ℝ) - C ≤ (C : ℝ) * ((2 ^ b / C : ℕ) : ℝ) := by
      have hc : (2 ^ b : ℝ) ≤ (C : ℝ) * ((2 ^ b / C : ℕ) : ℝ) + C := by
        exact_mod_cast (by omega : 2 ^ b ≤ C * (2 ^ b / C) + C)
      linarith
    rw [div_sub_div _ _ hC_pos.ne' hB_pos.ne', one_mul, mul_one,
      div_le_div_iff₀ (by positivity) hB_pos]
    calc ((2 ^ b : ℝ) - C) * 2 ^ b
        ≤ (C : ℝ) * ((2 ^ b / C : ℕ) : ℝ) * 2 ^ b := by nlinarith
      _ ≤ (C : ℝ) * (#{y : Fin (2 ^ b) | y.val % C = r} : ℝ) * 2 ^ b := by gcongr
      _ = (#{y : Fin (2 ^ b) | y.val % C = r} : ℝ) * ((C : ℝ) * 2 ^ b) := by ring
  · have h1 : (C : ℝ) * ((2 ^ b / C : ℕ) : ℝ) ≤ 2 ^ b := by
      exact_mod_cast Nat.mul_div_le (2 ^ b) C
    rw [div_add_div _ _ hC_pos.ne' hB_pos.ne', one_mul, mul_one,
      div_le_div_iff₀ hB_pos (by positivity)]
    calc (#{y : Fin (2 ^ b) | y.val % C = r} : ℝ) * ((C : ℝ) * 2 ^ b)
        ≤ (((2 ^ b / C : ℕ) : ℝ) + 1) * ((C : ℝ) * 2 ^ b) := by
          have h2 : (#{y : Fin (2 ^ b) | y.val % C = r} : ℝ) ≤ ((2 ^ b / C : ℕ) : ℝ) + 1 := by
            exact_mod_cast hhi_c
          gcongr
      _ = ((C : ℝ) * ((2 ^ b / C : ℕ) : ℝ) + C) * 2 ^ b := by ring
      _ ≤ ((2 ^ b : ℝ) + C) * 2 ^ b := by nlinarith

private theorem inCub_eq_or_shiftLeft {U n_max : ℕ} (facFn : Fin U → ℕ) (u : Fin U) :
    (facFn u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) =
      facFn u ||| (((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) <<<
        SuccinctWhp.bWhp n_max) := by
  rw [Nat.or_assoc, Nat.add_comm (SuccinctWhp.bWhp n_max) (cubbyExp n_max),
    Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib]
  change facFn u |||
    (((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (2 ^ cubbyExp n_max - 1)) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        cubbyExp n_max)) <<< SuccinctWhp.bWhp n_max) = _
  rw [Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft]

private theorem inCub_shiftRight_eq {U n_max : ℕ} {facFn : Fin U → ℕ}
    (hfac_lt : ∀ u, facFn u < 2 ^ SuccinctWhp.bWhp n_max) (u : Fin U) :
    (facFn u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) >>> SuccinctWhp.bWhp n_max =
      (u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max := by
  rw [inCub_eq_or_shiftLeft]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_lt_two_pow
      ((hfac_lt u).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))]
  simp

private theorem cubbyFiber_hit_card_le_two {c U n_max w₀ b : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn : Fin U → ℕ) (hfac_lt : ∀ u, facFn u < 2 ^ SuccinctWhp.bWhp n_max)
    (hfac_inj : ∀ u₁ u₂ : Fin U,
      u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max →
      facFn u₁ = facFn u₂ →
      (u₁.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) = (u₂.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)))
    (toW₁ : Fin U → Fin (2 ^ w₀))
    (htoW₁ : ∀ u, (toW₁ u).val =
      facFn u |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
          SuccinctWhp.bWhp n_max) |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
          (SuccinctWhp.bWhp n_max + cubbyExp n_max)))
    (W₁ : Finset (Fin (2 ^ w₀))) (f : Fin (SuccinctWhp.numBucketsWhp n_max))
    (cl : Fin (cubbiesPerFac n_max)) (z : W₁) (y : Fin (2 ^ b)) :
    #(((S.filter fun u => facFn u = f.val).filter fun u => toW₁ u = z.val).filter fun u =>
      (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
        y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val) ≤ 2 := by
  have hcf_lo := cubbiesPerFac_bounds hth
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt hcf_lo
  have hK_lt_2Cf : cubbySize n_max < 2 * cubbiesPerFac n_max := by
    rw [cubbySize_eq_slabScale_pow]
    omega
  let slotMap (u : Fin U) : Fin 2 :=
    ⟨(((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) % 2,
      Nat.mod_lt _ two_pos⟩
  have hinj : Set.InjOn slotMap
      ((((S.filter fun u => facFn u = f.val).filter fun u => toW₁ u = z.val).filter fun u =>
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val) : Set (Fin U)) := by
    intro u₁ hu₁ u₂ hu₂ hmap
    rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    have hf₁ := Finset.mem_filter.mp hu₁.1
    have hf₂ := Finset.mem_filter.mp hu₂.1
    have hsf₁ := Finset.mem_filter.mp hf₁.1
    have hsf₂ := Finset.mem_filter.mp hf₂.1
    let c₁ := (u₁.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)
    let c₂ := (u₂.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)
    have hc₁_lt : c₁ < 2 * cubbiesPerFac n_max :=
      (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)).trans hK_lt_2Cf
    have hc₂_lt : c₂ < 2 * cubbiesPerFac n_max :=
      (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)).trans hK_lt_2Cf
    have hq_eq : c₁ / cubbiesPerFac n_max = c₂ / cubbiesPerFac n_max := by
      have hv := congrArg Fin.val hmap
      dsimp only [slotMap] at hv
      have hq1 : c₁ / cubbiesPerFac n_max < 2 := Nat.div_lt_of_lt_mul (by linarith)
      have hq2 : c₂ / cubbiesPerFac n_max < 2 := Nat.div_lt_of_lt_mul (by linarith)
      rwa [Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at hv
    have hc_eq : c₁ = c₂ := by
      have hmod : c₁ % cubbiesPerFac n_max = c₂ % cubbiesPerFac n_max :=
        Nat.ModEq.add_right_cancel' (y.val % cubbiesPerFac n_max) (hu₁.2.trans hu₂.2.symm)
      rw [← Nat.div_add_mod c₁ (cubbiesPerFac n_max),
        ← Nat.div_add_mod c₂ (cubbiesPerFac n_max), hq_eq, hmod]
    have hsh_eq : (u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max =
        (u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max := by
      have hz := (htoW₁ u₁).symm.trans ((congrArg Fin.val hf₁.2).trans
        ((congrArg Fin.val hf₂.2).symm.trans (htoW₁ u₂)))
      simpa only [inCub_shiftRight_eq hfac_lt] using congrArg (· >>> SuccinctWhp.bWhp n_max) hz
    have huRest_eq : u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max := by
      rw [← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft
            (u₁.val >>> SuccinctWhp.bWhp n_max) (cubbyExp n_max),
          ← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft
            (u₂.val >>> SuccinctWhp.bWhp n_max) (cubbyExp n_max)]
      change c₁ |||
          (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) <<< cubbyExp n_max) =
        c₂ ||| (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) <<< cubbyExp n_max)
      rw [hc_eq, hsh_eq]
    have hlow_eq := hfac_inj u₁ u₂ huRest_eq (hsf₁.2.trans hsf₂.2.symm)
    apply Fin.ext
    rw [← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft u₁.val (SuccinctWhp.bWhp n_max),
      ← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft u₂.val (SuccinctWhp.bWhp n_max),
      huRest_eq, hlow_eq]
  calc _ ≤ Fintype.card (Fin 2) := Finset.card_le_card_of_injOn slotMap
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 2 := Fintype.card_fin 2

private theorem cubbyConc_loadF_and_bias {c n_max sCard loadF : ℕ}
    (hth : kickThreshold c ≤ n_max) (hsCard : sCard ≤ n_max)
    (hhi : loadF ≤ sCard / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1) :
    loadF ≤ 3 * (slabScale n_max) ^ 12 ∧
      (loadF : ℝ) / (2 ^ SuccinctWhp.bCharWhp n_max : ℝ) ≤ 1 / 4 := by
  have hn_le := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
  have hδ_ub := (deltaFac_bounds hth).2
  set L := slabScale n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hdiv_S : sCard / SuccinctWhp.numBucketsWhp n_max ≤ 2 * L ^ 12 :=
    Nat.div_le_of_le_mul (by linarith)
  have hL10_12 : 2 * L ^ 10 + 2 ≤ L ^ 12 := by
    have hL2 : 4 ≤ L ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
    have hL10_1 : 1 ≤ L ^ 10 := one_le_pow₀ (by omega)
    calc 2 * L ^ 10 + 2 ≤ 2 * L ^ 10 + 2 * L ^ 10 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hL10_1) _
      _ = 4 * L ^ 10 := by ring
      _ ≤ L ^ 2 * L ^ 10 := Nat.mul_le_mul_right _ hL2
      _ = L ^ 12 := by ring
  have hload_ub : loadF ≤ 3 * L ^ 12 := by omega
  refine ⟨hload_ub, ?_⟩
  have h640 := bCharWhp_ge_mul_ell hth
  have hpow_b : 12 * L ^ 12 ≤ 2 ^ SuccinctWhp.bCharWhp n_max := by
    calc 12 * L ^ 12 ≤ L ^ 8 * L ^ 12 :=
            Nat.mul_le_mul_right _ ((by omega : 12 ≤ L).trans (Nat.le_self_pow (by decide) L))
      _ = L ^ 20 := by ring
      _ = 2 ^ (20 * Dynamic.logLogFactor n_max) := by
          dsimp only [L]
          unfold slabScale
          rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ SuccinctWhp.bCharWhp n_max := Nat.pow_le_pow_right two_pos (by omega)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ SuccinctWhp.bCharWhp n_max)]
  have h4load : 4 * loadF ≤ 2 ^ SuccinctWhp.bCharWhp n_max :=
    (by omega : 4 * loadF ≤ 12 * L ^ 12).trans hpow_b
  cast_linarith [h4load]

private theorem cubbyConc_moment_params {c n_max loadF : ℕ}
    (hth : kickThreshold c ≤ n_max) (hload_ub : loadF ≤ 3 * (slabScale n_max) ^ 12) :
    0 < (deltaCub n_max : ℝ) / 4 ∧
    (deltaCub n_max : ℝ) / 4 ≤ 4 * (slabScale n_max : ℝ) ^ 6 ∧
    ((loadF : ℝ) / (cubbiesPerFac n_max : ℝ) + 1 / 4) / 2 ≤ 4 * (slabScale n_max : ℝ) ^ 6 ∧
    6 * (mConc c n_max : ℝ) * (4 * (slabScale n_max : ℝ) ^ 6) ≤
      ((deltaCub n_max : ℝ) / 4) ^ 2 := by
  have hcf_lo := cubbiesPerFac_bounds hth
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt hcf_lo
  set L := slabScale n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hδc_ge : 16 * L ^ 3 ≤ deltaCub n_max := by
    unfold deltaCub
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc 16 * L ^ 3 * 64 = 1024 * L ^ 3 := by ring
      _ ≤ L * L ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ 4 := by ring
  have hδc_ub : deltaCub n_max ≤ L ^ 6 :=
    (Nat.div_le_self _ 64).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hm_L2 : 256000000 * mConc c n_max ≤ L ^ 2 := mConc_scaled_le_slabScale_sq hth le_rfl
  have hL4_δc : L ^ 4 ≤ 65 * deltaCub n_max := by
    unfold deltaCub
    have hrem := Nat.div_add_mod ((slabScale n_max) ^ 4) 64
    have h1 : 4096 ≤ (slabScale n_max) ^ 4 :=
      (by omega : 4096 ≤ slabScale n_max).trans (Nat.le_self_pow (by decide) _)
    dsimp only [L]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ L ^ 3 := one_le_pow₀ (by omega)
    have hpos : (0 : ℝ) < deltaCub n_max := Nat.cast_pos.mpr (by omega)
    linarith
  · cast_linarith [hδc_ub]
  · have hrat : (loadF : ℝ) / (cubbiesPerFac n_max : ℝ) ≤ 6 * (L : ℝ) ^ 6 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hcf_pos)]
      have hnat : loadF ≤ 6 * L ^ 6 * cubbiesPerFac n_max := by
        calc loadF ≤ 3 * L ^ 12 := hload_ub
          _ = 3 * L ^ 6 * L ^ 6 := by ring
          _ ≤ 3 * L ^ 6 * (2 * cubbiesPerFac n_max) := Nat.mul_le_mul_left _ (by omega)
          _ = 6 * L ^ 6 * cubbiesPerFac n_max := by ring
      exact_mod_cast hnat
    have hL6_1 : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    linarith
  · have ha_260 : (L : ℝ) ^ 4 ≤ 260 * ((deltaCub n_max : ℝ) / 4) := by cast_linarith [hL4_δc]
    have hsq : (L : ℝ) ^ 8 ≤ 67600 * ((deltaCub n_max : ℝ) / 4) ^ 2 := by
      calc (L : ℝ) ^ 8 = ((L : ℝ) ^ 4) ^ 2 := by ring
        _ ≤ (260 * ((deltaCub n_max : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) ha_260 2
        _ = 67600 * ((deltaCub n_max : ℝ) / 4) ^ 2 := by ring
    have hlhs : 67600 * (6 * (mConc c n_max : ℝ) * (4 * (L : ℝ) ^ 6)) ≤ (L : ℝ) ^ 8 := by
      have hnat : 1622400 * mConc c n_max * L ^ 6 ≤ L ^ 8 := by
        calc 1622400 * mConc c n_max * L ^ 6
            ≤ 256000000 * mConc c n_max * L ^ 6 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _ ≤ L ^ 2 * L ^ 6 := Nat.mul_le_mul_right _ hm_L2
          _ = L ^ 8 := by ring
      have hcast : 67600 * (6 * (mConc c n_max : ℝ) * (4 * (L : ℝ) ^ 6)) =
          ((1622400 * mConc c n_max * L ^ 6 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      exact_mod_cast hnat
    linarith

private theorem expect_cubbyHit_bounds {U n_max b : ℕ}
    (T : Finset (Fin U)) (cl : Fin (cubbiesPerFac n_max)) :
    (#T : ℝ) * ((1 / (cubbiesPerFac n_max : ℝ) - 1 / (2 ^ b : ℝ)) / 2) ≤
      (𝔼 y : Fin (2 ^ b), (#{u ∈ T |
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2) ∧
    (𝔼 y : Fin (2 ^ b), (#{u ∈ T |
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2) ≤
      (#T : ℝ) * ((1 / (cubbiesPerFac n_max : ℝ) + 1 / (2 ^ b : ℝ)) / 2) := by
  have hpt (y : Fin (2 ^ b)) :
      (#{u ∈ T |
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2 =
      ∑ u ∈ T,
        if (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
            y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val
        then (1 / 2 : ℝ) else 0 := by
    rw [div_eq_mul_one_div, ← Finset.sum_boole, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp_rw [hpt]
  rw [Finset.expect_sum_comm]
  refine ⟨?_, ?_⟩
  · calc (#T : ℝ) * _ = ∑ _u ∈ T, _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u _ => (expect_mod_shift_bounds cl.isLt).1
  · calc _ ≤ ∑ _u ∈ T, _ :=
          Finset.sum_le_sum fun u _ => (expect_mod_shift_bounds cl.isLt).2
      _ = (#T : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem expect_cubbyHit_sum_bounds {U n_max w₀ b : ℕ} (Sf : Finset (Fin U))
    (toW₁ : Fin U → Fin (2 ^ w₀)) (W₁ : Finset (Fin (2 ^ w₀))) (hW₁ : ∀ u ∈ Sf, toW₁ u ∈ W₁)
    (cl : Fin (cubbiesPerFac n_max)) (hbias : (#Sf : ℝ) / (2 ^ b : ℝ) ≤ 1 / 4) :
    ((#Sf : ℝ) / (cubbiesPerFac n_max : ℝ) - 1 / 4) / 2 ≤
      ∑ z : W₁, (𝔼 y : Fin (2 ^ b), (#{u ∈ Sf.filter fun u => toW₁ u = z.val |
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2) ∧
    ∑ z : W₁, (𝔼 y : Fin (2 ^ b), (#{u ∈ Sf.filter fun u => toW₁ u = z.val |
      (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
        y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2) ≤
      ((#Sf : ℝ) / (cubbiesPerFac n_max : ℝ) + 1 / 4) / 2 := by
  have hsum := sum_card_fiber_eq Sf toW₁ W₁ hW₁
  have hlo := Finset.sum_le_sum (s := (Finset.univ : Finset W₁)) fun z _ =>
    (expect_cubbyHit_bounds (b := b) (Sf.filter fun u => toW₁ u = z.val) cl).1
  have hhi := Finset.sum_le_sum (s := (Finset.univ : Finset W₁)) fun z _ =>
    (expect_cubbyHit_bounds (b := b) (Sf.filter fun u => toW₁ u = z.val) cl).2
  rw [← Finset.sum_mul, ← Nat.cast_sum, hsum] at hlo hhi
  exact ⟨by linarith [show (#Sf : ℝ) * ((1 / (cubbiesPerFac n_max : ℝ) - 1 / (2 ^ b : ℝ)) / 2) =
      ((#Sf : ℝ) / (cubbiesPerFac n_max : ℝ) - (#Sf : ℝ) / (2 ^ b : ℝ)) / 2 by ring],
    by linarith [show (#Sf : ℝ) * ((1 / (cubbiesPerFac n_max : ℝ) + 1 / (2 ^ b : ℝ)) / 2) =
      ((#Sf : ℝ) / (cubbiesPerFac n_max : ℝ) + (#Sf : ℝ) / (2 ^ b : ℝ)) / 2 by ring]⟩

private theorem cubbyConc_per_fc_dens_le {c U n_max w₀ : ℕ} {Bot₁ : Type*} [Fintype Bot₁]
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max)
    (facFn : Fin U → ℕ) (hfac_lt : ∀ u, facFn u < 2 ^ SuccinctWhp.bWhp n_max)
    (hfac_inj : ∀ u₁ u₂ : Fin U,
      u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max →
      facFn u₁ = facFn u₂ →
      (u₁.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) = (u₂.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)))
    (toW₁ : Fin U → Fin (2 ^ w₀))
    (htoW₁ : ∀ u, (toW₁ u).val =
      facFn u |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
          SuccinctWhp.bWhp n_max) |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
          (SuccinctWhp.bWhp n_max + cubbyExp n_max)))
    (hs0 : FacConc n_max #S (fun f => #{u ∈ S | facFn u = f.val}))
    (W₁ : Finset (Fin (2 ^ w₀))) (hW₁ : ∀ u ∈ S, toW₁ u ∈ W₁)
    (H : Bot₁ → Fin (2 ^ w₀) → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max) (fun t2 (z : W₁) => H t2 z.val))
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) :
    (dens ({t2 : Bot₁ |
      ¬ (#{u ∈ S | facFn u = fc.1.val ∧
            (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
              (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = fc.2.val} ≤
          #{u ∈ S | facFn u = fc.1.val} / cubbiesPerFac n_max + deltaCub n_max + 1 ∧
        #{u ∈ S | facFn u = fc.1.val} / cubbiesPerFac n_max ≤
          #{u ∈ S | facFn u = fc.1.val ∧
            (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
              (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = fc.2.val} +
            deltaCub n_max + 1)} : Finset Bot₁) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ mConc c n_max := by
  rcases fc with ⟨f, cl⟩
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  let Sf : Finset (Fin U) := S.filter fun u => facFn u = f.val
  let Fiber₁ (z : W₁) : Finset (Fin U) := Sf.filter fun u => toW₁ u = z.val
  let gFn (z : W₁) (y : Fin (2 ^ SuccinctWhp.bCharWhp n_max)) : ℝ :=
    (#{u ∈ Fiber₁ z |
      (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
        y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2
  have hg_Icc (z : W₁) (_ : z ∈ (Finset.univ : Finset W₁))
      (y : Fin (2 ^ SuccinctWhp.bCharWhp n_max)) : gFn z y ∈ Set.Icc 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by norm_num)]
    exact_mod_cast cubbyFiber_hit_card_le_two hth S facFn hfac_lt hfac_inj toW₁ htoW₁ W₁ f cl z y
  obtain ⟨hload_ub, hbias⟩ := cubbyConc_loadF_and_bias hth hS (hs0 f).1
  have hmean_bds := expect_cubbyHit_sum_bounds Sf toW₁ W₁
    (fun u hu => hW₁ u (Finset.mem_filter.mp hu).1) cl hbias
  obtain ⟨ha_pos, haμ, hmean_le, h6⟩ := cubbyConc_moment_params hth hload_ub
  have hconc := dens_abs_sum_sub_expect_le_two_pow (one_le_mConc c n_max) hh_ind Finset.univ gFn
    hg_Icc (hmean_bds.2.trans hmean_le) ha_pos haμ h6
  have hsub : ({t2 : Bot₁ |
      ¬ (#{u ∈ S | facFn u = f.val ∧
            (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
              (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} ≤
          #Sf / cubbiesPerFac n_max + deltaCub n_max + 1 ∧
        #Sf / cubbiesPerFac n_max ≤
          #{u ∈ S | facFn u = f.val ∧
            (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
              (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} +
            deltaCub n_max + 1)} : Finset Bot₁) ⊆
      ({t2 : Bot₁ | (deltaCub n_max : ℝ) / 4 ≤ |∑ z ∈ (Finset.univ : Finset W₁),
        (gFn z (H t2 z.val) - 𝔼 y, gFn z y)|} : Finset Bot₁) := by
    intro t2 ht2
    rw [Finset.mem_filter] at ht2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsum_g : ∑ z : W₁, gFn z (H t2 z.val) =
        (#{u ∈ S | facFn u = f.val ∧
          (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
            (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) /
          2 := by
      dsimp only [gFn]
      rw [← Finset.sum_div, sum_fiber_hit_card_eq Sf toW₁ W₁
        (fun u hu => hW₁ u (Finset.mem_filter.mp hu).1) (H t2)
        (fun u y => (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val)]
      refine congrArg (· / 2) (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_))
      ext u
      simp only [Sf, Finset.mem_filter, and_assoc]
    rw [Finset.sum_sub_distrib, hsum_g]
    by_contra hlt
    exact ht2.2 (nat_div_bounds_of_real_abs_lt hcf_pos (scale := 2) (err := 1 / 4) (by norm_num)
      hmean_bds.1 hmean_bds.2 (not_le.mp hlt)
      (by linarith [Nat.cast_nonneg (α := ℝ) (deltaCub n_max)]))
  exact (show (dens _ : ℝ) ≤ dens _ by exact_mod_cast Finset.dens_le_dens hsub).trans hconc

/-- Range bound `facOfSeed0 hs5 s0 u < 2 ^ SuccinctWhp.bWhp n_max`. -/
theorem facOfSeed0_lt {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u : Fin U) :
    facOfSeed0 hs5 s0 u < 2 ^ SuccinctWhp.bWhp n_max :=
  Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
    (MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ 0 5 _ _ _ _).isLt

private theorem facOfSeed0_inj {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u₁ u₂ : Fin U)
    (hsh : u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max)
    (hfeq : facOfSeed0 hs5 s0 u₁ = facOfSeed0 hs5 s0 u₂) :
    (u₁.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) =
      (u₂.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) := by
  let mask := (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U)
    (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) 0 5 (SuccinctWhp.bWhp n_max)
    (by simpa only [Nat.zero_add] using hs5) s0
    ⟨(u₂.val >>> SuccinctWhp.bWhp n_max) % 2 ^ SuccinctWhp.w0Whp U,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val
  dsimp only [facOfSeed0] at hfeq
  simp only [hsh] at hfeq
  have hx := congrArg (· ^^^ mask) hfeq
  simpa only [mask, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hx

private theorem inCub_lt_two_pow_w0Whp {c U n_max : ℕ}
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 : SingleKickSeed c U n_max) (u : Fin U) :
    (facOfSeed0 hs5 s0 u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) < 2 ^ SuccinctWhp.w0Whp U := by
  rw [inCub_eq_or_shiftLeft]
  have hfac_lt : facOfSeed0 hs5 s0 u < 2 ^ SuccinctWhp.w0Whp U :=
    (facOfSeed0_lt hs5 s0 u).trans_le (Nat.pow_le_pow_right two_pos hb)
  have hu_lt : u.val < 2 ^ SuccinctWhp.w0Whp U :=
    u.isLt.trans_le ((Nat.le_pow_clog Nat.one_lt_two U).trans
      (Nat.pow_le_pow_right two_pos (le_max_right 1 _)))
  have hsh_le : (((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) <<<
      SuccinctWhp.bWhp n_max) ≤ u.val := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)).trans (Nat.div_mul_le_self _ _)
  exact Nat.or_lt_two_pow hfac_lt (hsh_le.trans_lt hu_lt)

private theorem cubbyConc_proj_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (S : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
        ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)} =
    (PMF.uniformOfFintype (SingleKickSeed c U n_max × SingleKickSeed c U n_max)).toOuterMeasure
      {q | FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 q.1 u = f.val}) ∧
        ¬ CubbyConc n_max (fun f => #{u ∈ S | facOfSeed0 hs5 q.1 u = f.val})
          (fun f cl => #{u ∈ S | facOfSeed0 hs5 q.1 u = f.val ∧
            (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
              (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
                (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
                (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
                (2 ^ SuccinctWhp.bCharWhp n_max) q.2
                (⟨0, Nat.two_pow_pos _⟩, ⟨_, inCub_lt_two_pow_w0Whp hb hs5 q.1 u⟩)).val %
                cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val})} := by
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max := max_eq_right hcf_pos
  have hne01 : (0 : Fin 32) ≠ 1 := by decide
  rw [← map_pair_uniformOfFintype_kickSeedPrefix c U n_max 32 hne01, PMF.toOuterMeasure_map_apply]
  congr 1
  ext θ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hfac_fn : facLoad c U n_max θ S = fun f => #{u ∈ S | facOfSeed0 hs5 (θ 0) u = f.val} := by
    funext f
    unfold facLoad
    congr 1
    ext u
    simp only [Finset.mem_filter, encodeKey_fac_eq_facOfSeed0 hs5]
  have hcub_fn : cubbyLoad c U n_max θ S =
      fun f cl => #{u ∈ S | facOfSeed0 hs5 (θ 0) u = f.val ∧
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
            (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
            (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
            (2 ^ SuccinctWhp.bCharWhp n_max) (θ 1)
            (⟨0, Nat.two_pow_pos _⟩, ⟨_, inCub_lt_two_pow_w0Whp hb hs5 (θ 0) u⟩)).val %
            cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} := by
    funext f cl
    unfold cubbyLoad
    congr 1
    ext u
    simp only [Finset.mem_filter, encodeKey_fac_eq_facOfSeed0 hs5]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have hf_raw : ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
        evalFacSeed c U n_max θ (u.val >>> SuccinctWhp.bWhp n_max)) = facOfSeed0 hs5 (θ 0) u :=
      encodeKey_fac_eq_facOfSeed0 hs5 θ u
    unfold encodeKey
    dsimp only
    rw [hmax_cf, hf_raw]
    unfold evalSingleSeed
    dsimp only
    have hs_mod : (⟨0 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :
        Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (Nat.zero_mod _)
    have hx_mod :
        (⟨(facOfSeed0 hs5 (θ 0) u |||
            ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&&
              (cubbySize n_max - 1)) <<< SuccinctWhp.bWhp n_max) |||
            ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
              (SuccinctWhp.bWhp n_max + cubbyExp n_max))) % 2 ^ SuccinctWhp.w0Whp U,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) =
          ⟨_, inCub_lt_two_pow_w0Whp hb hs5 (θ 0) u⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (inCub_lt_two_pow_w0Whp hb hs5 (θ 0) u))
    have hand_eq (v : Fin (2 ^ SuccinctWhp.bCharWhp n_max)) :
        (v.val &&& (2 ^ SuccinctWhp.bCharWhp n_max - 1)) = v.val := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]
    rw [hs_mod, hx_mod, hand_eq]
  rw [hfac_fn, hcub_fn]

private theorem cubbyConc_cond_seed1_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (S : Finset (Fin U))
    (hS : #S ≤ n_max) (s0 : SingleKickSeed c U n_max)
    (hs0 : FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s1 | ¬ CubbyConc n_max (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})
        (fun f cl => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val ∧
          (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
            (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
              (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
              (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
              (2 ^ SuccinctWhp.bCharWhp n_max) s1
              (⟨0, Nat.two_pow_pos _⟩, ⟨_, inCub_lt_two_pow_w0Whp hb hs5 s0 u⟩)).val %
              cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val})} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hcov_in : min (SuccinctWhp.w0Whp U) (redBitsKick c n_max) ≤
      cTabKick c * SuccinctWhp.bCharWhp n_max :=
    (min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)
  let toW₁ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨_, inCub_lt_two_pow_w0Whp hb hs5 s0 u⟩
  let W₁ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := S.image toW₁
  have hW₁_card : #W₁ ≤ 8 * n_max := Finset.card_image_le.trans (hS.trans (by omega))
  refine toOuterMeasure_seed_bad_of_goodTop_le W₁ _
    (toOuterMeasure_not_goodTop_single_le hth W₁ hW₁_card) fun α t1 hp _ => ?_
  have hk_ind : 2 * mConc c n_max ≤ kIndepKick n_max := by
    have h20 := mConc_mul_le_kIndepKick hth
    have hL1 : 1 ≤ (slabScale n_max) ^ 6 := one_le_pow₀ (slabScale_pos n_max)
    nlinarith
  have hsalted := BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
    (M_out := SuccinctWhp.bCharWhp n_max) (s_max := 2 ^ SuccinctWhp.bCharWhp n_max) le_rfl hcov_in
    ⟨hp.1, hp.2.mono hk_ind⟩
  let H := fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (z : Fin (2 ^ SuccinctWhp.w0Whp U)) =>
    BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (α, (t1, t2))
      (⟨0, Nat.two_pow_pos _⟩, z)
  have hh_ind : IsKWiseIndependentHash (2 * mConc c n_max) (fun t2 (z : W₁) => H t2 z.val) :=
    hsalted.comp (e := fun z : W₁ => (⟨0, Nat.two_pow_pos _⟩, z))
      (fun _ _ h => (Prod.mk.inj h).2)
  have hFC_le_n :
      Fintype.card (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ≤ n_max := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h4Fδ := four_mul_fac_deltaFac_le n_max
    have h1 : SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max ≤ n_max := by
      rw [mul_assoc]
      omega
    exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans h1
  let P (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max))
      (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) : Prop :=
    #{u ∈ S | facOfSeed0 hs5 s0 u = fc.1.val ∧
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = fc.2.val} ≤
      #{u ∈ S | facOfSeed0 hs5 s0 u = fc.1.val} / cubbiesPerFac n_max + deltaCub n_max + 1 ∧
    #{u ∈ S | facOfSeed0 hs5 s0 u = fc.1.val} / cubbiesPerFac n_max ≤
      #{u ∈ S | facOfSeed0 hs5 s0 u = fc.1.val ∧
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = fc.2.val} +
        deltaCub n_max + 1
  have hfilt : ({t2 | ¬ CubbyConc n_max (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})
      (fun f cl => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val ∧
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val})} :
      Finset _) = ({t2 | ¬ ∀ fc, P t2 fc} : Finset _) :=
    Finset.filter_congr fun _ _ => by simp only [CubbyConc, P, Prod.forall]
  convert dens_not_forall_le_inv hth hFC_le_n P
    (cubbyConc_per_fc_dens_le hth S hS (facOfSeed0 hs5 s0) (facOfSeed0_lt hs5 s0)
      (facOfSeed0_inj hs5 s0) toW₁ (fun _ => rfl) hs0 W₁
      (fun u hu => Finset.mem_image_of_mem toW₁ hu) H hh_ind) using 2
  exact congrArg Finset.dens hfilt

/-- When `w0Whp U < bWhp n_max`, every facility has load at most `1`, so `CubbyConc` holds
vacuously. -/
private theorem cubbyConc_of_w0Whp_lt_bWhp {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hw : SuccinctWhp.w0Whp U < SuccinctWhp.bWhp n_max)
    (S : Finset (Fin U)) (θ : KickSeedPrefix c U n_max 32) :
    CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S) := by
  have hcf_ge : 2 ≤ cubbiesPerFac n_max := by
    have hcf := cubbiesPerFac_bounds hth
    have hL := le_slabScale_of_kickThreshold hth
    have hL6 : 4 ≤ (slabScale n_max) ^ 6 :=
      (by decide : 4 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left (by omega) 6)
    omega
  intro f cl
  have hwu (u : Fin U) : u.val < 2 ^ SuccinctWhp.bWhp n_max :=
    u.isLt.trans_le ((Nat.le_pow_clog Nat.one_lt_two U).trans
      ((Nat.pow_le_pow_right two_pos (le_max_right 1 _)).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two hw).le))
  have hfac_inj : ∀ u₁ u₂ : Fin U,
      (encodeKey c U n_max θ u₁).fac = (encodeKey c U n_max θ u₂).fac → u₁ = u₂ := by
    intro u₁ u₂ heq
    have henc (u : Fin U) :
        (encodeKey c U n_max θ u).fac = u.val ^^^ evalFacSeed c U n_max θ 0 := by
      unfold encodeKey
      dsimp only
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hwu u),
        Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hwu u)]
    rw [henc u₁, henc u₂] at heq
    have hval := congrArg (· ^^^ evalFacSeed c U n_max θ 0) heq
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hval
    exact Fin.ext hval
  have hfac_le1 : facLoad c U n_max θ S f ≤ 1 := by
    unfold facLoad
    exact Finset.card_le_one.mpr fun a ha b hb =>
      hfac_inj a b ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hcub_le1 : cubbyLoad c U n_max θ S f cl ≤ 1 :=
    (Finset.card_le_card fun _ hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩).trans
        hfac_le1
  have hdiv0 : facLoad c U n_max θ S f / cubbiesPerFac n_max = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt hfac_le1 hcf_ge)
  omega

/-- **High-probability bound on the joint event `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`)**:
for `kickThreshold c ≤ n_max` and any `S : Finset (Fin U)` with `#S ≤ n_max`, the joint event that
`FacConc n_max #S (facLoad c U n_max θ S)` holds while
`CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)` fails has probability at most
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` under a uniformly random
`KickSeedPrefix c U n_max 32`. -/
theorem toOuterMeasure_facConc_and_not_cubbyConc_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
        ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hm_ge := log_ge_of_kickThreshold hth
  have hb_ge : 16 ≤ SuccinctWhp.bCharWhp n_max := by
    unfold SuccinctWhp.bCharWhp
    omega
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max :=
    (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
  by_cases hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U
  · rw [cubbyConc_proj_eq hth hb hs5 S, ← PMF.uniformOfFintype_prod]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s0 => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hs0 : FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})
    · exact le_trans (MeasureTheory.measure_mono fun _ h => h.2)
        (cubbyConc_cond_seed1_le hth hb hs5 S hS s0 hs0)
    · refine le_trans (MeasureTheory.measure_mono (t := ∅) ?_) (by
        rw [MeasureTheory.measure_empty]
        exact zero_le)
      exact fun _ h => (hs0 h.1).elim
  · have hw : SuccinctWhp.w0Whp U < SuccinctWhp.bWhp n_max := lt_of_not_ge hb
    have hempty : {θ : KickSeedPrefix c U n_max 32 |
        FacConc n_max #S (facLoad c U n_max θ S) ∧
          ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _
      exact cubbyConc_of_w0Whp_lt_bWhp hth hw S θ
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

/-- Under `FacConc` and `CubbyConc` on `S` (`#S ≤ n_max`), every cubby `(f, cl)` receives at most
`3 * cubbySize n_max` items. -/
theorem cubbyLoad_le_three_of_conc {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) (hS : #S ≤ n_max)
    (hfac : FacConc n_max #S (facLoad c U n_max θ S))
    (hcub : CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    cubbyLoad c U n_max θ S f cl ≤ 3 * cubbySize n_max := by
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  have hcf_lo := cubbiesPerFac_bounds hth
  have hL := le_slabScale_of_kickThreshold hth
  have hK_eq : cubbySize n_max = (slabScale n_max) ^ 6 := cubbySize_eq_slabScale_pow n_max
  have hf1 : facLoad c U n_max θ S f ≤
      n_max / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 := by
    have hdiv := Nat.div_le_div_right (c := SuccinctWhp.numBucketsWhp n_max) hS
    exact (hfac f).1.trans (by omega)
  have hcf_rem : n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max <
      cubbiesPerFac n_max * cubbySize n_max + cubbySize n_max := by
    have hK_pos : 0 < cubbySize n_max := Nat.two_pow_pos _
    have hrem := Nat.div_add_mod
      (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) (cubbySize n_max)
    have hlt := Nat.mod_lt
      (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) hK_pos
    have hcf_def : (n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max) /
        cubbySize n_max = cubbiesPerFac n_max := rfl
    rw [hcf_def, Nat.mul_comm (cubbySize n_max)] at hrem
    omega
  have hδ_ub := (deltaFac_bounds hth).2
  have h24_mul : 24 * (slabScale n_max) ^ 10 ≤ (slabScale n_max) ^ 12 := by
    have hL2 : 24 ≤ (slabScale n_max) ^ 2 :=
      (by omega : 24 ≤ slabScale n_max).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    calc 24 * (slabScale n_max) ^ 10 ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 10 :=
          Nat.mul_le_mul_right _ hL2
      _ = (slabScale n_max) ^ 12 := by ring
  have h12 : (slabScale n_max) ^ 12 ≤ 2 * (cubbiesPerFac n_max * cubbySize n_max) := by
    rw [hK_eq]
    have h2cf : (slabScale n_max) ^ 6 ≤ 2 * cubbiesPerFac n_max := by omega
    calc (slabScale n_max) ^ 12 = (slabScale n_max) ^ 6 * (slabScale n_max) ^ 6 := by ring
      _ ≤ 2 * cubbiesPerFac n_max * (slabScale n_max) ^ 6 := Nat.mul_le_mul_right _ h2cf
      _ = 2 * (cubbiesPerFac n_max * (slabScale n_max) ^ 6) := by ring
  have hK_le_L10 : cubbySize n_max ≤ (slabScale n_max) ^ 10 := by
    rw [hK_eq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hL10_pos : 1 ≤ (slabScale n_max) ^ 10 := one_le_pow₀ (by omega)
  have hstep : facLoad c U n_max θ S f ≤
      cubbiesPerFac n_max * cubbySize n_max + 12 * (slabScale n_max) ^ 10 := by omega
  have h12_le : 12 * (slabScale n_max) ^ 10 ≤ cubbiesPerFac n_max * cubbySize n_max := by omega
  have hf_le : facLoad c U n_max θ S f ≤ cubbiesPerFac n_max * (2 * cubbySize n_max) := by
    linarith [hstep, h12_le]
  have hdiv : facLoad c U n_max θ S f / cubbiesPerFac n_max ≤ 2 * cubbySize n_max :=
    (Nat.div_le_iff_le_mul_add_pred hcf_pos).mpr (hf_le.trans (Nat.le_add_right _ _))
  have hdel_le : deltaCub n_max + 1 ≤ cubbySize n_max := by
    unfold deltaCub
    rw [hK_eq]
    have hL4 : (slabScale n_max) ^ 4 / 64 + 1 ≤ (slabScale n_max) ^ 4 := by
      have : 64 ≤ (slabScale n_max) ^ 4 :=
        (by omega : 64 ≤ slabScale n_max).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
      omega
    exact hL4.trans (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6))
  have hc := (hcub f cl).1
  omega

private theorem cubbyLoad_le_six_of_split {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) {Z_pot Z_a Z_b : Finset (Fin U)}
    (hunion : Z_pot ⊆ Z_a ∪ Z_b) (hZa : #Z_a ≤ n_max) (hZb : #Z_b ≤ n_max)
    (h1 : FacConc n_max #Z_a (facLoad c U n_max θ Z_a))
    (h2 : CubbyConc n_max (facLoad c U n_max θ Z_a) (cubbyLoad c U n_max θ Z_a))
    (h3 : FacConc n_max #Z_b (facLoad c U n_max θ Z_b))
    (h4 : CubbyConc n_max (facLoad c U n_max θ Z_b) (cubbyLoad c U n_max θ Z_b))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max := by
  have ha := cubbyLoad_le_three_of_conc hth θ Z_a hZa h1 h2 f cl
  have hb := cubbyLoad_le_three_of_conc hth θ Z_b hZb h3 h4 f cl
  have hle_ab : cubbyLoad c U n_max θ Z_pot f cl ≤
      cubbyLoad c U n_max θ Z_a f cl + cubbyLoad c U n_max θ Z_b f cl := by
    unfold cubbyLoad
    calc #{u ∈ Z_pot | (encodeKey c U n_max θ u).fac = f.val ∧
            (encodeKey c U n_max θ u).cLocal = cl.val}
        ≤ #{u ∈ Z_a ∪ Z_b | (encodeKey c U n_max θ u).fac = f.val ∧
            (encodeKey c U n_max θ u).cLocal = cl.val} :=
          Finset.card_le_card (Finset.filter_subset_filter _ hunion)
      _ = #({u ∈ Z_a | _} ∪ {u ∈ Z_b | _}) := by rw [Finset.filter_union]
      _ ≤ _ := Finset.card_union_le _ _
  omega

/-- **High-probability `6 * cubbySize` load bound for any `#Z_pot ≤ 2 * n_max`**:
splitting `Z_pot` into two halves of size at most `n_max`, every cubby `(f, cl)` receives at
most `6 * cubbySize n_max` items outside probability `1 / (16 * n_max ^ (SuccinctWhp.cEff c + 3))`.
-/
theorem toOuterMeasure_cubbyLoad_gt_six_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let L_pot := Z_pot.toList
  let Z_a : Finset (Fin U) := (L_pot.take n_max).toFinset
  let Z_b : Finset (Fin U) := (L_pot.drop n_max).toFinset
  have hlen_L : L_pot.length ≤ 2 * n_max := Z_pot.length_toList.trans_le hZ
  have hZa : #Z_a ≤ n_max := (List.toFinset_card_le _).trans (List.length_take_le _ _)
  have hZb : #Z_b ≤ n_max := (List.toFinset_card_le _).trans (by
    rw [List.length_drop]
    omega)
  have hunion : Z_pot ⊆ Z_a ∪ Z_b := fun u hu => by
    have hm : u ∈ L_pot := Finset.mem_toList.mpr hu
    rw [← List.take_append_drop n_max L_pot, List.mem_append] at hm
    exact hm.elim (fun h1 => Finset.mem_union_left _ (List.mem_toFinset.mpr h1))
      (fun h2 => Finset.mem_union_right _ (List.mem_toFinset.mpr h2))
  let E1 := {θ : KickSeedPrefix c U n_max 32 | ¬ FacConc n_max #Z_a (facLoad c U n_max θ Z_a)}
  let E2 := {θ : KickSeedPrefix c U n_max 32 | FacConc n_max #Z_a (facLoad c U n_max θ Z_a) ∧
    ¬ CubbyConc n_max (facLoad c U n_max θ Z_a) (cubbyLoad c U n_max θ Z_a)}
  let E3 := {θ : KickSeedPrefix c U n_max 32 | ¬ FacConc n_max #Z_b (facLoad c U n_max θ Z_b)}
  let E4 := {θ : KickSeedPrefix c U n_max 32 | FacConc n_max #Z_b (facLoad c U n_max θ Z_b) ∧
    ¬ CubbyConc n_max (facLoad c U n_max θ Z_b) (cubbyLoad c U n_max θ Z_b)}
  have hsub : {θ | ¬ ∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max} ⊆
      E1 ∪ E2 ∪ E3 ∪ E4 := fun θ hbad => by
    by_cases h1 : FacConc n_max #Z_a (facLoad c U n_max θ Z_a)
    · by_cases h2 : CubbyConc n_max (facLoad c U n_max θ Z_a) (cubbyLoad c U n_max θ Z_a)
      · by_cases h3 : FacConc n_max #Z_b (facLoad c U n_max θ Z_b)
        · by_cases h4 : CubbyConc n_max (facLoad c U n_max θ Z_b) (cubbyLoad c U n_max θ Z_b)
          · exact False.elim (hbad fun f cl =>
              cubbyLoad_le_six_of_split hth θ hunion hZa hZb h1 h2 h3 h4 f cl)
          · exact Or.inr ⟨h3, h4⟩
        · exact Or.inl (Or.inr h3)
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    · exact Or.inl (Or.inl (Or.inl h1))
  let D := (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)
  have h64 : 1 / (64 * D) + 1 / (64 * D) + 1 / (64 * D) + 1 / (64 * D) = 1 / (16 * D) := by
    rw [show (64 : ℝ≥0∞) * D = 2 * (32 * D) by ring, one_div_two_mul_add_self,
      show (32 : ℝ≥0∞) * D = 2 * (16 * D) by ring, add_assoc, one_div_two_mul_add_self,
      one_div_two_mul_add_self]
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans ?_
  calc _ ≤ _ := MeasureTheory.measure_union_le _ _
    _ ≤ _ := add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl) le_rfl
    _ ≤ 1 / (64 * D) + 1 / (64 * D) + 1 / (64 * D) + 1 / (64 * D) :=
        add_le_add (add_le_add (add_le_add (toOuterMeasure_not_facConc_le hth Z_a hZa)
          (toOuterMeasure_facConc_and_not_cubbyConc_le hth Z_a hZa))
          (toOuterMeasure_not_facConc_le hth Z_b hZb))
          (toOuterMeasure_facConc_and_not_cubbyConc_le hth Z_b hZb)
    _ = 1 / (16 * D) := h64

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
