/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Stretch
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Finset.Image

/-!
# Concrete hybrid step, zero-expansion boundary, and exhaustive breaks for PRG stretch

Concrete finite-resource properties for polynomial PRG stretch `Cslib.Crypto.PRGStretch.stretch`
([Barak2016PRG], Chapter 3):

* **Zero-expansion boundary (`PRGStretch.indistinguishableWithin_stretch_zero`)**: at any parameter
  `n` with `count n = 0`, `stretch generator count` has distinguishing advantage `0` against
  `uniformList n` over arbitrary resource predicates `{Within}`.
* **Exhaustive seed-range lower bound (`PRGStretch.exhaustiveSeedDistinguisher`,
  `PRGStretch.exhaustiveSeedDistinguisher_advantage_ge`)**: for every deterministic `generator` and
  `count`, checking whether `word` lies in `{iterate generator n (count n) s | s ∈ {0,1}ⁿ}` achieves
  distinguishing advantage at least `1 - (2 : ℝ≥0)⁻¹ ^ count n` (at least `2⁻¹` whenever
  `1 ≤ count n`), proving concretely why computational bounds on `{Within}` are unavoidable for
  positive stretch.
* **Concrete-to-asymptotic recovery (`PseudorandomGenerator.of_indistinguishableWithin`)**: lift any
  concrete `Game.IndistinguishableWithin` bound for `generatorEnsemble generator` against
  `uniformList ∘ length` along a `PolyResource` schedule class directly to `PseudorandomGenerator`.
* **Conditional hybrid step (`PRGStretch.indistinguishableWithin_stretch_of_reduction_within`)**:
  parameterized over arbitrary `{TargetWithin}` and `{SourceWithin}` with explicit `hwithin`, giving
  the unified linear loss factor `(2 * count n : ℕ)` across all `count : ℕ → ℕ` (including exact
  `0` at `count n = 0`, without a separate `0 < count n` side condition).

Note on `#5285`: `PRGStretch.indistinguishableWithin_stretch_of_reduction_within` is a conditional
algebraic hybrid step lifting `PRGStretch.advantage_le` into `Game.IndistinguishableWithin`, with
no machine halting-time or finite-control description-size certificate (`#4088`, `#5285`).

## Main definitions

* `Cslib.Crypto.PRGStretch.exhaustiveSeedDistinguisher`: non-uniform exhaustive seed-range
  distinguisher against `stretch generator count`.

## Main results

* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch_zero`: exact zero-expansion boundary.
* `Cslib.Crypto.PRGStretch.exhaustiveSeedDistinguisher_advantage_ge`,
  `Cslib.Crypto.PRGStretch.not_indistinguishableWithin_of_exhaustiveSeed`: concrete positive-stretch
  lower bound `1 - (2 : ℝ≥0)⁻¹ ^ count n` and refutation of `Game.IndistinguishableWithin`.
* `Cslib.Crypto.PseudorandomGenerator.of_indistinguishableWithin`: concrete-to-asymptotic PRG
  recovery.
* `Cslib.Crypto.PRGStretch.indistinguishableWithin_stretch_of_reduction_within`: polymorphic
  conditional `Game.IndistinguishableWithin` hybrid step (`#4088`, `#5285`).

## References

* [B. Barak, *Pseudorandomness*, CS 127][Barak2016PRG], Chapter 3 (length extension for PRGs).
-/

public section

namespace Cslib.Crypto

open Probability BitString Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete-to-asymptotic recovery for `PseudorandomGenerator` -/

/-- Recover asymptotic `PseudorandomGenerator generator length` from a concrete
`Game.IndistinguishableWithin` bound along any polynomial resource schedule class `PolyResource`.
-/
theorem PseudorandomGenerator.of_indistinguishableWithin {Resource : Type*}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hpoly : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ seed : List Bool, (generator seed).length = length seed.length)
    (hstretch : ∀ n, n < length n)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (PolyResource : (ℕ → Resource) → Prop)
    (hind : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame generator A n))
      (fun A n => ProbComp.eval (prgIdealGame length A n))
      Within ε)
    (hsched : ∀ adversary : Distinguisher, IsPPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    PseudorandomGenerator generator length :=
  PseudorandomGenerator.of_indistinguishable hpoly hlen hstretch fun adv hadv => by
    have hcomp := (Game.IndistinguishableWithin.indistinguishable PolyResource hind hsched hneg)
      adv hadv
    simpa only [eval_prgRealGame, eval_prgIdealGame] using hcomp

namespace PRGStretch

/-! ### Zero-expansion boundary and exhaustive seed-range lower bound -/

/-- At any security parameter `n` where `count n = 0`, `stretch generator count` equals the identity
on `n`-bit seeds, so every distinguisher has exact `0` advantage against `uniformList n`. -/
theorem indistinguishableWithin_stretch_zero {Resource : Type*}
    (generator : List Bool → List Bool) {count : ℕ → ℕ} (hzero : ∀ n, count n = 0)
    (Within : ℕ → Resource → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame (stretch generator count) A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => n + count n) A n))
      Within (fun _ _ => 0) := by
  intro n _ adversary _
  simp only [eval_prgRealGame, eval_prgIdealGame, distinguishingGame_eq_bind,
    PMF.monad_bind_eq_bind]
  rw [← hybrid_zero generator count n]
  have hreal : hybrid generator n (count n) 0 = BitString.uniformList (n + count n) := by
    unfold hybrid PRGStretch.iterate
    simp only [hzero n, Nat.sub_zero, Function.iterate_zero, Nat.add_zero]
    exact PMF.map_id _
  simp [hreal]

/-- Exhaustive seed-range distinguisher testing whether a candidate `word` belongs to the image of
`BitString n` under `iterate generator n (count n)`. -/
@[expose] noncomputable def exhaustiveSeedDistinguisher (generator : List Bool → List Bool)
    (count : ℕ → ℕ) : Distinguisher := fun n word =>
  pure (decide (∃ s : BitString n, iterate generator n (count n) (List.ofFn s) = word))

/-- For every deterministic `generator` and expansion `count`, `exhaustiveSeedDistinguisher`
achieves distinguishing advantage at least `1 - (2 : ℝ≥0)⁻¹ ^ count n` at parameter `n` (at least
`2⁻¹` whenever `1 ≤ count n`), showing unconditionally why computational bounds on `{Within}` are
needed for positive stretch. -/
theorem exhaustiveSeedDistinguisher_advantage_ge (generator : List Bool → List Bool)
    (count : ℕ → ℕ) (n : ℕ) :
    (1 : ℝ≥0) - ((2 : ℝ≥0)⁻¹) ^ count n ≤ Game.advantage
      (ProbComp.eval (prgRealGame (stretch generator count)
        (exhaustiveSeedDistinguisher generator count) n))
      (ProbComp.eval (prgIdealGame (fun m => m + count m)
        (exhaustiveSeedDistinguisher generator count) n)) := by
  classical
  let img : Finset (List Bool) :=
    (Finset.univ : Finset (BitString n)).image fun s => iterate generator n (count n) (List.ofFn s)
  have hreal : ProbComp.eval (prgRealGame (stretch generator count)
      (exhaustiveSeedDistinguisher generator count) n) = PMF.pure true := by
    simp only [eval_prgRealGame, distinguishingGame_eq_bind, generatorEnsemble, PMF.bind_map,
      Function.comp_def, exhaustiveSeedDistinguisher, ProbComp.eval_pure, PMF.monad_bind_eq_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    have hlen := BitString.length_of_mem_support_uniformList hseed
    have hex : ∃ t : BitString n, iterate generator n (count n) (List.ofFn t) =
        stretch generator count seed :=
      ⟨BitString.ofList n seed, by simp [stretch, hlen, BitString.ofFn_ofList hlen]⟩
    simp [hex]
  have hideal_true : (ProbComp.eval (prgIdealGame (fun m => m + count m)
      (exhaustiveSeedDistinguisher generator count) n)) true ≤
      ((2 : ℕ) ^ n : ENNReal) * ((1 : ENNReal) / (2 : ℕ) ^ (n + count n)) := by
    have heq : (ProbComp.eval (prgIdealGame (fun m => m + count m)
        (exhaustiveSeedDistinguisher generator count) n)) true =
        (BitString.uniformList (n + count n)).toOuterMeasure (img : Set (List Bool)) := by
      rw [eval_prgIdealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
      simp only [exhaustiveSeedDistinguisher, ProbComp.eval_pure]
      rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun word => ?_
      by_cases hmem : word ∈ img
      · have hex : ∃ s : BitString n, iterate generator n (count n) (List.ofFn s) = word := by
          simpa [img] using hmem
        simp [Set.indicator_of_mem hmem, hex]
      · have hex : ¬ ∃ s : BitString n, iterate generator n (count n) (List.ofFn s) = word := by
          simpa [img] using hmem
        simp [Set.indicator_of_notMem hmem, hex]
    rw [heq]
    refine (BitString.toOuterMeasure_uniformList_finset_le (n + count n) img).trans ?_
    have hcard : img.card ≤ 2 ^ n :=
      (Finset.card_image_le).trans (by simp [BitString])
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
  have hideal_nn : Game.succProbability (ProbComp.eval (prgIdealGame (fun m => m + count m)
      (exhaustiveSeedDistinguisher generator count) n)) ≤ ((2 : ℝ≥0)⁻¹) ^ count n := by
    have hpow : ((2 : ℕ) ^ n : ENNReal) * ((1 : ENNReal) / (2 : ℕ) ^ (n + count n)) =
        ((((2 : ℝ≥0)⁻¹ ^ count n : ℝ≥0) : ENNReal)) := by
      have hne : (2 : ENNReal) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      have htop : (2 : ENNReal) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      calc ((2 : ℕ) ^ n : ENNReal) * ((1 : ENNReal) / (2 : ℕ) ^ (n + count n))
          = (2 : ENNReal) ^ n * ((2 : ENNReal) ^ n * (2 : ENNReal) ^ count n)⁻¹ := by
            rw [pow_add, one_div]; push_cast; rfl
        _ = (2 : ENNReal) ^ n * ((2 : ENNReal) ^ n)⁻¹ * ((2 : ENNReal) ^ count n)⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl hne) (Or.inl htop), mul_assoc]
        _ = ((2 : ENNReal) ^ count n)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hne htop, one_mul]
        _ = ((((2 : ℝ≥0)⁻¹ ^ count n : ℝ≥0) : ENNReal)) := by
            rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, ENNReal.inv_pow]
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (hideal_true.trans_eq hpow)).trans_eq
      (ENNReal.toNNReal_coe _)
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hideal_nn 1

/-- No concrete `Game.IndistinguishableWithin` bound `ε n r < 1 - (2 : ℝ≥0)⁻¹ ^ count n` can hold
against a predicate admitting `exhaustiveSeedDistinguisher generator count` at `(n, r)`. -/
theorem not_indistinguishableWithin_of_exhaustiveSeed {Resource : Type*}
    (generator : List Bool → List Bool) (count : ℕ → ℕ)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (exhaustiveSeedDistinguisher generator count))
    (hε : ε n r < 1 - ((2 : ℝ≥0)⁻¹) ^ count n) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prgRealGame (stretch generator count) A m))
        (fun A m => ProbComp.eval (prgIdealGame (fun m => m + count m) A m))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (exhaustiveSeedDistinguisher generator count) hadmit
    (lt_of_lt_of_le hε (exhaustiveSeedDistinguisher_advantage_ge generator count n))

/-! ### Conditional polynomial-stretch hybrid step in `Game.IndistinguishableWithin` -/

/-- **Conditional concrete PRG polynomial-stretch hybrid step** ([Barak2016PRG], Chapter 3) over
arbitrary resource predicates `{TargetWithin}` and `{SourceWithin}`: for every `count : ℕ → ℕ`,
if one-bit expansion `generator` satisfies `Game.IndistinguishableWithin` under `SourceWithin` with
error `ε` and `reduction generator count` maps `TargetWithin n r` into
`SourceWithin n (mapRes n r)`,
then `stretch generator count` satisfies `Game.IndistinguishableWithin` under `TargetWithin` with
bound `(2 * count n : ℕ) * ε n (mapRes n r)` (which vanishes identically when `count n = 0`).

Note on `#5285`: this helper adds no machine halting-time or finite-control description-size
certificate for `reduction generator count`, and does not yield an asymptotic reduction if
instantiated with size-unbounded computational predicates. -/
theorem indistinguishableWithin_stretch_of_reduction_within
    {TargetResource SourceResource : Type*}
    {generator : List Bool → List Bool} (count : ℕ → ℕ)
    {TargetWithin : ℕ → TargetResource → Distinguisher → Prop}
    {SourceWithin : ℕ → SourceResource → Distinguisher → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prgRealGame generator B n))
      (fun B n => ProbComp.eval (prgIdealGame (fun n => n + 1) B n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) (reduction generator count adversary)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame (stretch generator count) A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => n + count n) A n))
      TargetWithin (fun n r => ((2 * count n : ℕ) : ℝ≥0) * ε n (mapRes n r)) := by
  simpa only [add_zero] using
    Game.IndistinguishableWithin.of_reduction hPRG (reduction generator count) mapRes
      (fun n _ => ((2 * count n : ℕ) : ℝ≥0)) (fun _ _ => 0) hwithin
      fun n _ adversary _ => by
        by_cases hpos : 0 < count n
        · simpa only [add_zero] using advantage_le generator count adversary n hpos
        · have hcz : count n = 0 := Nat.eq_zero_of_not_pos hpos
          simp only [eval_prgRealGame, eval_prgIdealGame, distinguishingGame_eq_bind,
            PMF.monad_bind_eq_bind]
          rw [← hybrid_zero generator count n]
          have hreal : hybrid generator n (count n) 0 = BitString.uniformList (n + count n) := by
            unfold hybrid PRGStretch.iterate
            simp only [hcz, Nat.sub_zero, Function.iterate_zero, Nat.add_zero]
            exact PMF.map_id _
          simp [hreal]

end PRGStretch

end Cslib.Crypto
