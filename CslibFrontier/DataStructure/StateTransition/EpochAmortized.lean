/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.ENNReal.Basic
import CslibFrontier.Probability.Option
import Mathlib.Tactic.Ring

/-!
# Epoch-bounded randomized amortized composition

Lyapunov potential analysis for randomized data structures whose machine configurations carry a
seed bounded in density relative to a reference distribution, split into per-epoch sub-probability
pieces with reactive re-seeding on rare bad seeds and proactive rebuilds at the epoch cap.

## Main definitions

* `Cslib.DataStructure.EpochModel`: seed law, density slack, epoch capacity, and invariants.
* `Cslib.DataStructure.epochUpdateCharge`: amortized update charge `2 * F + 3 * R`.
* `Cslib.DataStructure.EpochModel.EpochPiece`: sub-probability piece with phantom credit.
* `Cslib.DataStructure.EpochModel.EpochEnsemble`: countable ensemble decomposing a distribution.
* `Cslib.DataStructure.EpochAdvance`: single-step amortized obligation along an execution relation.

## Main results

* `Cslib.DataStructure.EpochModel.EpochPiece.reactiveMass_mul_two_cap_le`: bad-seed bound on
  reactive mass.
* `Cslib.DataStructure.EpochModel.EpochEnsemble.step_preserve`,
  `Cslib.DataStructure.EpochModel.EpochEnsemble.step_preserve_of_bound`: seed-preserving queries.
* `Cslib.DataStructure.EpochModel.EpochEnsemble.step_update`: fast/reactive and proactive updates.
* `Cslib.DataStructure.epochAmortizedSequence`,
  `Cslib.DataStructure.epochAmortizedSequence_fromFresh`: telescoping along operation lists.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*, Chapter 17][CLRS2009].
* [Mitzenmacher and Upfal, *Probability and Computing*, Section 2.1][MitzenmacherUpfal2017].
* [Bender, Farach-Colton, Kuszmaul, Kuszmaul and Liu, *On the Optimal Time/Space Tradeoff for
  Hash Tables*, Sections 5.1–5.3][BenderFarachColtonKuszmaulKuszmaulLiu2022].
-/

public section
namespace Cslib.DataStructure
open scoped ENNReal
universe u v w s e

/-- Abstract model for epoch-bounded randomized amortization over machine states `Machine`
carrying seeds in `Seed` with reference distribution `seedLaw` and density slack `seedSlack`. -/
structure EpochModel (State : Type u) (Machine : Type w) (Seed : Type s) (Epoch : Type e) where
  /-- Seed extracted from a machine configuration. -/
  seedOf : Machine → Seed
  /-- Reference seed distribution. -/
  seedLaw : PMF Seed
  /-- Multiplicative density slack relative to `seedLaw`. -/
  seedSlack : ℝ≥0∞
  /-- Maximum epoch length before a proactive rebuild. -/
  epochCap : ℕ
  /-- Length of an epoch value. -/
  epochLen : Epoch → ℕ
  /-- Representation invariant indexed by epoch, abstract state, and machine configuration. -/
  pieceInv : Epoch → State → Machine → Prop

/-- Amortized update charge `2 * F + 3 * R` for fast cost `F` and per-epoch rebuild rate `R`. -/
@[expose] noncomputable def epochUpdateCharge (F R : ℝ≥0∞) : ℝ≥0∞ := 2 * F + 3 * R

private theorem tsum_punit_ennreal (f : PUnit.{w + 1} → ℝ≥0∞) :
    (∑' i, f i) = f PUnit.unit :=
  tsum_eq_single PUnit.unit fun i hi => by
    cases i
    exact absurd rfl hi

section Model
variable {State : Type u} {Machine : Type w} {Seed : Type s} {Epoch : Type e}

namespace EpochModel
variable (M : EpochModel State Machine Seed Epoch)

/-- A distribution on machine configurations has its seed density bounded by `M.seedSlack` times
`M.seedLaw`. -/
@[expose] def SeedBounded (μ : PMF Machine) : Prop :=
  ∀ θ, (μ.map M.seedOf) θ ≤ M.seedSlack * M.seedLaw θ

/-- Sub-probability piece at abstract state `st` carrying active mass `mass`, phantom credit
`phantom`, and epoch `epoch` within `M.epochCap`. -/
structure EpochPiece (st : State) : Type (max w e) where
  /-- Sub-probability mass assigned to each machine configuration. -/
  mass : Machine → ℝ≥0∞
  /-- Nonnegative phantom mass slack backing the seed density bound. -/
  phantom : ℝ≥0∞
  /-- Epoch tag of this piece. -/
  epoch : Epoch
  /-- Epoch length is bounded by `M.epochCap`. -/
  len_le : M.epochLen epoch ≤ M.epochCap
  /-- Every configuration with nonzero mass satisfies the model invariant at `epoch` and `st`. -/
  supp_inv : ∀ x, mass x ≠ 0 → M.pieceInv epoch st x
  /-- Fiber-wise seed mass is bounded by `(totalMass + phantom) * M.seedSlack * M.seedLaw θ`. -/
  seed_le : ∀ θ, (∑' x, Set.indicator {x | θ = M.seedOf x} mass x) ≤
    ((∑' x, mass x) + phantom) * (M.seedSlack * M.seedLaw θ)

namespace EpochPiece
variable {M} {st st' : State}

/-- Total active sub-probability mass of a piece. -/
@[expose] noncomputable def totalMass (P : M.EpochPiece st) : ℝ≥0∞ := ∑' x, P.mass x

/-- Lyapunov potential `m * (L * R) + δ * ((epochCap - L) * (2 * (F + R)))` of a piece. -/
@[expose] noncomputable def potential (F R : ℝ≥0∞) (P : M.EpochPiece st) : ℝ≥0∞ :=
  P.totalMass * ((M.epochLen P.epoch : ℝ≥0∞) * R) +
    P.phantom * (((M.epochCap - M.epochLen P.epoch : ℕ) : ℝ≥0∞) * (2 * (F + R)))

/-- Zero-mass piece at epoch `ep`. -/
@[expose] noncomputable def zero (M : EpochModel State Machine Seed Epoch) (st : State) (ep : Epoch)
    (hle : M.epochLen ep ≤ M.epochCap) : M.EpochPiece st where
  mass := fun _ => 0
  phantom := 0
  epoch := ep
  len_le := hle
  supp_inv := fun _ hx => absurd rfl hx
  seed_le := fun _ => by simp

/-- The total mass of `zero` is `0`. -/
@[simp] theorem totalMass_zero {ep hle} : (zero M st ep hle).totalMass = 0 := by
  simp only [totalMass, zero, tsum_zero]

/-- The potential of `zero` is `0`. -/
@[simp] theorem potential_zero {ep hle} (F R : ℝ≥0∞) : (zero M st ep hle).potential F R = 0 := by
  rw [potential, totalMass_zero]
  simp only [zero, zero_mul, add_zero]

/-- Scaled fresh epoch-`0` piece backed by a seed-bounded distribution `μ`. -/
@[expose] noncomputable def ofFreshPMF (M : EpochModel State Machine Seed Epoch) (st : State)
    (wMass : ℝ≥0∞) (μ : PMF Machine) (ep : Epoch) (hlen : M.epochLen ep = 0)
    (hseed : M.SeedBounded μ) (hinv : ∀ y ∈ μ.support, M.pieceInv ep st y) :
    M.EpochPiece st where
  mass := fun x => wMass * μ x
  phantom := 0
  epoch := ep
  len_le := hlen.le.trans (Nat.zero_le _)
  supp_inv := fun x hx => hinv x (by
    rw [PMF.mem_support_iff]
    intro hμ
    exact hx (by simp only [hμ, mul_zero]))
  seed_le := fun θ => by
    classical
    have hind : (∑' x, Set.indicator {x | θ = M.seedOf x} (fun x => wMass * μ x) x) =
        wMass * (μ.map M.seedOf) θ := by
      rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      by_cases hθ : θ = M.seedOf x
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hθ, ↓reduceIte]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hθ, ↓reduceIte, mul_zero]
    have hmass : (∑' x, wMass * μ x) + 0 = wMass := by
      rw [add_zero, ENNReal.tsum_mul_left, μ.tsum_coe, mul_one]
    rw [hind, hmass]
    exact mul_le_mul_right (hseed θ) wMass

/-- The total mass of `ofFreshPMF` equals the scalar weight `wMass`. -/
@[simp] theorem totalMass_ofFreshPMF {wMass μ ep hlen hseed hinv} :
    (ofFreshPMF M st wMass μ ep hlen hseed hinv).totalMass = wMass := by
  simp only [totalMass, ofFreshPMF, ENNReal.tsum_mul_left, μ.tsum_coe, mul_one]

/-- The potential of `ofFreshPMF` is `0`. -/
@[simp] theorem potential_ofFreshPMF {wMass μ ep hlen hseed hinv} (F R : ℝ≥0∞) :
    (ofFreshPMF M st wMass μ ep hlen hseed hinv).potential F R = 0 := by
  simp only [potential, ofFreshPMF, hlen, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]

/-- Push a sub-mass `subMass ≤ P.mass` forward along a seed-preserving kernel `μ`. -/
@[expose] noncomputable def pushforward (P : M.EpochPiece st)
    (subMass : Machine → ℝ≥0∞) (phantom' : ℝ≥0∞) (μ : Machine → PMF Machine)
    (ep' : Epoch) (hlen' : M.epochLen ep' ≤ M.epochCap) (hle : ∀ x, subMass x ≤ P.mass x)
    (hcap : P.totalMass + P.phantom ≤ (∑' x, subMass x) + phantom')
    (hker : ∀ x, subMass x ≠ 0 → ∀ y ∈ (μ x).support,
      M.seedOf y = M.seedOf x ∧ M.pieceInv ep' st' y) : M.EpochPiece st' where
  mass := fun y => ∑' x, subMass x * μ x y
  phantom := phantom'
  epoch := ep'
  len_le := hlen'
  supp_inv := fun y hy => by
    by_contra hnot
    apply hy
    rw [tsum_eq_zero_iff]
    intro x
    by_cases hx : subMass x = 0
    · simp only [hx, zero_mul]
    · have hy0 : μ x y = 0 := by
        by_contra hμ
        exact hnot (hker x hx y ((PMF.mem_support_iff (μ x) y).mpr hμ)).2
      simp only [hy0, mul_zero]
  seed_le := fun θ => by
    classical
    have hsplit : ∀ x y,
        Set.indicator {y | θ = M.seedOf y} (fun y => subMass x * μ x y) y =
        Set.indicator {x | θ = M.seedOf x} subMass x * μ x y := by
      intro x y
      by_cases hx : subMass x = 0
      · simp only [hx, zero_mul, Set.indicator_apply, ite_self]
      · by_cases hy : μ x y = 0
        · simp only [hy, mul_zero, Set.indicator_apply, ite_self]
        · have hs := (hker x hx y ((PMF.mem_support_iff (μ x) y).mpr hy)).1
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, hs]
          split_ifs <;> simp
    have hind : (∑' y, Set.indicator {y | θ = M.seedOf y} (fun y => ∑' x, subMass x * μ x y) y) =
        ∑' x, Set.indicator {x | θ = M.seedOf x} subMass x := by
      trans ∑' y, ∑' x, Set.indicator {y | θ = M.seedOf y} (fun y => subMass x * μ x y) y
      · refine tsum_congr fun y => ?_
        by_cases hθ : θ = M.seedOf y
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hθ, ↓reduceIte]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hθ, ↓reduceIte, tsum_zero]
      · rw [tsum_comm]
        refine tsum_congr fun x => ?_
        simp_rw [hsplit]
        rw [ENNReal.tsum_mul_left, (μ x).tsum_coe, mul_one]
    have hmass : (∑' y, ∑' x, subMass x * μ x y) = ∑' x, subMass x := by
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      rw [ENNReal.tsum_mul_left, (μ x).tsum_coe, mul_one]
    rw [hind, hmass]
    calc
      (∑' x, Set.indicator {x | θ = M.seedOf x} subMass x)
          ≤ ∑' x, Set.indicator {x | θ = M.seedOf x} P.mass x :=
        tsum_le_tsum fun x => Set.indicator_le_indicator (hle x)
      _ ≤ (P.totalMass + P.phantom) * (M.seedSlack * M.seedLaw θ) := P.seed_le θ
      _ ≤ ((∑' x, subMass x) + phantom') * (M.seedSlack * M.seedLaw θ) :=
        mul_le_mul_left hcap (M.seedSlack * M.seedLaw θ)

/-- The total mass of `pushforward` equals the total pushed-forward `subMass`. -/
@[simp] theorem totalMass_pushforward {st' : State} {P : M.EpochPiece st}
    {subMass phantom' μ ep' hlen' hle hcap hker} :
    (P.pushforward (st' := st') subMass phantom' μ ep' hlen' hle hcap hker).totalMass =
      ∑' x, subMass x := by
  simp only [totalMass, pushforward]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, (μ x).tsum_coe, mul_one]

private theorem tsum_fiber_eq (f : Machine → ℝ≥0∞) (g : Seed → ℝ≥0∞) :
    (∑' x, f x * g (M.seedOf x)) =
      ∑' θ, (∑' x, Set.indicator {x | θ = M.seedOf x} f x) * g θ := by
  classical
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (M.seedOf x) (fun θ hθ => by
    have hne : x ∉ {x | θ = M.seedOf x} := fun h => hθ (Set.mem_ofPred_eq.mp h)
    simp only [Set.indicator_of_notMem hne, zero_mul])]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ↓reduceIte]

/-- Integrating any seed-valued function `g ∘ M.seedOf` against `P.mass` is bounded by
`(P.totalMass + P.phantom) * M.seedSlack` times the expectation of `g` under `M.seedLaw`. -/
theorem tsum_mul_seedFun_le (P : M.EpochPiece st) (g : Seed → ℝ≥0∞) :
    (∑' x, P.mass x * g (M.seedOf x)) ≤
      (P.totalMass + P.phantom) * (M.seedSlack * ∑' θ, M.seedLaw θ * g θ) := by
  rw [tsum_fiber_eq]
  calc
    (∑' θ, (∑' x, Set.indicator {x | θ = M.seedOf x} P.mass x) * g θ)
        ≤ ∑' θ, ((P.totalMass + P.phantom) * (M.seedSlack * M.seedLaw θ)) * g θ :=
      tsum_le_tsum fun θ => mul_le_mul_left (P.seed_le θ) (g θ)
    _ = (P.totalMass + P.phantom) * (M.seedSlack * ∑' θ, M.seedLaw θ * g θ) := by
      simp_rw [mul_assoc, ENNReal.tsum_mul_left]

/-- Mass of a piece falling into a bad seed set `bad` is bounded by
`(P.totalMass + P.phantom) * (M.seedSlack * M.seedLaw.toOuterMeasure bad)`. -/
theorem tsum_indicator_badSeed_le (P : M.EpochPiece st) (bad : Set Seed) :
    (∑' x, Set.indicator {x | M.seedOf x ∈ bad} P.mass x) ≤
      (P.totalMass + P.phantom) * (M.seedSlack * M.seedLaw.toOuterMeasure bad) := by
  classical
  have h1 : (∑' x, Set.indicator {x | M.seedOf x ∈ bad} P.mass x) =
      ∑' x, P.mass x * Set.indicator bad (fun _ => 1) (M.seedOf x) := by
    refine tsum_congr fun x => ?_
    by_cases hx : M.seedOf x ∈ bad
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ↓reduceIte, mul_one]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ↓reduceIte, mul_zero]
  have h2 : (∑' θ, M.seedLaw θ * Set.indicator bad (fun _ => 1) θ) =
      M.seedLaw.toOuterMeasure bad := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun θ => ?_
    by_cases hθ : θ ∈ bad
    · simp only [Set.indicator_of_mem hθ, mul_one]
    · simp only [Set.indicator_of_notMem hθ, mul_zero]
  rw [h1, ← h2]
  exact P.tsum_mul_seedFun_le (Set.indicator bad fun _ => 1)

/-- When the bad-seed probability is at most `1 / (M.seedSlack * (2 * M.epochCap))`, the reactive
mass outside `fastSet` satisfies `reactiveMass * (2 * M.epochCap) ≤ P.totalMass + P.phantom`. -/
theorem reactiveMass_mul_two_cap_le (P : M.EpochPiece st) {fastSet : Set Machine} {bad : Set Seed}
    (hbad : ∀ x, P.mass x ≠ 0 → x ∉ fastSet → M.seedOf x ∈ bad)
    (hprob : M.seedSlack * M.seedLaw.toOuterMeasure bad * ((2 * M.epochCap : ℕ) : ℝ≥0∞) ≤ 1) :
    (∑' x, Set.indicator fastSetᶜ P.mass x) * ((2 * M.epochCap : ℕ) : ℝ≥0∞) ≤
      P.totalMass + P.phantom := by
  classical
  have hle_bad : (∑' x, Set.indicator fastSetᶜ P.mass x) ≤
      ∑' x, Set.indicator {x | M.seedOf x ∈ bad} P.mass x := by
    refine tsum_le_tsum fun x => ?_
    by_cases hfx : x ∈ fastSet
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hfx), zero_le]
    · by_cases hx : P.mass x = 0
      · rw [Set.indicator_apply, Set.indicator_apply, hx]
        split_ifs <;> rfl
      · have hxb : x ∈ {x | M.seedOf x ∈ bad} := hbad x hx hfx
        rw [Set.indicator_of_mem (Set.mem_compl hfx), Set.indicator_of_mem hxb]
  calc
    (∑' x, Set.indicator fastSetᶜ P.mass x) * ((2 * M.epochCap : ℕ) : ℝ≥0∞)
        ≤ (∑' x, Set.indicator {x | M.seedOf x ∈ bad} P.mass x) *
          ((2 * M.epochCap : ℕ) : ℝ≥0∞) :=
      mul_le_mul_left hle_bad ((2 * M.epochCap : ℕ) : ℝ≥0∞)
    _ ≤ ((P.totalMass + P.phantom) * (M.seedSlack * M.seedLaw.toOuterMeasure bad)) *
          ((2 * M.epochCap : ℕ) : ℝ≥0∞) :=
      mul_le_mul_left (P.tsum_indicator_badSeed_le bad) ((2 * M.epochCap : ℕ) : ℝ≥0∞)
    _ = (P.totalMass + P.phantom) *
          (M.seedSlack * M.seedLaw.toOuterMeasure bad * ((2 * M.epochCap : ℕ) : ℝ≥0∞)) := by
      rw [mul_assoc]
    _ ≤ (P.totalMass + P.phantom) * 1 := mul_le_mul_right hprob (P.totalMass + P.phantom)
    _ = P.totalMass + P.phantom := mul_one _

/-- Fast/reactive step specification for a piece below `M.epochCap`: configurations in `fastSet`
preserve their seed and advance to `ep_fast`, while configurations outside `fastSet` are re-seeded
into fresh epoch-`0` distributions, with bounded expected cost and reactive mass. -/
@[expose] def FastReactiveStep (P : M.EpochPiece st) (st' : State)
    (μ : Machine → PMF Machine) (T : Machine → ℝ≥0∞) (F R : ℝ≥0∞) : Prop :=
  ∃ (fastSet : Set Machine) (ep_fast : Epoch),
    M.epochLen ep_fast = M.epochLen P.epoch + 1 ∧
    (∀ x, P.mass x ≠ 0 → x ∈ fastSet →
      ∀ y ∈ (μ x).support, M.seedOf y = M.seedOf x ∧ M.pieceInv ep_fast st' y) ∧
    (∀ x, P.mass x ≠ 0 → x ∉ fastSet →
      ∃ ep_reh, M.epochLen ep_reh = 0 ∧ M.SeedBounded (μ x) ∧
        ∀ y ∈ (μ x).support, M.pieceInv ep_reh st' y) ∧
    (∑' x, P.mass x * T x) ≤ (P.totalMass + P.phantom) * F +
      (∑' x, Set.indicator fastSetᶜ P.mass x) * ((M.epochCap : ℝ≥0∞) * R) ∧
    (∑' x, Set.indicator fastSetᶜ P.mass x) * ((2 * M.epochCap : ℕ) : ℝ≥0∞) ≤
      P.totalMass + P.phantom

/-- Proactive rebuild specification for a piece at `M.epochCap`: every supported configuration is
re-seeded into a fresh epoch-`0` distribution, paying up to `epochUpdateCharge F R + epochCap * R`.
-/
@[expose] def ProactiveStep (P : M.EpochPiece st) (st' : State)
    (μ : Machine → PMF Machine) (T : Machine → ℝ≥0∞) (F R : ℝ≥0∞) : Prop :=
  (∀ x, P.mass x ≠ 0 →
    ∃ ep_reh, M.epochLen ep_reh = 0 ∧ M.SeedBounded (μ x) ∧
      ∀ y ∈ (μ x).support, M.pieceInv ep_reh st' y) ∧
  (∑' x, P.mass x * T x) ≤ P.totalMass * (epochUpdateCharge F R + (M.epochCap : ℝ≥0∞) * R)

private theorem fastStep_lyapunov_bound (L K : ℕ) (m₁ m₀ δ cost F R : ℝ≥0∞) (hlt : L < K)
    (hcap : m₀ * ((2 * K : ℕ) : ℝ≥0∞) ≤ m₁ + m₀ + δ)
    (hcost : cost ≤ (m₁ + m₀ + δ) * F + m₀ * ((K : ℝ≥0∞) * R)) :
    cost + (m₁ * (((L : ℝ≥0∞) + 1) * R) +
        (δ + m₀) * (((K - (L + 1) : ℕ) : ℝ≥0∞) * (2 * (F + R)))) ≤
      (m₁ + m₀) * epochUpdateCharge F R +
        ((m₁ + m₀) * ((L : ℝ≥0∞) * R) + δ * (((K - L : ℕ) : ℝ≥0∞) * (2 * (F + R)))) := by
  set D := K - (L + 1)
  have hK_eq : K = L + 1 + D := by omega
  have hKL_eq : K - L = D + 1 := by omega
  have hD_le : D ≤ K := Nat.sub_le _ _
  have h34 : (D : ℝ≥0∞) * (2 * F + 3 * R) ≤ ((2 * K : ℕ) : ℝ≥0∞) * (F + 2 * R) := by
    calc
      (D : ℝ≥0∞) * (2 * F + 3 * R) ≤ (K : ℝ≥0∞) * (2 * F + 4 * R) := by
        refine mul_le_mul' (Nat.cast_le.mpr hD_le) ?_
        calc
          2 * F + 3 * R ≤ 2 * F + (3 + 1) * R := by
            refine add_le_add le_rfl (mul_le_mul_left ?_ R)
            norm_num
          _ = 2 * F + 4 * R := by ring
      _ = ((2 * K : ℕ) : ℝ≥0∞) * (F + 2 * R) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        ring
  have hcap_bound : m₀ * ((D : ℝ≥0∞) * (2 * F + 3 * R)) ≤ (m₁ + m₀ + δ) * (F + 2 * R) := by
    calc
      m₀ * ((D : ℝ≥0∞) * (2 * F + 3 * R))
          ≤ m₀ * (((2 * K : ℕ) : ℝ≥0∞) * (F + 2 * R)) := mul_le_mul_right h34 m₀
      _ = (m₀ * ((2 * K : ℕ) : ℝ≥0∞)) * (F + 2 * R) := by rw [mul_assoc]
      _ ≤ (m₁ + m₀ + δ) * (F + 2 * R) := mul_le_mul_left hcap (F + 2 * R)
  calc
    cost + (m₁ * (((L : ℝ≥0∞) + 1) * R) + (δ + m₀) * ((D : ℝ≥0∞) * (2 * (F + R))))
        ≤ (m₁ + m₀ + δ) * F + m₀ * ((K : ℝ≥0∞) * R) +
          (m₁ * (((L : ℝ≥0∞) + 1) * R) + (δ + m₀) * ((D : ℝ≥0∞) * (2 * (F + R)))) :=
      add_le_add hcost le_rfl
    _ = (m₁ * (F + ((L : ℝ≥0∞) + 1) * R) + δ * (F + (D : ℝ≥0∞) * (2 * (F + R))) +
          m₀ * (F + ((L : ℝ≥0∞) + 1) * R)) + m₀ * ((D : ℝ≥0∞) * (2 * F + 3 * R)) := by
      have hK_cast : (K : ℝ≥0∞) = (L : ℝ≥0∞) + 1 + (D : ℝ≥0∞) := by exact_mod_cast hK_eq
      rw [hK_cast]
      ring
    _ ≤ (m₁ * (F + ((L : ℝ≥0∞) + 1) * R) + δ * (F + (D : ℝ≥0∞) * (2 * (F + R))) +
          m₀ * (F + ((L : ℝ≥0∞) + 1) * R)) + (m₁ + m₀ + δ) * (F + 2 * R) :=
      add_le_add le_rfl hcap_bound
    _ = (m₁ + m₀) * epochUpdateCharge F R +
          ((m₁ + m₀) * ((L : ℝ≥0∞) * R) + δ * (((K - L : ℕ) : ℝ≥0∞) * (2 * (F + R)))) := by
      rw [hKL_eq, epochUpdateCharge, Nat.cast_add, Nat.cast_one]
      ring

private theorem fastStep_mass_decomp (P : M.EpochPiece st) (μ : Machine → PMF Machine)
    (fastSet : Set Machine) (pFast : M.EpochPiece st') (pReh : Machine → M.EpochPiece st')
    (hpFast : ∀ y, pFast.mass y = ∑' x, Set.indicator fastSet P.mass x * μ x y)
    (hpReh : ∀ x y, (pReh x).mass y = Set.indicator fastSetᶜ P.mass x * μ x y)
    (y : Machine) :
    (∑' x, P.mass x * μ x y) =
      ∑' c : Option Machine, (Option.elim c pFast pReh).mass y := by
  classical
  rw [Cslib.Probability.tsum_option_eq (fun c => (Option.elim c pFast pReh).mass y)]
  simp_rw [Option.elim_none, Option.elim_some, hpFast, hpReh]
  rw [← tsum_add]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ fastSet
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
      zero_mul, add_zero]
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx), zero_mul,
      zero_add]

private theorem pieceStep_fast (P : M.EpochPiece st) (μ : Machine → PMF Machine)
    (T : Machine → ℝ≥0∞) (F R : ℝ≥0∞) (hlt : M.epochLen P.epoch < M.epochCap)
    (hstep : P.FastReactiveStep st' μ T F R) :
    ∃ (CIdx : Type w) (pieces : CIdx → M.EpochPiece st'),
      (∀ y, (∑' x, P.mass x * μ x y) = ∑' c, (pieces c).mass y) ∧
      (∑' x, P.mass x * T x) + (∑' c, (pieces c).potential F R) ≤
        P.totalMass * epochUpdateCharge F R + P.potential F R := by
  classical
  obtain ⟨fastSet, ep_fast, hlen, h_in, h_out, hT, hcap_bad⟩ := hstep
  let sub₁ : Machine → ℝ≥0∞ := Set.indicator fastSet P.mass
  let sub₀ : Machine → ℝ≥0∞ := Set.indicator fastSetᶜ P.mass
  have htot : P.totalMass = (∑' x, sub₁ x) + ∑' x, sub₀ x := by
    change (∑' x, P.mass x) = (∑' x, sub₁ x) + ∑' x, sub₀ x
    rw [← tsum_add]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ fastSet
    · simp only [sub₁, sub₀, Set.indicator_of_mem hx,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero]
    · simp only [sub₁, sub₀, Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx),
        zero_add]
  have hlen_le : M.epochLen ep_fast ≤ M.epochCap := hlen ▸ hlt
  let pFast : M.EpochPiece st' :=
    P.pushforward sub₁ (P.phantom + ∑' x, sub₀ x) μ ep_fast hlen_le
      (fun x => Set.indicator_le_self _ _ x)
      (le_of_eq (by rw [htot, add_assoc, add_comm (∑' x, sub₀ x) P.phantom]))
      (fun x hx y hy =>
        h_in x (fun h0 => hx (by simp only [sub₁, h0, Set.indicator_apply, ite_self]))
          (Classical.byContradiction fun hnot => hx (Set.indicator_of_notMem hnot P.mass)) y hy)
  let pReh : Machine → M.EpochPiece st' := fun x =>
    if hx : P.mass x ≠ 0 ∧ x ∉ fastSet then
      let h := h_out x hx.1 hx.2
      ofFreshPMF M st' (P.mass x) (μ x) h.choose h.choose_spec.1 h.choose_spec.2.1
        h.choose_spec.2.2
    else zero M st' ep_fast hlen_le
  refine ⟨Option Machine, fun c => Option.elim c pFast pReh, fun y => ?_, ?_⟩
  · refine fastStep_mass_decomp P μ fastSet pFast pReh (fun _ => rfl) (fun x y => ?_) y
    dsimp only [pReh]
    split_ifs with hx
    · simp only [ofFreshPMF, Set.indicator_of_mem (Set.mem_compl hx.2)]
    · rw [not_and_or, not_not] at hx
      rcases hx with hx0 | hfx
      · simp only [zero, hx0, Set.indicator_apply, ite_self, zero_mul]
      · simp only [zero, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (not_not.mp hfx)),
          zero_mul]
  · have hpot_some : ∀ x, (pReh x).potential F R = 0 := fun x => by
      dsimp only [pReh]
      split_ifs
      · exact potential_ofFreshPMF F R
      · exact potential_zero F R
    rw [Cslib.Probability.tsum_option_eq (fun c => (Option.elim c pFast pReh).potential F R)]
    simp_rw [Option.elim_none, Option.elim_some, hpot_some, tsum_zero, add_zero]
    have hpFast_pot : pFast.potential F R =
        (∑' x, sub₁ x) * (((M.epochLen P.epoch : ℝ≥0∞) + 1) * R) +
        (P.phantom + ∑' x, sub₀ x) *
          (((M.epochCap - (M.epochLen P.epoch + 1) : ℕ) : ℝ≥0∞) * (2 * (F + R))) := by
      rw [potential]
      dsimp only [pFast]
      rw [totalMass_pushforward]
      dsimp only [pushforward]
      rw [hlen, Nat.cast_add, Nat.cast_one]
    rw [hpFast_pot, potential, htot]
    exact fastStep_lyapunov_bound (M.epochLen P.epoch) M.epochCap (∑' x, sub₁ x) (∑' x, sub₀ x)
      P.phantom (∑' x, P.mass x * T x) F R hlt (by simpa only [htot, sub₀] using hcap_bad)
      (by simpa only [htot, sub₀] using hT)

private theorem pieceStep_proactive (P : M.EpochPiece st) (μ : Machine → PMF Machine)
    (T : Machine → ℝ≥0∞) (F R : ℝ≥0∞) (heq : M.epochLen P.epoch = M.epochCap)
    (hstep : P.ProactiveStep st' μ T F R) :
    ∃ (CIdx : Type w) (pieces : CIdx → M.EpochPiece st'),
      (∀ y, (∑' x, P.mass x * μ x y) = ∑' c, (pieces c).mass y) ∧
      (∑' x, P.mass x * T x) + (∑' c, (pieces c).potential F R) ≤
        P.totalMass * epochUpdateCharge F R + P.potential F R := by
  classical
  obtain ⟨h_reh, hT⟩ := hstep
  let pieces : Machine → M.EpochPiece st' := fun x =>
    if hx : P.mass x ≠ 0 then
      let h := h_reh x hx
      ofFreshPMF M st' (P.mass x) (μ x) h.choose h.choose_spec.1 h.choose_spec.2.1
        h.choose_spec.2.2
    else
      zero M st' P.epoch P.len_le
  refine ⟨Machine, pieces, fun y => ?_, ?_⟩
  · refine tsum_congr fun x => ?_
    dsimp only [pieces]
    split_ifs with hx
    · rfl
    · rw [not_not.mp hx, zero_mul]
      rfl
  · have hpot : ∀ x, (pieces x).potential F R = 0 := fun x => by
      dsimp only [pieces]
      split_ifs
      · exact potential_ofFreshPMF F R
      · exact potential_zero F R
    simp_rw [hpot, tsum_zero, add_zero]
    have hP_pot : P.potential F R = P.totalMass * ((M.epochCap : ℝ≥0∞) * R) := by
      simp only [potential, heq, Nat.sub_self, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
    rw [hP_pot, ← mul_add]
    exact hT

private theorem pieceStep (P : M.EpochPiece st) (μ : Machine → PMF Machine) (T : Machine → ℝ≥0∞)
    (F R : ℝ≥0∞)
    (hfast : (∃ x, P.mass x ≠ 0) → M.epochLen P.epoch < M.epochCap → P.FastReactiveStep st' μ T F R)
    (hproactive : (∃ x, P.mass x ≠ 0) → M.epochLen P.epoch = M.epochCap →
      P.ProactiveStep st' μ T F R) :
    ∃ (CIdx : Type w) (pieces : CIdx → M.EpochPiece st'),
      (∀ y, (∑' x, P.mass x * μ x y) = ∑' c, (pieces c).mass y) ∧
      (∑' x, P.mass x * T x) + (∑' c, (pieces c).potential F R) ≤
        P.totalMass * epochUpdateCharge F R + P.potential F R := by
  by_cases hne : ∃ x, P.mass x ≠ 0
  · rcases lt_or_eq_of_le P.len_le with hlt | heq
    · exact pieceStep_fast P μ T F R hlt (hfast hne hlt)
    · exact pieceStep_proactive P μ T F R heq (hproactive hne heq)
  · have hzero : ∀ x, P.mass x = 0 := fun x => not_not.mp fun h => hne ⟨x, h⟩
    refine ⟨PUnit.{w + 1}, fun _ => zero M st' P.epoch P.len_le, fun y => ?_, ?_⟩
    · simp_rw [hzero, zero_mul, tsum_zero]
      rw [tsum_punit_ennreal]
      rfl
    · rw [tsum_punit_ennreal, potential_zero, add_zero]
      simp_rw [hzero, zero_mul, tsum_zero]
      exact zero_le

end EpochPiece

/-- Countable ensemble of epoch pieces decomposing a machine distribution `ν`. -/
structure EpochEnsemble (st : State) (ν : PMF Machine) : Type (max (w + 1) e) where
  /-- Index type of the pieces in the ensemble. -/
  Idx : Type w
  /-- Piece family indexed by `Idx`. -/
  pieces : Idx → M.EpochPiece st
  /-- Pointwise decomposition of `ν` into piece masses. -/
  decomp : ∀ x, ν x = ∑' i : Idx, (pieces i).mass x

namespace EpochEnsemble
variable {M} {st st' : State} {ν : PMF Machine}

/-- Total Lyapunov potential of an ensemble, summed over its pieces. -/
@[expose] noncomputable def potential (F R : ℝ≥0∞) (E : M.EpochEnsemble st ν) : ℝ≥0∞ :=
  ∑' i : E.Idx, (E.pieces i).potential F R

/-- The piece masses of an ensemble sum to `1`. -/
theorem totalMass_eq_one (E : M.EpochEnsemble st ν) :
    (∑' i : E.Idx, (E.pieces i).totalMass) = 1 := by
  simp only [EpochPiece.totalMass]
  rw [tsum_comm]
  simp_rw [← E.decomp]
  exact ν.tsum_coe

/-- Every configuration in the support of `ν` belongs to some piece whose invariant holds. -/
theorem supp_exists_piece (E : M.EpochEnsemble st ν) {x : Machine} (hx : x ∈ ν.support) :
    ∃ i : E.Idx, (E.pieces i).mass x ≠ 0 ∧ M.pieceInv (E.pieces i).epoch st x := by
  have hsum : (∑' i : E.Idx, (E.pieces i).mass x) ≠ 0 := by
    rw [← E.decomp x]
    exact (PMF.mem_support_iff ν x).mp hx
  have hex : ∃ i : E.Idx, (E.pieces i).mass x ≠ 0 := by
    by_contra hnone
    apply hsum
    rw [tsum_eq_zero_iff]
    intro i
    exact not_not.mp fun hi => hnone ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, hi, (E.pieces i).supp_inv x hi⟩

/-- Single-piece fresh ensemble at epoch `ep₀` from a seed-bounded distribution `ν₀`. -/
@[expose] noncomputable def ofFreshPMF (M : EpochModel State Machine Seed Epoch) (st : State)
    (ν₀ : PMF Machine) (ep₀ : Epoch) (hlen₀ : M.epochLen ep₀ = 0) (hseed₀ : M.SeedBounded ν₀)
    (hinv₀ : ∀ x ∈ ν₀.support, M.pieceInv ep₀ st x) : M.EpochEnsemble st ν₀ where
  Idx := PUnit.{w + 1}
  pieces := fun _ => EpochPiece.ofFreshPMF M st 1 ν₀ ep₀ hlen₀ hseed₀ hinv₀
  decomp := fun x => by
    rw [tsum_punit_ennreal]
    simp only [EpochPiece.ofFreshPMF, one_mul]

/-- The potential of a fresh ensemble `ofFreshPMF` is `0`. -/
@[simp] theorem potential_ofFreshPMF {ν₀ ep₀ hlen₀ hseed₀ hinv₀} (F R : ℝ≥0∞) :
    (ofFreshPMF M st ν₀ ep₀ hlen₀ hseed₀ hinv₀).potential F R = 0 := by
  simp only [potential, ofFreshPMF, tsum_punit_ennreal, EpochPiece.potential_ofFreshPMF]

/-- Seed- and epoch-preserving transition predicate for an ensemble under kernel `μ`. -/
@[expose] def PreserveStep (E : M.EpochEnsemble st ν) (st' : State)
    (μ : Machine → PMF Machine) : Prop :=
  ∀ i : E.Idx, ∀ x, (E.pieces i).mass x ≠ 0 →
    ∀ y ∈ (μ x).support, M.seedOf y = M.seedOf x ∧ M.pieceInv (E.pieces i).epoch st' y

section Steps
variable (E : M.EpochEnsemble st ν) (μ : Machine → PMF Machine) (T : Machine → ℝ≥0∞)

/-- A seed-preserving kernel step preserves potential and pays expected cost `Q` when each
piece's expected cost is at most `totalMass * Q`. -/
theorem step_preserve (Q F R : ℝ≥0∞) (hpreserve : E.PreserveStep st' μ)
    (hcost : ∀ i : E.Idx, (∑' x, (E.pieces i).mass x * T x) ≤ (E.pieces i).totalMass * Q) :
    ∃ E' : M.EpochEnsemble st' (ν.bind μ), E'.potential F R = E.potential F R ∧
      (∑' x, ν x * T x) + E'.potential F R ≤ Q + E.potential F R := by
  let E' : M.EpochEnsemble st' (ν.bind μ) :=
    { Idx := E.Idx
      pieces := fun i => (E.pieces i).pushforward (E.pieces i).mass (E.pieces i).phantom
        μ (E.pieces i).epoch (E.pieces i).len_le (fun _ => le_rfl)
        (by rw [EpochPiece.totalMass]) (hpreserve i)
      decomp := fun y => by
        rw [PMF.bind_apply]
        simp_rw [E.decomp, ← ENNReal.tsum_mul_right]
        exact tsum_comm }
  have hpot : E'.potential F R = E.potential F R := by
    refine tsum_congr fun i => ?_
    dsimp only [E']
    rw [EpochPiece.potential, EpochPiece.totalMass_pushforward]
    rfl
  have hT : (∑' x, ν x * T x) ≤ Q := by
    calc
      (∑' x, ν x * T x) = ∑' x, ∑' i : E.Idx, (E.pieces i).mass x * T x := by
        refine tsum_congr fun x => ?_
        rw [E.decomp x, ← ENNReal.tsum_mul_right]
      _ = ∑' i : E.Idx, ∑' x, (E.pieces i).mass x * T x := tsum_comm
      _ ≤ ∑' i : E.Idx, (E.pieces i).totalMass * Q := tsum_le_tsum hcost
      _ = (∑' i : E.Idx, (E.pieces i).totalMass) * Q := ENNReal.tsum_mul_right
      _ = Q := by rw [E.totalMass_eq_one, one_mul]
  exact ⟨E', hpot, add_le_add hT (le_of_eq hpot)⟩

/-- Variant of `step_preserve` from a pointwise cost bound `T x ≤ Q` on `ν.support`. -/
theorem step_preserve_of_bound (Q F R : ℝ≥0∞) (hpreserve : E.PreserveStep st' μ)
    (hcost : ∀ x ∈ ν.support, T x ≤ Q) :
    ∃ E' : M.EpochEnsemble st' (ν.bind μ), E'.potential F R = E.potential F R ∧
      (∑' x, ν x * T x) + E'.potential F R ≤ Q + E.potential F R := by
  refine E.step_preserve μ T Q F R hpreserve fun i => ?_
  calc
    (∑' x, (E.pieces i).mass x * T x) ≤ ∑' x, (E.pieces i).mass x * Q := by
      refine tsum_le_tsum fun x => ?_
      by_cases hx : (E.pieces i).mass x = 0
      · simp only [hx, zero_mul, le_refl]
      · have hν : x ∈ ν.support := by
          rw [PMF.mem_support_iff, E.decomp x]
          intro h0
          rw [tsum_eq_zero_iff] at h0
          exact hx (h0 i)
        exact mul_le_mul_right (hcost x hν) _
    _ = (E.pieces i).totalMass * Q := ENNReal.tsum_mul_right

/-- Combine fast/reactive steps below `M.epochCap` and proactive steps at `M.epochCap` across
all nonzero-mass pieces of an ensemble. -/
theorem step_update (F R : ℝ≥0∞)
    (hfast : ∀ i : E.Idx, (∃ x, (E.pieces i).mass x ≠ 0) →
      M.epochLen (E.pieces i).epoch < M.epochCap → (E.pieces i).FastReactiveStep st' μ T F R)
    (hproactive : ∀ i : E.Idx, (∃ x, (E.pieces i).mass x ≠ 0) →
      M.epochLen (E.pieces i).epoch = M.epochCap → (E.pieces i).ProactiveStep st' μ T F R) :
    ∃ E' : M.EpochEnsemble st' (ν.bind μ),
      (∑' x, ν x * T x) + E'.potential F R ≤ epochUpdateCharge F R + E.potential F R := by
  have hpiece : ∀ i : E.Idx, ∃ (CIdx : Type w) (pieces : CIdx → M.EpochPiece st'),
      (∀ y, (∑' x, (E.pieces i).mass x * μ x y) = ∑' c, (pieces c).mass y) ∧
      (∑' x, (E.pieces i).mass x * T x) + (∑' c, (pieces c).potential F R) ≤
        (E.pieces i).totalMass * epochUpdateCharge F R + (E.pieces i).potential F R :=
    fun i => (E.pieces i).pieceStep μ T F R (hfast i) (hproactive i)
  choose CIdx pieces hdecomp hbound using hpiece
  let E' : M.EpochEnsemble st' (ν.bind μ) :=
    { Idx := Σ i : E.Idx, CIdx i
      pieces := fun p => pieces p.1 p.2
      decomp := fun y => by
        rw [PMF.bind_apply]
        simp_rw [E.decomp, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        simp_rw [hdecomp]
        exact (tsum_sigma' (fun p : (Σ i : E.Idx, CIdx i) => (pieces p.1 p.2).mass y)).symm }
  refine ⟨E', ?_⟩
  have hT : (∑' x, ν x * T x) = ∑' i : E.Idx, ∑' x, (E.pieces i).mass x * T x := by
    trans ∑' x, ∑' i : E.Idx, (E.pieces i).mass x * T x
    · refine tsum_congr fun x => ?_
      rw [E.decomp x, ← ENNReal.tsum_mul_right]
    · exact tsum_comm
  have hpot' : E'.potential F R = ∑' i : E.Idx, ∑' c : CIdx i, (pieces i c).potential F R :=
    tsum_sigma' (fun p : (Σ i : E.Idx, CIdx i) => (pieces p.1 p.2).potential F R)
  calc
    (∑' x, ν x * T x) + E'.potential F R
        = ∑' i : E.Idx, ((∑' x, (E.pieces i).mass x * T x) +
            ∑' c : CIdx i, (pieces i c).potential F R) := by
      rw [hT, hpot', ← tsum_add]
    _ ≤ ∑' i : E.Idx,
          ((E.pieces i).totalMass * epochUpdateCharge F R + (E.pieces i).potential F R) :=
      tsum_le_tsum hbound
    _ = (∑' i : E.Idx, (E.pieces i).totalMass) * epochUpdateCharge F R + E.potential F R := by
      rw [tsum_add, ENNReal.tsum_mul_right]
      rfl
    _ = epochUpdateCharge F R + E.potential F R := by
      rw [E.totalMass_eq_one, one_mul]

end Steps
end EpochEnsemble
end EpochModel
end Model

section Sequence
variable {State : Type u} {Op : Type v} {Machine : Type w} {Seed : Type s} {Epoch : Type e}
  (M : EpochModel State Machine Seed Epoch) (valid : List Op → State → Prop) (F R : ℝ≥0∞)
  (exec : List Op → State → PMF Machine → PMF Machine → ℝ≥0∞ → ℝ≥0∞ → Prop)

/-- Single-step amortized obligation along an operation list `o :: os` preserving `valid` and
extending `exec`. -/
@[expose] def EpochAdvance : Prop :=
  ∀ (o : Op) (os : List Op) (st : State) (ν : PMF Machine) (E : M.EpochEnsemble st ν),
    valid (o :: os) st →
    ∃ (st₁ : State) (μ : Machine → PMF Machine) (T : Machine → ℝ≥0∞) (C : ℝ≥0∞)
      (E₁ : M.EpochEnsemble st₁ (ν.bind μ)),
      valid os st₁ ∧ (∑' x, ν x * T x) + E₁.potential F R ≤ C + E.potential F R ∧
      ∀ νf Tr Cr, exec os st₁ (ν.bind μ) νf Tr Cr →
        exec (o :: os) st ν νf ((∑' x, ν x * T x) + Tr) (C + Cr)

/-- Telescope `EpochAdvance` along any valid list of operations starting from an ensemble `E`. -/
theorem epochAmortizedSequence (empty : ∀ st ν, exec [] st ν ν 0 0)
    (adv : EpochAdvance M valid F R exec) (ops st ν) (E : M.EpochEnsemble st ν)
    (hv : valid ops st) :
    ∃ (stf : State) (νf : PMF Machine) (T C : ℝ≥0∞) (Ef : M.EpochEnsemble stf νf),
      exec ops st ν νf T C ∧ valid [] stf ∧ T + Ef.potential F R ≤ C + E.potential F R := by
  induction ops generalizing st ν E with
  | nil => exact ⟨st, ν, 0, 0, E, empty st ν, hv, by simp only [zero_add, le_refl]⟩
  | cons o os ih =>
    obtain ⟨st₁, μ, T, C, E₁, hv₁, hstep, extend⟩ := adv o os st ν E hv
    obtain ⟨stf, νf, Tr, Cr, Ef, hr, hvf, hrest⟩ := ih st₁ (ν.bind μ) E₁ hv₁
    refine ⟨stf, νf, (∑' x, ν x * T x) + Tr, C + Cr, Ef, extend νf Tr Cr hr, hvf, ?_⟩
    calc
      ((∑' x, ν x * T x) + Tr) + Ef.potential F R
          = (∑' x, ν x * T x) + (Tr + Ef.potential F R) := by ac_rfl
      _ ≤ (∑' x, ν x * T x) + (Cr + E₁.potential F R) := add_le_add le_rfl hrest
      _ = Cr + ((∑' x, ν x * T x) + E₁.potential F R) := by ac_rfl
      _ ≤ Cr + (C + E.potential F R) := add_le_add le_rfl hstep
      _ = (C + Cr) + E.potential F R := by ac_rfl

/-- Telescope `EpochAdvance` starting from a fresh epoch-`0` seed-bounded distribution `ν₀`,
concluding `T + Ef.potential F R ≤ C` and representation invariants on the final support. -/
theorem epochAmortizedSequence_fromFresh (empty : ∀ st ν, exec [] st ν ν 0 0)
    (adv : EpochAdvance M valid F R exec) (ops st₀ ν₀ ep₀) (hlen₀ : M.epochLen ep₀ = 0)
    (hseed₀ : M.SeedBounded ν₀) (hinv₀ : ∀ x ∈ ν₀.support, M.pieceInv ep₀ st₀ x)
    (hv : valid ops st₀) :
    ∃ (stf : State) (νf : PMF Machine) (T C : ℝ≥0∞) (Ef : M.EpochEnsemble stf νf),
      exec ops st₀ ν₀ νf T C ∧ valid [] stf ∧
      (∀ x ∈ νf.support, ∃ ep, M.pieceInv ep stf x) ∧ T + Ef.potential F R ≤ C := by
  let E₀ := EpochModel.EpochEnsemble.ofFreshPMF M st₀ ν₀ ep₀ hlen₀ hseed₀ hinv₀
  obtain ⟨stf, νf, T, C, Ef, hexec, hvf, hle⟩ :=
    epochAmortizedSequence M valid F R exec empty adv ops st₀ ν₀ E₀ hv
  refine ⟨stf, νf, T, C, Ef, hexec, hvf, fun x hx => ?_, ?_⟩
  · obtain ⟨i, _, hinv⟩ := Ef.supp_exists_piece hx
    exact ⟨(Ef.pieces i).epoch, hinv⟩
  · simpa only [E₀, EpochModel.EpochEnsemble.potential_ofFreshPMF, add_zero] using hle

end Sequence
end Cslib.DataStructure
