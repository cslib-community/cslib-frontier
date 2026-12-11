/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Core
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Single-peaked preferences on a closed real interval

The ordinal single-peaked preference model of social choice over a one-dimensional policy space
`Set.Icc a b ⊆ ℝ` ([SchummerVohra2007], §10.2, pp. 244–251, where `[a, b] = [0, 1]`). Each agent
holds a `PeakedRanking (Set.Icc a b)` (`CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Core`)
whose preference strictly decreases as one moves away from `peak` on either side.

This module builds on the shared peaked-preference axioms and update-induction lemmas in
`CslibFrontier/GameTheory/SocialChoice/SinglePeaked/Core.lean` to establish the interval-specific
structural theorems:

* **Lemma 10.1** ([SchummerVohra2007], §10.2, pp. 245–246): for a strategy-proof rule on finitely
  many agents, surjectivity (onto), unanimity, and Pareto-optimality are all equivalent. Moreover,
  weak and strong Pareto-optimality coincide and characterize outcomes in the convex hull of the
  agents' peaks.
* **Option-set characterization** ([SchummerVohra2007], §10.2.1 footnote 6, p. 249; Exercise 10.3,
  pp. 264–265): strategy-proofness alone forces every single-agent option set to be closed in `ℝ`;
  together with surjectivity it forces the option set to be the closed interval between the extreme
  reports at `a` and `b`, proved directly without invoking the generalized median characterization.
* **Peaks-only property** ([Ching1997]; [SchummerVohra2007], §10.2.1, p. 247 and §10.6, p. 263):
  every strategy-proof onto rule on ordinal single-peaked preferences depends only on the profile
  of peaks.

## Main definitions

* `Cslib.GameTheory.SocialChoice.SinglePeaked.IsIntervalSinglePeaked`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.Preference`: a single-peaked weak order on
  `Set.Icc a b` with its unique `peak`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Preference.symmetric`,
  `Preference.preferLeft`, `Preference.preferRight`, `Preference.leftExtreme`,
  `Preference.rightExtreme`: standard single-peaked preference constructors.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Profile`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.Rule`: preference profiles and social choice rules
  specializing `PeakedProfile` and `PeakedRule`.

## Main results

* `Cslib.GameTheory.SocialChoice.SinglePeaked.Preference.isSinglePeaked_iff_convex`: equivalence
  between betweenness and the convex-combination definition of [SchummerVohra2007], p. 245.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Preference.eq_leftExtreme_of_peak_eq`,
  `Preference.eq_rightExtreme_of_peak_eq`: uniqueness of the extreme preferences at `a` and `b`
  ([SchummerVohra2007], p. 247).
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Rule.isParetoOptimal_iff_isStrongParetoOptimal`,
  `Rule.isParetoOptimal_iff_peaks_bounds`: characterization of Pareto-optimality on single-peaked
  profiles.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Rule.IsStrategyProof.surjective_iff_isParetoOptimal`,
  `Rule.IsStrategyProof.isUnanimous_iff_isParetoOptimal`: **Lemma 10.1** of
  [SchummerVohra2007], pp. 245–246 (together with
  `PeakedRule.IsStrategyProof.surjective_iff_isUnanimous` in
  `CslibFrontier/GameTheory/SocialChoice/SinglePeaked/Core.lean`).
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Rule.IsStrategyProof.isClosed_optionSet`:
  closedness of option sets under strategy-proofness alone ([SchummerVohra2007], footnote 6,
  p. 249).
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Rule.IsStrategyProof.optionSet_eq_Icc`,
  `Rule.IsStrategyProof.apply_update_eq_clamp`: standalone closed-interval characterization of
  option sets ([SchummerVohra2007], Exercise 10.3, pp. 264–265).
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Rule.IsStrategyProof.isPeaksOnly_of_surjective`:
  **Ching's peaks-only theorem** ([Ching1997]; [SchummerVohra2007], §10.2.1, p. 247).

## References

* [S. Ching, *Strategy-proofness and "median voters"*][Ching1997]
* [J. Schummer and R. V. Vohra, *Mechanism Design without Money*][SchummerVohra2007]
-/

public section

namespace Cslib.GameTheory.SocialChoice.SinglePeaked

/-- The interval single-peakedness condition on `Set.Icc a b` ([SchummerVohra2007], §10.2,
p. 245): preference strictly decreases as one moves away from `peak` on either side. -/
@[expose] def IsIntervalSinglePeaked (a b : ℝ) (R : PeakedRanking (Set.Icc a b)) : Prop :=
  (∀ {x y : Set.Icc a b}, (R.peak : ℝ) ≤ y → (y : ℝ) < x → R.Prefers y x) ∧
  (∀ {x y : Set.Icc a b}, (x : ℝ) < y → (y : ℝ) ≤ R.peak → R.Prefers y x)

/-- A **single-peaked preference** on `Set.Icc a b` ([SchummerVohra2007], §10.2, p. 245): a
complete preorder with a unique most-preferred point `peak` whose preference strictly decreases as
one moves away from `peak` on either side. -/
abbrev Preference (a b : ℝ) := PeakedPreference (IsIntervalSinglePeaked a b)

namespace PeakedPreference

variable {a b : ℝ}

/-- Moving strictly right of a point at or right of `R.peak` is strictly worse. -/
theorem prefers_of_between_right (R : Preference a b) {x y : Set.Icc a b}
    (hpy : (R.peak : ℝ) ≤ y) (hyx : (y : ℝ) < x) : R.Prefers y x :=
  R.admissible.1 hpy hyx

/-- Moving strictly left of a point at or left of `R.peak` is strictly worse. -/
theorem prefers_of_between_left (R : Preference a b) {x y : Set.Icc a b}
    (hxy : (x : ℝ) < y) (hyp : (y : ℝ) ≤ R.peak) : R.Prefers y x :=
  R.admissible.2 hxy hyp

theorem atLeast_of_between_right (R : Preference a b) {x y : Set.Icc a b}
    (hpy : (R.peak : ℝ) ≤ y) (hyx : (y : ℝ) ≤ x) : R.AtLeast y x := by
  rcases hyx.eq_or_lt with h | h
  · rw [Subtype.ext h]; exact R.refl _
  · exact R.atLeast_of_prefers (R.prefers_of_between_right hpy h)

theorem atLeast_of_between_left (R : Preference a b) {x y : Set.Icc a b}
    (hxy : (x : ℝ) ≤ y) (hyp : (y : ℝ) ≤ R.peak) : R.AtLeast y x := by
  rcases hxy.eq_or_lt with h | h
  · rw [Subtype.ext h]; exact R.refl _
  · exact R.atLeast_of_prefers (R.prefers_of_between_left h hyp)

end PeakedPreference

namespace Preference

variable {a b : ℝ}

private def mkOfBetween (ranking : WeakRanking (Set.Icc a b)) (peak : Set.Icc a b)
    (hR : ∀ {x y : Set.Icc a b}, (peak : ℝ) ≤ y → (y : ℝ) < x → ranking.Prefers y x)
    (hL : ∀ {x y : Set.Icc a b}, (x : ℝ) < y → (y : ℝ) ≤ peak → ranking.Prefers y x) :
    Preference a b where
  ranking := ranking
  peak := peak
  prefers_peak {x} hx := by
    rcases lt_or_gt_of_ne (fun h => hx (Subtype.ext h)) with hlt | hgt
    · exact hL hlt le_rfl
    · exact hR le_rfl hgt
  admissible := ⟨hR, hL⟩

/-- Equivalence between the order-theoretic betweenness condition and the convex-combination
definition of single-peakedness in [SchummerVohra2007] (§10.2, p. 245): for every `x ≠ p` and
`t ∈ [0, 1)`, `t * x + (1 - t) * p` is strictly preferred to `x`. -/
theorem isSinglePeaked_iff_convex (R : WeakRanking (Set.Icc a b)) (p : Set.Icc a b) :
    ((∀ {x y : Set.Icc a b}, (p : ℝ) ≤ y → (y : ℝ) < x → R.Prefers y x) ∧
     (∀ {x y : Set.Icc a b}, (x : ℝ) < y → (y : ℝ) ≤ p → R.Prefers y x)) ↔
    ∀ (x : Set.Icc a b), x ≠ p → ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1),
      R.Prefers ⟨t * x + (1 - t) * p,
        ⟨by nlinarith [x.property.1, p.property.1],
          by nlinarith [x.property.2, p.property.2]⟩⟩ x := by
  refine ⟨fun ⟨hR, hL⟩ x hx t ht0 ht1 => ?_, fun hconv => ?_⟩
  · rcases lt_or_gt_of_ne (fun h => hx (Subtype.ext h)) with hlt | hgt
    · exact hL (by nlinarith) (by nlinarith)
    · exact hR (by nlinarith) (by nlinarith)
  · have hstep : ∀ {x y : Set.Icc a b}, x ≠ p →
        (((p : ℝ) ≤ y ∧ (y : ℝ) < x) ∨ ((x : ℝ) < y ∧ (y : ℝ) ≤ p)) → R.Prefers y x := by
      intro x y hxp hbet
      have hne : (x : ℝ) - p ≠ 0 := sub_ne_zero.mpr fun h => hxp (Subtype.ext h)
      let t : ℝ := ((y : ℝ) - p) / ((x : ℝ) - p)
      have ht : 0 ≤ t ∧ t < 1 := by
        rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_nonneg (by linarith) (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith)⟩
        · refine ⟨div_nonneg_of_nonpos (by linarith) (by linarith), ?_⟩
          have ht_eq : t = ((p : ℝ) - y) / ((p : ℝ) - x) := by
            dsimp only [t]
            rw [← neg_div_neg_eq]
            congr 1 <;> ring
          rw [ht_eq]
          exact (div_lt_one (by linarith)).mpr (by linarith)
      have hy_eq : (⟨t * x + (1 - t) * p,
          ⟨by nlinarith [x.property.1, p.property.1],
            by nlinarith [x.property.2, p.property.2]⟩⟩ : Set.Icc a b) = y := by
        ext
        dsimp [t]
        field_simp [hne]; ring
      exact hy_eq ▸ hconv x hxp t ht.1 ht.2
    exact ⟨fun hpy hyx => hstep (fun h => by rw [h] at hyx; linarith) (.inl ⟨hpy, hyx⟩),
      fun hxy hyp => hstep (fun h => by rw [h] at hxy; linarith) (.inr ⟨hxy, hyp⟩)⟩

/-! ### Standard single-peaked preference constructors -/

/-- The **symmetric** (Euclidean-distance) single-peaked preference with peak `p`: `x ⪰ y` iff
`|x - p| ≤ |y - p|`. -/
def symmetric (p : Set.Icc a b) : Preference a b :=
  mkOfBetween (WeakRanking.ofPreorder fun x : Set.Icc a b => |(x : ℝ) - p|) p
    (fun {x y} hpy hyx => (WeakRanking.ofPreorder_prefers _).mpr <| by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
    (fun {x y} hxy hyp => (WeakRanking.ofPreorder_prefers _).mpr <| by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)

@[simp] theorem symmetric_peak (p : Set.Icc a b) : (symmetric p).peak = p := by
  unfold symmetric mkOfBetween; rfl

@[simp] theorem symmetric_atLeast_iff (p x y : Set.Icc a b) :
    (symmetric p).AtLeast x y ↔ |(x : ℝ) - p| ≤ |(y : ℝ) - p| :=
  WeakRanking.ofPreorder_atLeast _

@[simp] theorem symmetric_prefers_iff (p x y : Set.Icc a b) :
    (symmetric p).Prefers x y ↔ |(x : ℝ) - p| < |(y : ℝ) - p| :=
  WeakRanking.ofPreorder_prefers _

instance : HasAllPeaks (IsIntervalSinglePeaked a b) :=
  ⟨fun p => ⟨symmetric p, symmetric_peak p⟩⟩

/-- The left-skewed single-peaked preference with peak `p`: every point in `[a, p]` is ranked
strictly above every point in `(p, b]`, ordered ascending on `[a, p]` and descending on `(p, b]`. -/
def preferLeft (p : Set.Icc a b) : Preference a b :=
  mkOfBetween ((symmetric p).ranking.toTopSet {x | (x : ℝ) ≤ p}) p
    (fun hpy hyx => WeakRanking.toTopSet_prefers_of_prefers _
      (fun hx => hyx.le.trans hx) ((symmetric p).prefers_of_between_right hpy hyx))
    (fun hxy hyp => WeakRanking.toTopSet_prefers_of_prefers _
      (fun _ => hyp) ((symmetric p).prefers_of_between_left hxy hyp))

@[simp] theorem preferLeft_peak (p : Set.Icc a b) : (preferLeft p).peak = p := by
  unfold preferLeft mkOfBetween; rfl

theorem preferLeft_prefers_of_le_of_gt {p x y : Set.Icc a b}
    (hx : (x : ℝ) ≤ p) (hy : (p : ℝ) < y) : (preferLeft p).Prefers x y :=
  WeakRanking.toTopSet_prefers_of_mem_of_notMem _ hx (not_le.mpr hy)

/-- The right-skewed single-peaked preference with peak `p`: every point in `[p, b]` is ranked
strictly above every point in `[a, p)`, ordered descending on `[p, b]` and ascending on `[a, p)`. -/
def preferRight (p : Set.Icc a b) : Preference a b :=
  mkOfBetween ((symmetric p).ranking.toTopSet {x | (p : ℝ) ≤ x}) p
    (fun hpy hyx => WeakRanking.toTopSet_prefers_of_prefers _
      (fun _ => hpy) ((symmetric p).prefers_of_between_right hpy hyx))
    (fun hxy hyp => WeakRanking.toTopSet_prefers_of_prefers _
      (fun hx => hx.trans hxy.le) ((symmetric p).prefers_of_between_left hxy hyp))

@[simp] theorem preferRight_peak (p : Set.Icc a b) : (preferRight p).peak = p := by
  unfold preferRight mkOfBetween; rfl

theorem preferRight_prefers_of_ge_of_lt {p x y : Set.Icc a b}
    (hx : (p : ℝ) ≤ x) (hy : (y : ℝ) < p) : (preferRight p).Prefers x y :=
  WeakRanking.toTopSet_prefers_of_mem_of_notMem _ hx (not_le.mpr hy)

/-- The unique single-peaked preference with peak at the left endpoint `a`
([SchummerVohra2007], §10.2.1, p. 247, `⪰^0`). -/
def leftExtreme (hab : a ≤ b) : Preference a b :=
  mkOfBetween (WeakRanking.ofPreorder (Subtype.val : Set.Icc a b → ℝ)) ⟨a, le_rfl, hab⟩
    (fun _ hyx => (WeakRanking.ofPreorder_prefers _).mpr hyx)
    (fun {x _} hxy hyp => by linarith [x.property.1])

/-- The unique single-peaked preference with peak at the right endpoint `b`
([SchummerVohra2007], §10.2.1, p. 247, `⪰^1`). -/
def rightExtreme (hab : a ≤ b) : Preference a b :=
  mkOfBetween (WeakRanking.ofPreorder fun x : Set.Icc a b => OrderDual.toDual (x : ℝ))
    ⟨b, hab, le_rfl⟩
    (fun {x _} hpy hyx => by linarith [x.property.2])
    (fun hxy _ => (WeakRanking.ofPreorder_prefers _).mpr hxy)

@[simp] theorem leftExtreme_peak (hab : a ≤ b) :
    (leftExtreme hab).peak = ⟨a, le_rfl, hab⟩ := by
  unfold leftExtreme mkOfBetween; rfl

@[simp] theorem rightExtreme_peak (hab : a ≤ b) :
    (rightExtreme hab).peak = ⟨b, hab, le_rfl⟩ := by
  unfold rightExtreme mkOfBetween; rfl

@[simp] theorem leftExtreme_atLeast_iff (hab : a ≤ b) (x y : Set.Icc a b) :
    (leftExtreme hab).AtLeast x y ↔ (x : ℝ) ≤ y :=
  WeakRanking.ofPreorder_atLeast _

@[simp] theorem rightExtreme_atLeast_iff (hab : a ≤ b) (x y : Set.Icc a b) :
    (rightExtreme hab).AtLeast x y ↔ (y : ℝ) ≤ x :=
  WeakRanking.ofPreorder_atLeast _

/-- There is a unique single-peaked preference with peak at the left endpoint `a`
([SchummerVohra2007], §10.2.1, p. 247). -/
theorem eq_leftExtreme_of_peak_eq {hab : a ≤ b} {R : Preference a b}
    (hpeak : R.peak = ⟨a, le_rfl, hab⟩) : R = leftExtreme hab := by
  ext x y
  exact ⟨fun hxy => not_lt.mp fun hyx =>
    R.prefers_of_between_right (by simpa only [hpeak] using y.property.1) hyx hxy,
    fun hxy => R.atLeast_of_between_right (by simpa only [hpeak] using x.property.1) hxy⟩

/-- There is a unique single-peaked preference with peak at the right endpoint `b`
([SchummerVohra2007], §10.2.1, p. 247). -/
theorem eq_rightExtreme_of_peak_eq {hab : a ≤ b} {R : Preference a b}
    (hpeak : R.peak = ⟨b, hab, le_rfl⟩) : R = rightExtreme hab := by
  ext x y
  exact ⟨fun hxy => not_lt.mp fun hlt =>
    R.prefers_of_between_left hlt (by simpa only [hpeak] using y.property.2) hxy,
    fun hxy => R.atLeast_of_between_left hxy (by simpa only [hpeak] using x.property.2)⟩

end Preference

/-! ### Profiles, rules, Pareto-optimality, and Lemma 10.1 -/

/-- A profile of single-peaked preferences over `Set.Icc a b` for agents `ι`. -/
abbrev Profile (ι : Type*) (a b : ℝ) := PeakedProfile ι (IsIntervalSinglePeaked a b)

/-- A social choice rule mapping single-peaked preference profiles to outcomes in `Set.Icc a b`. -/
abbrev Rule (ι : Type*) (a b : ℝ) := PeakedRule ι (IsIntervalSinglePeaked a b)

namespace Rule

variable {ι : Type*} {a b : ℝ} {f : Rule ι a b}

/-- On single-peaked profiles with finitely many agents, `f` is Pareto-optimal iff at every profile
the outcome lies within the convex hull of the agents' peaks. -/
theorem isParetoOptimal_iff_peaks_bounds [Finite ι] [Nonempty ι] :
    f.IsParetoOptimal ↔
      ∀ P : Profile ι a b,
        (∃ i : ι, ((P i).peak : ℝ) ≤ f P) ∧ (∃ j : ι, (f P : ℝ) ≤ (P j).peak) := by
  refine ⟨fun hPO P => ⟨?_, ?_⟩, fun hbounds P x hpref => ?_⟩
  · by_contra! h
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i => ((P i).peak : ℝ))
    exact hPO P (P i₀).peak fun i =>
      (P i).prefers_of_between_left (h i₀) (hi₀ i)
  · by_contra! h
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max (fun i => ((P i).peak : ℝ))
    exact hPO P (P j₀).peak fun i =>
      (P i).prefers_of_between_right (hj₀ i) (h j₀)
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hbounds P
    rcases lt_trichotomy (x : ℝ) (f P) with hlt | heq | hgt
    · exact (P j).prefers_asymm ((P j).prefers_of_between_left hlt hj) (hpref j)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (P i₀).prefers_irrefl (f P) (Subtype.ext heq ▸ hpref i₀)
    · exact (P i).prefers_asymm ((P i).prefers_of_between_right hi hgt) (hpref i)

/-- On single-peaked profiles with finitely many agents, weak and strong Pareto-optimality
coincide. -/
theorem isParetoOptimal_iff_isStrongParetoOptimal [Finite ι] [Nonempty ι] :
    f.IsParetoOptimal ↔ f.IsStrongParetoOptimal := by
  refine ⟨fun hPO P x ⟨hatLeast, i₀, hpref⟩ => ?_, PeakedRule.IsStrongParetoOptimal.isParetoOptimal⟩
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := (isParetoOptimal_iff_peaks_bounds.mp hPO) P
  rcases lt_trichotomy (x : ℝ) (f P) with hlt | heq | hgt
  · exact (P j).prefers_of_between_left hlt hj (hatLeast j)
  · exact (P i₀).prefers_irrefl (f P) (Subtype.ext heq ▸ hpref)
  · exact (P i).prefers_of_between_right hi hgt (hatLeast i)

/-- Strategy-proofness and unanimity imply Pareto-optimality ([SchummerVohra2007], Lemma 10.1,
pp. 245–246). -/
theorem IsStrategyProof.isParetoOptimal_of_isUnanimous [Finite ι] [Nonempty ι]
    (hf : f.IsStrategyProof) (hU : f.IsUnanimous) : f.IsParetoOptimal := by
  classical
  have eq_peak (P Q : Profile ι a b) (p : Set.Icc a b) (hpeak : ∀ i, (Q i).peak = p)
      (hcmp : ∀ i, P i ≠ Q i → ∀ y,
        (P i).AtLeast (f P) y → (Q i).AtLeast y (f P) → y = f P) : f P = p :=
    (hf.eq_of_update_comparisons rfl hcmp).symm.trans (hU Q p hpeak)
  refine isParetoOptimal_iff_peaks_bounds.mpr fun P => ⟨?_, ?_⟩
  · by_contra! h
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i => ((P i).peak : ℝ))
    let p₁ := (P i₀).peak
    let Q : Profile ι a b := fun _ => Preference.preferLeft p₁
    refine (h i₀).ne (congrArg Subtype.val ?_)
    refine eq_peak P Q p₁ (fun _ => Preference.preferLeft_peak p₁) ?_
    intro i _ y hsp1 hsp2
    have hy_ge : (f P : ℝ) ≤ y := not_lt.mp fun hlt =>
      (Q i).prefers_of_between_left hlt (h i₀).le hsp2
    have hy_le : (y : ℝ) ≤ p₁ := not_lt.mp fun hgt =>
      Preference.preferLeft_prefers_of_le_of_gt (h i₀).le hgt hsp2
    exact Subtype.ext <| le_antisymm (not_lt.mp fun hgt =>
      (P i).prefers_of_between_left hgt (hy_le.trans (hi₀ i)) hsp1) hy_ge
  · by_contra! h
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max (fun i => ((P i).peak : ℝ))
    let pₙ := (P j₀).peak
    let Q : Profile ι a b := fun _ => Preference.preferRight pₙ
    refine (h j₀).ne' (congrArg Subtype.val ?_)
    refine eq_peak P Q pₙ (fun _ => Preference.preferRight_peak pₙ) ?_
    intro i _ y hsp1 hsp2
    have hy_le : (y : ℝ) ≤ f P := not_lt.mp fun hgt =>
      (Q i).prefers_of_between_right (h j₀).le hgt hsp2
    have hy_ge : (pₙ : ℝ) ≤ y := not_lt.mp fun hlt =>
      Preference.preferRight_prefers_of_ge_of_lt (h j₀).le hlt hsp2
    exact Subtype.ext <| le_antisymm hy_le (not_lt.mp fun hlt =>
      (P i).prefers_of_between_right ((hj₀ i).trans hy_ge) hlt hsp1)

/-- **Lemma 10.1** ([SchummerVohra2007], §10.2, pp. 245–246): for a strategy-proof rule on
single-peaked preferences, unanimity is equivalent to Pareto-optimality. -/
theorem IsStrategyProof.isUnanimous_iff_isParetoOptimal [Finite ι] [Nonempty ι]
    (hf : f.IsStrategyProof) :
    f.IsUnanimous ↔ f.IsParetoOptimal :=
  ⟨IsStrategyProof.isParetoOptimal_of_isUnanimous hf, PeakedRule.IsParetoOptimal.isUnanimous⟩

/-- **Lemma 10.1** ([SchummerVohra2007], §10.2, pp. 245–246): for a strategy-proof rule on
single-peaked preferences, surjectivity is equivalent to Pareto-optimality. -/
theorem IsStrategyProof.surjective_iff_isParetoOptimal [Finite ι] [Nonempty ι]
    (hf : f.IsStrategyProof) :
    Function.Surjective f ↔ f.IsParetoOptimal :=
  hf.surjective_iff_isUnanimous.trans (IsStrategyProof.isUnanimous_iff_isParetoOptimal hf)

/-! ### Option sets (Footnote 6, Exercise 10.3) and Ching's peaks-only theorem -/

/-- Under strategy-proofness alone (without surjectivity), every single-agent option set is closed
in `ℝ` ([SchummerVohra2007], §10.2.1 footnote 6, p. 249). -/
theorem IsStrategyProof.isClosed_optionSet (hf : f.IsStrategyProof)
    (P : Profile ι a b) (i : ι) :
    IsClosed (Subtype.val '' f.optionSet P i) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hsub : Subtype.val '' f.optionSet P i ⊆ Set.Icc a b := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  let zPt : Set.Icc a b := ⟨z, isClosed_Icc.closure_subset_iff.mpr hsub hz⟩
  have hsplit : Subtype.val '' f.optionSet P i =
      ((Subtype.val '' f.optionSet P i) ∩ Set.Iic z) ∪
      ((Subtype.val '' f.optionSet P i) ∩ Set.Ici z) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun ht => (le_total t z).imp (⟨ht, ·⟩) (⟨ht, ·⟩),
      fun h => h.elim And.left And.left⟩
  rw [hsplit, closure_union] at hz
  rcases hz with hzL | hzR
  · let P_L := Function.update P i (Preference.preferLeft zPt)
    refine ⟨f P_L, (f.mem_optionSet_iff_update P i _).mpr ⟨_, rfl⟩, ?_⟩
    rcases lt_trichotomy (f P_L : ℝ) z with hlt | heq | hgt
    · obtain ⟨_, ⟨⟨y, hyO, rfl⟩, hyz⟩, ht2⟩ :=
        Metric.mem_closure_iff.mp hzL (z - f P_L) (by linarith)
      rw [Real.dist_eq] at ht2
      exact absurd (hf.atLeast_update_of_mem_optionSet P i _ hyO)
        ((Preference.preferLeft zPt).prefers_of_between_left
          (by linarith [(abs_lt.mp ht2).2]) (Set.mem_Iic.mp hyz))
    · exact heq
    · obtain ⟨_, ⟨⟨y, hyO, rfl⟩, hyz⟩, _⟩ := Metric.mem_closure_iff.mp hzL 1 one_pos
      exact absurd (hf.atLeast_update_of_mem_optionSet P i _ hyO)
        (Preference.preferLeft_prefers_of_le_of_gt (p := zPt) (Set.mem_Iic.mp hyz) hgt)
  · let P_R := Function.update P i (Preference.preferRight zPt)
    refine ⟨f P_R, (f.mem_optionSet_iff_update P i _).mpr ⟨_, rfl⟩, ?_⟩
    rcases lt_trichotomy (f P_R : ℝ) z with hlt | heq | hgt
    · obtain ⟨_, ⟨⟨y, hyO, rfl⟩, hyz⟩, _⟩ := Metric.mem_closure_iff.mp hzR 1 one_pos
      exact absurd (hf.atLeast_update_of_mem_optionSet P i _ hyO)
        (Preference.preferRight_prefers_of_ge_of_lt (p := zPt) (Set.mem_Ici.mp hyz) hlt)
    · exact heq
    · obtain ⟨_, ⟨⟨y, hyO, rfl⟩, hyz⟩, ht2⟩ :=
        Metric.mem_closure_iff.mp hzR (f P_R - z) (by linarith)
      rw [Real.dist_eq] at ht2
      exact absurd (hf.atLeast_update_of_mem_optionSet P i _ hyO)
        ((Preference.preferRight zPt).prefers_of_between_right
          (Set.mem_Ici.mp hyz) (by linarith [(abs_lt.mp ht2).1]))

/-- **Exercise 10.3** ([SchummerVohra2007], pp. 264–265): for a strategy-proof onto rule on
single-peaked preferences, every single-agent option set is the closed interval between the
outcomes at the two extreme reports `leftExtreme` and `rightExtreme`, proved directly without
appealing to the generalized median characterization (Theorem 10.4). -/
theorem IsStrategyProof.optionSet_eq_Icc [Finite ι] [DecidableEq ι]
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f)
    (P : Profile ι a b) (i : ι) (hab : a ≤ b) :
    f.optionSet P i =
      Set.Icc (f (Function.update P i (Preference.leftExtreme hab)))
        (f (Function.update P i (Preference.rightExtreme hab))) := by
  have : Nonempty ι := ⟨i⟩
  have hPO : f.IsParetoOptimal := (IsStrategyProof.surjective_iff_isParetoOptimal hf).mp hsurj
  set l := f (Function.update P i (Preference.leftExtreme hab))
  set u := f (Function.update P i (Preference.rightExtreme hab))
  ext z
  simp only [Set.mem_Icc]
  refine ⟨fun hz => ?_, fun ⟨hlz, hzu⟩ => ?_⟩
  · exact ⟨Subtype.coe_le_coe.mp <| (Preference.leftExtreme_atLeast_iff hab _ _).mp
        (hf.atLeast_update_of_mem_optionSet P i _ hz),
      Subtype.coe_le_coe.mp <| (Preference.rightExtreme_atLeast_iff hab _ _).mp
        (hf.atLeast_update_of_mem_optionSet P i _ hz)⟩
  · have hRL_closed : ∀ {x y : Set.Icc a b}, (y : ℝ) ≤ z →
        (Preference.preferLeft z).AtLeast x y → (x : ℝ) ≤ z := fun hy hxy =>
      not_lt.mp fun hgt => Preference.preferLeft_prefers_of_le_of_gt hy hgt hxy
    refine hf.mem_optionSet_of_split P i z {x | (x : ℝ) ≤ z}
      (Preference.preferLeft z) (Preference.preferRight z) (Preference.preferRight_peak z)
      hRL_closed
      (hRL_closed hlz (hf.atLeast_update_of_mem_optionSet P i _
        ((f.mem_optionSet_iff_update P i l).mpr ⟨_, rfl⟩)))
      (fun Q_L hQ hfQL_le => by
        obtain ⟨⟨j₀, hj₀⟩, _⟩ := (isParetoOptimal_iff_peaks_bounds.mp hPO) Q_L
        have hzj₀ : (z : ℝ) ≤ (Q_L j₀).peak := by
          by_cases hc : j₀ = i ∨ ((P j₀).peak : ℝ) ≤ z
          · rw [(hQ j₀).1 hc, Preference.preferLeft_peak]
          · push Not at hc
            rw [(hQ j₀).2 hc.1 (not_le.mpr hc.2)]
            exact hc.2.le
        exact Subtype.ext (le_antisymm hfQL_le (hzj₀.trans hj₀)))
      (fun _ => ⟨Preference.preferRight z, Preference.preferRight_peak z,
        fun j _ hj_le y hsp1 hsp2 => by
          have hxR_ge : (z : ℝ) ≤ f (Function.update P i (Preference.preferRight z)) :=
            not_lt.mp fun hlt => Preference.preferRight_prefers_of_ge_of_lt hzu hlt <|
              hf.atLeast_update_of_mem_optionSet P i _
                ((f.mem_optionSet_iff_update P i u).mpr ⟨_, rfl⟩)
          have hy_ge_z : (z : ℝ) ≤ y := not_lt.mp fun hlt =>
            Preference.preferRight_prefers_of_ge_of_lt hxR_ge hlt hsp2
          exact Subtype.ext <| le_antisymm
            (not_lt.mp fun hgt =>
              (Preference.preferRight z).prefers_of_between_right hxR_ge hgt hsp2)
            (not_lt.mp fun hlt =>
              (P j).prefers_of_between_right (hj_le.trans hy_ge_z) hlt hsp1)⟩)

/-- For a strategy-proof onto rule on single-peaked preferences, agent `i`'s response is its peak
clamped to the option-set endpoints `[l, u]`. -/
theorem IsStrategyProof.apply_update_eq_clamp [Finite ι] [DecidableEq ι]
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f)
    (P : Profile ι a b) (i : ι) (R' : Preference a b) (hab : a ≤ b) :
    (f (Function.update P i R') : ℝ) =
      max (f (Function.update P i (Preference.leftExtreme hab)) : ℝ)
        (min (R'.peak : ℝ) (f (Function.update P i (Preference.rightExtreme hab)) : ℝ)) := by
  set l := f (Function.update P i (Preference.leftExtreme hab))
  set u := f (Function.update P i (Preference.rightExtreme hab))
  set y := f (Function.update P i R')
  have hO := IsStrategyProof.optionSet_eq_Icc hf hsurj P i hab
  have hy_mem : y ∈ Set.Icc l u := hO ▸ (f.mem_optionSet_iff_update P i y).mpr ⟨R', rfl⟩
  have hlu : (l : ℝ) ≤ u := hy_mem.1.trans hy_mem.2
  have hsp : ∀ x ∈ Set.Icc l u, R'.AtLeast y x := fun x hx =>
    hf.atLeast_update_of_mem_optionSet P i R' (hO ▸ hx)
  rcases le_or_gt (R'.peak : ℝ) l with hpl | hlp
  · rw [show y = l from by_contra fun hne => R'.prefers_of_between_right hpl
      (lt_of_le_of_ne hy_mem.1 fun h => hne (Subtype.ext h.symm)) (hsp l ⟨le_rfl, hlu⟩),
      min_eq_left (hpl.trans hlu), max_eq_left hpl]
  · rcases le_or_gt (R'.peak : ℝ) u with hpu | hup
    · rw [R'.eq_peak_of_atLeast_peak (hsp R'.peak ⟨hlp.le, hpu⟩),
        min_eq_left hpu, max_eq_right hlp.le]
    · rw [show y = u from by_contra fun hne => R'.prefers_of_between_left
        (lt_of_le_of_ne hy_mem.2 fun h => hne (Subtype.ext h)) hup.le (hsp u ⟨hlu, le_rfl⟩),
        min_eq_right hup.le, max_eq_right hlu]

/-- **Ching's peaks-only theorem** ([Ching1997]; [SchummerVohra2007], §10.2.1, p. 247 and §10.6,
p. 263): every strategy-proof onto rule on ordinal single-peaked preferences depends only on the
profile of agents' peaks. -/
theorem IsStrategyProof.isPeaksOnly_of_surjective [Finite ι]
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) : f.IsPeaksOnly :=
  PeakedRule.isPeaksOnly_of_update_eq fun P i R' hpk => by
    have hab : a ≤ b := (P i).peak.property.1.trans (P i).peak.property.2
    have h1 := IsStrategyProof.apply_update_eq_clamp hf hsurj P i R' hab
    have h2 := IsStrategyProof.apply_update_eq_clamp hf hsurj P i (P i) hab
    rw [Function.update_eq_self] at h2
    rw [hpk] at h1
    exact Subtype.ext (h1.trans h2.symm)

end Rule

end Cslib.GameTheory.SocialChoice.SinglePeaked
