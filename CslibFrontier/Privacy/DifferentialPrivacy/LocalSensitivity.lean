/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.SmallUniverse
public import Mathlib.Data.ENat.Lattice

import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local sensitivity, Propose-Test-Release, and stability-based mechanisms

Global sensitivity can be far larger than the sensitivity of a query near the actual input dataset.
This module formalizes the local-sensitivity lower bound and discrete-Laplace stability mechanisms
of [Vadhan2016, §3, pp. 21–24]:

* **Local sensitivity lower bound ([Vadhan2016, §3, Proposition 3.1, p. 21]):** for any `(ε, δ)`-DP
  mechanism `M : D → PMF ℝ`, any real-valued query `q : D → ℝ`, and any pair `x₀, x₁` with
  `Adj x₁ x₀`, at least one of `x₀` or `x₁` incurs error `< |q x₀ - q x₁| / 2` with probability at
  most `(exp ε + δ) / (1 + exp ε)` (`DifferentiallyPrivate.localSensitivity_pair_lower_bound`),
  which for `0 ≤ ε` equals `(1 + exp (-ε) · δ) / (1 + exp (-ε)) ≤ (1 + δ) / (1 + exp (-ε))`.
  On finite dataset spaces with reflexive, locally symmetric `Adj`, this yields a neighbor `x'` of
  `x` where error `< localSensitivity Adj q x / 2` has probability at most
  `(exp ε + δ) / (1 + exp ε)` (`DifferentiallyPrivate.localSensitivity_lower_bound`).
* **Propose-Test-Release ([Vadhan2016, §3.2, Proposition 3.2, pp. 22–23]):** given an
  integer-valued query `q : (ι → X) → ℤ` and a proposed local-sensitivity bound `β > 0`,
  `proposeTestRelease` measures the `ℕ∞`-valued Hamming distance (`hammingDistSet`) from `x` to the
  set of datasets whose local sensitivity exceeds `β`, adds `discreteLaplace (1 / ε)` noise, aborts
  (`none`) if the noisy distance is at most `ln (1 / δ) / ε`, and otherwise releases
  `q x + discreteLaplace (β / ε)` (`some`). When no dataset violates the bound
  (`hammingDistSet = ⊤`), the mechanism releases directly without aborting. It is `(2 ε, δ)`-DP
  (`differentiallyPrivate_proposeTestRelease`) and aborts with probability at most `γ` whenever all
  datasets within Hamming radius `ln (1 / δ) / ε + ln (1 / γ) / ε` of `x` have local sensitivity
  at most `β` (`proposeTestRelease_toOuterMeasure_none_le`).
* **Releasing stable values ([Vadhan2016, §3.3, Proposition 3.3, pp. 23–24]):** for any discrete
  or arbitrary-codomain query `q : (ι → X) → Y`, `stableValueMechanism` tests whether
  `hammingDistSet x {x' | q x' ≠ q x}` plus `discreteLaplace (1 / ε)` noise exceeds
  `1 + ln (1 / δ) / ε`, releasing `some (q x)` with zero noise on pass and `none` on abort (and
  always releasing `some (q x)` when `q` is constant). It is `(ε, δ)`-differentially private
  (`differentiallyPrivate_stableValueMechanism`) and succeeds with probability at least `1 - γ`
  whenever `q` is constant within Hamming radius `1 + ln (1 / δ) / ε + ln (1 / γ) / ε`
  (`stableValueMechanism_toOuterMeasure_some_ge`).
* **Stability-based mode ([Vadhan2016, §3.3, Proposition 3.4, p. 24]):** instantiating
  `stableValueMechanism` on any mode selector (`IsMode`) over an arbitrary (possibly infinite)
  universe `X` yields an `(ε, δ)`-differentially private mechanism that outputs the unique mode `a`
  with probability at least `1 - δ` whenever `rowCount x a` exceeds every other item's count by
  more than `4 ⌈ln (1 / δ) / ε⌉` (`stableValueMechanism_mode_accuracy`,
  `exists_differentiallyPrivate_mode`).

## Main definitions

* `Cslib.Privacy.LocalSensitivityAt`: local sensitivity bound at a single dataset `x`.
* `Cslib.Privacy.localSensitivity`: supremum local sensitivity `LS_q(x)`.
* `Cslib.Privacy.hammingDistSet`: `ℕ∞`-valued Hamming distance from a dataset to a set.
* `Cslib.Privacy.proposeTestRelease`: discrete-Laplace Propose-Test-Release mechanism.
* `Cslib.Privacy.stableValueMechanism`: discrete-Laplace mechanism for releasing stable values.
* `Cslib.Privacy.IsMode`: mode predicate maximizing `rowCount`.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.localSensitivity_pair_lower_bound`,
  `Cslib.Privacy.DifferentiallyPrivate.localSensitivity_lower_bound`: [Vadhan2016, Proposition 3.1].
* `Cslib.Privacy.differentiallyPrivate_proposeTestRelease`,
  `Cslib.Privacy.proposeTestRelease_toOuterMeasure_none_le`: [Vadhan2016, Proposition 3.2].
* `Cslib.Privacy.differentiallyPrivate_stableValueMechanism`,
  `Cslib.Privacy.stableValueMechanism_toOuterMeasure_some_ge`: [Vadhan2016, Proposition 3.3].
* `Cslib.Privacy.stableValueMechanism_mode_accuracy`,
  `Cslib.Privacy.exists_differentiallyPrivate_mode`: [Vadhan2016, Proposition 3.4].

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §3 Proposition 3.1 (p. 21),
  §3.2 Proposition 3.2 (pp. 22–23), and §3.3 Propositions 3.3–3.4 (pp. 23–24) of the August 9, 2016
  tutorial manuscript.
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section LocalSensitivity

variable {D : Type*}

/-- The query `q` has local sensitivity at most `Δ` at dataset `x` with respect to `Adj`:
`|q x - q y| ≤ Δ` for every dataset `y` with `Adj x y` [Vadhan2016, §3]. -/
@[expose] def LocalSensitivityAt (Adj : D → D → Prop) (q : D → ℝ) (x : D) (Δ : ℝ) : Prop :=
  ∀ ⦃y⦄, Adj x y → |q x - q y| ≤ Δ

/-- Global sensitivity is uniform local sensitivity across all datasets. -/
theorem sensitivity_iff_forall_localSensitivityAt {Adj : D → D → Prop} {q : D → ℝ} {Δ : ℝ} :
    Sensitivity Adj q Δ ↔ ∀ x, LocalSensitivityAt Adj q x Δ :=
  ⟨fun h _ _ hxy => h hxy, fun h _ _ hxy => h _ hxy⟩

/-- The local sensitivity `LS_q(x) = sup_{y : Adj x y} |q x - q y|` of `q` at dataset `x`
[Vadhan2016, §3, p. 21]. -/
noncomputable def localSensitivity (Adj : D → D → Prop) (q : D → ℝ) (x : D) : ℝ :=
  sSup ((fun y => |q x - q y|) '' {y | Adj x y})

/-- Specification equation for `localSensitivity`. -/
theorem localSensitivity_eq_sSup (Adj : D → D → Prop) (q : D → ℝ) (x : D) :
    localSensitivity Adj q x = sSup ((fun y => |q x - q y|) '' {y | Adj x y}) := by
  rw [localSensitivity]

/-- On a finite dataset space, every neighbor `y` of `x` satisfies
`|q x - q y| ≤ localSensitivity Adj q x`. -/
theorem abs_sub_le_localSensitivity [Finite D] {Adj : D → D → Prop} {q : D → ℝ} {x y : D}
    (hxy : Adj x y) : |q x - q y| ≤ localSensitivity Adj q x := by
  rw [localSensitivity_eq_sSup]
  exact le_csSup ((Set.toFinite _).bddAbove) ⟨y, hxy, rfl⟩

/-- On a finite dataset space, when `x` has at least one neighbor, `LocalSensitivityAt Adj q x Δ`
holds if and only if `localSensitivity Adj q x ≤ Δ`. -/
theorem localSensitivityAt_iff_localSensitivity_le [Finite D] {Adj : D → D → Prop} {q : D → ℝ}
    {x : D} (hx : ∃ y, Adj x y) {Δ : ℝ} :
    LocalSensitivityAt Adj q x Δ ↔ localSensitivity Adj q x ≤ Δ := by
  refine ⟨fun h => ?_, fun h y hxy => (abs_sub_le_localSensitivity hxy).trans h⟩
  rw [localSensitivity_eq_sSup]
  refine csSup_le ?_ ?_
  · obtain ⟨y, hy⟩ := hx
    exact ⟨|q x - q y|, y, hy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h hy

/-- On a finite dataset space, when `x` has at least one neighbor, `localSensitivity Adj q x` is
attained at some neighbor `y` with `Adj x y`. -/
theorem exists_adj_eq_localSensitivity [Finite D] {Adj : D → D → Prop} {q : D → ℝ} {x : D}
    (hx : ∃ y, Adj x y) : ∃ y, Adj x y ∧ |q x - q y| = localSensitivity Adj q x := by
  classical
  let _ := Fintype.ofFinite D
  obtain ⟨y₀, hy₀⟩ := hx
  have hne : (Finset.univ.filter (Adj x)).Nonempty :=
    ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (Adj x))
    (fun z => |q x - q z|) hne
  have hyAdj : Adj x y := (Finset.mem_filter.mp hy).2
  refine ⟨y, hyAdj, le_antisymm (abs_sub_le_localSensitivity hyAdj) ?_⟩
  rw [← localSensitivityAt_iff_localSensitivity_le ⟨y₀, hy₀⟩]
  intro z hz
  exact hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)

/-- **Local sensitivity lower bound, pair form** ([Vadhan2016, §3, Proposition 3.1(1), p. 21]):
for any `(ε, δ)`-differentially private mechanism `M : D → PMF ℝ`, any real-valued query
`q : D → ℝ`, and any pair `x₀, x₁ : D` with `Adj x₁ x₀`, at least one of `x₀` or `x₁` has
probability at most `(exp ε + δ) / (1 + exp ε)` of landing within strict distance
`|q x₀ - q x₁| / 2` of its query value. (For `0 ≤ ε`,
`(exp ε + δ) / (1 + exp ε) = (1 + exp (-ε) · δ) / (1 + exp (-ε)) ≤ (1 + δ) / (1 + exp (-ε))`.) -/
theorem DifferentiallyPrivate.localSensitivity_pair_lower_bound {Adj : D → D → Prop}
    {M : D → PMF ℝ} {ε : ℝ} {δ : ℝ≥0∞} (hM : DifferentiallyPrivate Adj M ε δ) (q : D → ℝ)
    {x₀ x₁ : D} (h₁₀ : Adj x₁ x₀) :
    (M x₀).toOuterMeasure {y | |y - q x₀| < |q x₀ - q x₁| / 2} ≤
      (ENNReal.ofReal (Real.exp ε) + δ) / (1 + ENNReal.ofReal (Real.exp ε)) ∨
    (M x₁).toOuterMeasure {y | |y - q x₁| < |q x₀ - q x₁| / 2} ≤
      (ENNReal.ofReal (Real.exp ε) + δ) / (1 + ENNReal.ofReal (Real.exp ε)) := by
  set G₀ : Set ℝ := {y | |y - q x₀| < |q x₀ - q x₁| / 2}
  set G₁ : Set ℝ := {y | |y - q x₁| < |q x₀ - q x₁| / 2}
  set e : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  have hsub : G₁ ⊆ G₀ᶜ := fun y hy₁ hy₀ => by
    simp only [G₀, G₁, Set.mem_ofPred_eq] at hy₀ hy₁
    have htri := abs_sub_le (q x₀) y (q x₁)
    rw [abs_sub_comm (q x₀) y] at htri
    linarith
  have hdp : (M x₁).toOuterMeasure G₁ ≤ e * (M x₀).toOuterMeasure G₁ + δ := hM h₁₀ G₁
  have hcompl : (M x₀).toOuterMeasure G₀ + (M x₀).toOuterMeasure G₁ ≤ 1 := by
    have hdisj : Disjoint G₀ G₁ := Set.disjoint_right.mpr fun y hy => hsub hy
    rw [← Probability.PMF.toOuterMeasure_union_of_disjoint (M x₀) hdisj]
    exact Probability.PMF.toOuterMeasure_le_one (M x₀) _
  set p : ℝ≥0∞ := min ((M x₀).toOuterMeasure G₀) ((M x₁).toOuterMeasure G₁)
  have hmul : (1 + e) * p ≤ e + δ := by
    calc (1 + e) * p = p + e * p := by rw [add_mul, one_mul]
      _ ≤ (e * (M x₀).toOuterMeasure G₁ + δ) + e * (M x₀).toOuterMeasure G₀ :=
          add_le_add ((min_le_right _ _).trans hdp) (mul_le_mul_right (min_le_left _ _) e)
      _ = e * ((M x₀).toOuterMeasure G₀ + (M x₀).toOuterMeasure G₁) + δ := by ring
      _ ≤ e * 1 + δ := by gcongr
      _ = e + δ := by rw [mul_one]
  have hle : p ≤ (e + δ) / (1 + e) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_comm]
    exact hmul
  exact min_le_iff.mp hle

/-- **Local sensitivity lower bound** ([Vadhan2016, §3, Proposition 3.1(2), p. 21]): on a finite
dataset space, if `M : D → PMF ℝ` is `(ε, δ)`-differentially private and `Adj` is reflexive and
locally symmetric at `x`, then some neighbor `x'` of `x` (`Adj x x'`) has probability at most
`(exp ε + δ) / (1 + exp ε)` of landing within strict distance `localSensitivity Adj q x / 2` of
`q x'`. -/
theorem DifferentiallyPrivate.localSensitivity_lower_bound [Finite D] {Adj : D → D → Prop}
    {M : D → PMF ℝ} {ε : ℝ} {δ : ℝ≥0∞} (hM : DifferentiallyPrivate Adj M ε δ) (q : D → ℝ)
    {x : D} (hrefl : Adj x x) (hsymm : ∀ ⦃y⦄, Adj x y → Adj y x) :
    ∃ x', Adj x x' ∧
      (M x').toOuterMeasure {y | |y - q x'| < localSensitivity Adj q x / 2} ≤
        (ENNReal.ofReal (Real.exp ε) + δ) / (1 + ENNReal.ofReal (Real.exp ε)) := by
  obtain ⟨x₁, hx₁, heq⟩ := exists_adj_eq_localSensitivity (Adj := Adj) (q := q) ⟨x, hrefl⟩
  rcases hM.localSensitivity_pair_lower_bound q (hsymm hx₁) with h0 | h1
  · exact ⟨x, hrefl, heq ▸ h0⟩
  · exact ⟨x₁, hx₁, heq ▸ h1⟩

end LocalSensitivity

section HammingDistSet

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

/-- Hamming distance in `ℕ∞` from dataset `x` to a set `S : Set (ι → X)`: equals `⊤` when `S` is
empty and the minimum `hammingDist x z` over `z ∈ S` otherwise. -/
noncomputable def hammingDistSet (x : ι → X) (S : Set (ι → X)) : ℕ∞ :=
  ⨅ z ∈ S, (hammingDist x z : ℕ∞)

/-- `hammingDistSet x S = ⊤` if and only if `S` is empty. -/
theorem hammingDistSet_eq_top_iff (x : ι → X) (S : Set (ι → X)) :
    hammingDistSet x S = ⊤ ↔ S = ∅ := by
  simp only [hammingDistSet, iInf_eq_top, ENat.natCast_ne_top, imp_false,
    Set.eq_empty_iff_forall_notMem]

/-- `hammingDistSet x S = 0` if and only if `x ∈ S`. -/
theorem hammingDistSet_eq_zero_iff (x : ι → X) (S : Set (ι → X)) :
    hammingDistSet x S = 0 ↔ x ∈ S := by
  refine ⟨fun h => ?_, fun hx => le_antisymm ?_ zero_le⟩
  · by_contra hnot
    have h1 : (1 : ℕ∞) ≤ hammingDistSet x S := by
      refine le_iInf fun z => le_iInf fun hz => ?_
      have hne : x ≠ z := fun heq => hnot (heq ▸ hz)
      exact_mod_cast Nat.pos_of_ne_zero (mt hammingDist_eq_zero.mp hne)
    rw [h] at h1
    exact absurd h1 (by decide)
  · exact (iInf₂_le x hx).trans (by simp)

/-- Every `z ∈ S` upper-bounds `hammingDistSet x S`. -/
theorem hammingDistSet_le_of_mem {x z : ι → X} {S : Set (ι → X)} (hz : z ∈ S) :
    hammingDistSet x S ≤ hammingDist x z :=
  iInf₂_le z hz

/-- On a nonempty set `S`, `hammingDistSet x S` is attained by some `z ∈ S`. -/
private theorem exists_mem_hammingDist_eq {x : ι → X} {S : Set (ι → X)} {k : ℕ}
    (hk : hammingDistSet x S = k) : ∃ z ∈ S, hammingDist x z = k := by
  have hne : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun h => by
    rw [(hammingDistSet_eq_top_iff x S).mpr h] at hk
    exact ENat.top_ne_natCast k hk
  obtain ⟨z, hz, hzmin⟩ := Nat.sInf_mem (hne.image (hammingDist x))
  have heq : hammingDistSet x S = (hammingDist x z : ℕ∞) := by
    refine le_antisymm (hammingDistSet_le_of_mem hz) (le_iInf fun w => le_iInf fun hw => ?_)
    have hle : hammingDist x z ≤ hammingDist x w := hzmin ▸ Nat.sInf_le ⟨w, hw, rfl⟩
    exact_mod_cast hle
  exact ⟨z, hz, Nat.cast_injective (heq.symm.trans hk)⟩

/-- Hamming distance to any set `S` is `1`-Lipschitz in `ℕ∞` under `HammingAdjacent`. -/
theorem hammingDistSet_le_add_one {x y : ι → X} (hxy : HammingAdjacent x y) (S : Set (ι → X)) :
    hammingDistSet x S ≤ hammingDistSet y S + 1 := by
  cases hy : hammingDistSet y S with
  | top => simp
  | coe k =>
    obtain ⟨z, hz, hdz⟩ := exists_mem_hammingDist_eq hy
    have h1 : hammingDist x y ≤ 1 := hammingAdjacent_iff_hammingDist_le_one.mp hxy
    have htri : hammingDist x z ≤ k + 1 := by
      have := hammingDist_triangle x y z
      omega
    exact (hammingDistSet_le_of_mem hz).trans (by exact_mod_cast htri)

end HammingDistSet

section TailHelpers

private theorem discreteLaplace_toOuterMeasure_gt_le {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : 0 ≤ a) :
    (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure {z : ℤ | a < (z : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-ε * a)) := by
  have hset : {z : ℤ | a < (z : ℝ)} = Set.Ici ((⌊a⌋₊ + 1 : ℕ) : ℤ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro hz
      have hz0 : 0 ≤ z := by
        have : (0 : ℝ) ≤ (z : ℝ) := ha.trans hz.le
        exact_mod_cast this
      have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz0
      have hlt : ⌊a⌋₊ < z.toNat := (Nat.floor_lt ha).mpr (by linarith)
      have hle : ((⌊a⌋₊ + 1 : ℕ) : ℤ) ≤ (z.toNat : ℤ) := by exact_mod_cast hlt
      exact hle.trans_eq (Int.toNat_of_nonneg hz0)
    · intro hz
      have h1 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
      cast_linarith
  rw [hset, discreteLaplace_toOuterMeasure_Ici hε (⌊a⌋₊ + 1)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  have hfloor : a - 1 < (⌊a⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one a]
  have hexp : Real.exp (-ε * (((⌊a⌋₊ + 1 : ℕ) : ℝ) - 1)) ≤ Real.exp (-ε * a) * Real.exp ε := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    cast_nlinarith
  nlinarith [Real.exp_pos (-ε * a)]

private theorem discreteLaplace_toOuterMeasure_le_neg_le {ε : ℝ} (hε : 0 < ε) {a : ℝ}
    (ha : 0 ≤ a) :
    (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure {z : ℤ | (z : ℝ) ≤ -a} ≤
      ENNReal.ofReal (Real.exp (-ε * a)) := by
  have hset : {z : ℤ | (z : ℝ) ≤ -a} = Set.Iic (-((⌈a⌉₊ : ℕ) : ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hz
      have hneg0 : 0 ≤ -z := by
        have : (0 : ℝ) ≤ (-z : ℝ) := by linarith
        exact_mod_cast this
      have hle : ⌈a⌉₊ ≤ (-z).toNat := Nat.ceil_le.mpr (by
        have hcast : (((-z).toNat : ℤ) : ℝ) = (-z : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hneg0
        cast_linarith)
      have hleZ : ((⌈a⌉₊ : ℕ) : ℤ) ≤ -z := by
        calc ((⌈a⌉₊ : ℕ) : ℤ) ≤ ((-z).toNat : ℤ) := by exact_mod_cast hle
          _ = -z := Int.toNat_of_nonneg hneg0
      omega
    · intro hz
      have h1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      cast_linarith
  rw [hset, discreteLaplace_toOuterMeasure_Iic hε ⌈a⌉₊]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hexp : Real.exp (-ε * ((⌈a⌉₊ : ℝ) - 1)) ≤ Real.exp (-ε * a) * Real.exp ε := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  nlinarith [Real.exp_pos (-ε * a)]

private theorem toOuterMeasure_le_of_exp_tail {α : Type*} {p : PMF α} {S : Set α}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : 0 ≤ Real.log (1 / δ) / ε →
      p.toOuterMeasure S ≤ ENNReal.ofReal (Real.exp (-ε * (Real.log (1 / δ) / ε)))) :
    p.toOuterMeasure S ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : δ ≤ 1
  · refine (h (div_nonneg (Real.log_nonneg ((one_le_div hδ).mpr hδ1)) hε.le)).trans_eq ?_
    congr 1
    rw [show -ε * (Real.log (1 / δ) / ε) = -Real.log (1 / δ) by field_simp,
      Real.exp_neg, Real.exp_log (div_pos one_pos hδ), one_div, inv_inv]
  · refine (Probability.PMF.toOuterMeasure_le_one _ _).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_of_not_ge hδ1)

private theorem discreteLaplace_toOuterMeasure_gt_log_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure
      {z : ℤ | Real.log (1 / δ) / ε < (z : ℝ)} ≤ ENNReal.ofReal δ :=
  toOuterMeasure_le_of_exp_tail hε hδ (discreteLaplace_toOuterMeasure_gt_le hε)

private theorem discreteLaplace_toOuterMeasure_le_neg_log_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure
      {z : ℤ | (z : ℝ) ≤ -(Real.log (1 / δ) / ε)} ≤ ENNReal.ofReal δ :=
  toOuterMeasure_le_of_exp_tail hε hδ (discreteLaplace_toOuterMeasure_le_neg_le hε)

private theorem toOuterMeasure_option_le_of_none_le {α : Type*} {p q : PMF (Option α)} {ε : ℝ}
    {δ : ℝ≥0∞} (hnone : p none ≤ ENNReal.ofReal (Real.exp ε) * q none)
    (hcompl : p.toOuterMeasure ({none}ᶜ) ≤ δ) (T : Set (Option α)) :
    p.toOuterMeasure T ≤ ENNReal.ofReal (Real.exp ε) * q.toOuterMeasure T + δ := by
  have hsplit : T = (T ∩ {none}) ∪ (T \ {none}) := by
    ext o
    by_cases ho : o = none <;> simp [ho]
  have hdisj : Disjoint (T ∩ {none}) (T \ {none}) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  rw [hsplit, Probability.PMF.toOuterMeasure_union_of_disjoint p hdisj]
  refine add_le_add ?_
    ((p.toOuterMeasure.mono fun (_ : Option α) (h : _ ∈ T \ {none}) => h.2).trans hcompl)
  by_cases hmem : none ∈ T
  · have hsing : T ∩ {none} = {none} := by ext o; simp [hmem]
    rw [hsing, PMF.toOuterMeasure_apply_singleton]
    have hq : q none ≤ q.toOuterMeasure ({none} ∪ T \ {none}) := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact q.toOuterMeasure.mono (by simp)
    exact hnone.trans (mul_le_mul_right hq _)
  · have hemp : T ∩ {none} = ∅ := by ext o; simp [hmem]
    simp [hemp]

private theorem bind_option_apply_none {α β : Type*} (p : PMF α) (P : α → Prop)
    [DecidablePred P] (r : PMF β) :
    (p.bind fun z => if P z then PMF.pure none else r.map some) none =
      p.toOuterMeasure {z | P z} := by
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : P z
  · simp [hz]
  · simp [hz, PMF.map_apply]

private theorem bind_option_apply_some {α β : Type*} (p : PMF α) (P : α → Prop)
    [DecidablePred P] (r : PMF β) (y : β) :
    (p.bind fun z => if P z then PMF.pure none else r.map some) (some y) =
      p.toOuterMeasure {z | ¬ P z} * r y := by
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun z => ?_
  by_cases hz : P z
  · simp [hz]
  · simp only [hz, ↓reduceIte, PMF.map_apply, Option.some.injEq, Set.indicator_of_mem,
      Set.mem_ofPred_eq, not_false_eq_true]
    congr 1
    rw [tsum_eq_single y (fun a ha => by simp [Ne.symm ha])]
    simp

private theorem bind_option_toOuterMeasure_compl_none {α β : Type*} (p : PMF α) (P : α → Prop)
    [DecidablePred P] (r : PMF β) :
    (p.bind fun z => if P z then PMF.pure none else r.map some).toOuterMeasure ({none}ᶜ) =
      p.toOuterMeasure {z | ¬ P z} := by
  rw [PMF.toOuterMeasure_bind_apply]
  trans ∑' z, p z * ({z | ¬ P z}.indicator (fun _ => (1 : ℝ≥0∞)) z)
  · refine tsum_congr fun z => ?_
    by_cases hz : P z
    · simp [hz]
    · have hsub : (some ⁻¹' ({none}ᶜ : Set (Option β))) = Set.univ := by ext y; simp
      have huniv : r.toOuterMeasure Set.univ = 1 := by
        rw [PMF.toOuterMeasure_apply]; simp [r.tsum_coe]
      simp [hz, PMF.toOuterMeasure_map_apply, hsub, huniv]
  · rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    by_cases hz : P z <;> simp [hz]

private theorem discreteLaplace_shift_event_le {ε : ℝ} (hε : 0 < ε) {k₁ k₂ : ℕ}
    (hk : |(k₁ : ℝ) - k₂| ≤ 1) (P : ℝ → Prop) :
    (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure {z : ℤ | P ((k₁ : ℝ) + (z : ℝ))} ≤
      ENNReal.ofReal (Real.exp ε) *
        (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure
          {z : ℤ | P ((k₂ : ℝ) + (z : ℝ))} := by
  classical
  set d : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
  have hd : |(d : ℝ)| ≤ 1 := by
    have : (d : ℝ) = (k₁ : ℝ) - k₂ := by simp [d]
    rwa [this]
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  calc ∑' z : ℤ, ({z : ℤ | P ((k₁ : ℝ) + (z : ℝ))}.indicator
        (discreteLaplace (1 / ε) (by positivity)) z)
      ≤ ∑' z : ℤ, ENNReal.ofReal (Real.exp ε) *
          ({z : ℤ | P ((k₂ : ℝ) + (z : ℝ))}.indicator
            (discreteLaplace (1 / ε) (by positivity)) (z + d)) := by
        refine tsum_le_tsum fun z => ?_
        have hshift := discreteLaplace_apply_le (1 / ε) (by positivity) z d hd
        rw [show (1 : ℝ) / (1 / ε) = ε by field_simp] at hshift
        have heq : (k₂ : ℝ) + ((z + d : ℤ) : ℝ) = (k₁ : ℝ) + (z : ℝ) := by
          simp only [d, Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
        by_cases hz : P ((k₁ : ℝ) + (z : ℝ))
        · have hz₂ : P ((k₂ : ℝ) + ((z + d : ℤ) : ℝ)) := heq.symm ▸ hz
          rw [Set.indicator_of_mem (show z ∈ {z : ℤ | P ((k₁ : ℝ) + (z : ℝ))} from hz),
            Set.indicator_of_mem (show z + d ∈ {z : ℤ | P ((k₂ : ℝ) + (z : ℝ))} from hz₂)]
          exact hshift
        · have hz₂ : ¬ P ((k₂ : ℝ) + ((z + d : ℤ) : ℝ)) := heq.symm ▸ hz
          rw [Set.indicator_of_notMem (show z ∉ {z : ℤ | P ((k₁ : ℝ) + (z : ℝ))} from hz),
            Set.indicator_of_notMem
              (show z + d ∉ {z : ℤ | P ((k₂ : ℝ) + (z : ℝ))} from hz₂), mul_zero]
    _ = ∑' z : ℤ, ENNReal.ofReal (Real.exp ε) *
          ({z : ℤ | P ((k₂ : ℝ) + (z : ℝ))}.indicator
            (discreteLaplace (1 / ε) (by positivity)) z) :=
        (Equiv.addRight d).tsum_eq (fun w => ENNReal.ofReal (Real.exp ε) *
          ({z : ℤ | P ((k₂ : ℝ) + (z : ℝ))}.indicator
            (discreteLaplace (1 / ε) (by positivity)) w))

end TailHelpers

section ProposeTestRelease

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

/-- **Propose-Test-Release (discrete Laplace)** ([Vadhan2016, §3.2, pp. 22–23]): given an
integer-valued query `q : (ι → X) → ℤ`, target local-sensitivity bound `β > 0`, and privacy
parameters `ε > 0`, `δ`, tests whether the noisy Hamming distance from `x` to
`{x' | ¬ LocalSensitivityAt HammingAdjacent q x' β}` exceeds `ln (1 / δ) / ε`; outputs `none` on
failure and `some (q x + discreteLaplace (β / ε))` on success (or directly when no dataset exceeds
local sensitivity `β`). -/
noncomputable def proposeTestRelease (q : (ι → X) → ℤ) (β : ℝ) (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (x : ι → X) : PMF (Option ℤ) :=
  open Classical in
  match hammingDistSet x {x' | ¬ LocalSensitivityAt HammingAdjacent (fun z => (q z : ℝ)) x' β} with
  | ⊤ => (addNoise q (discreteLaplace (β / ε) (by positivity)) x).map some
  | (k : ℕ) =>
    (discreteLaplace (1 / ε) (by positivity)).bind fun z =>
      if (k : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε then
        PMF.pure none
      else
        (addNoise q (discreteLaplace (β / ε) (by positivity)) x).map some

/-- When every dataset has local sensitivity at most `β`, `proposeTestRelease` releases directly
without aborting. -/
theorem proposeTestRelease_eq_of_sensitivity {q : (ι → X) → ℤ} {β : ℝ} (hβ : 0 < β) {ε : ℝ}
    (hε : 0 < ε) (δ : ℝ) (hq : Sensitivity HammingAdjacent (fun z => (q z : ℝ)) β) (x : ι → X) :
    proposeTestRelease q β hβ ε hε δ x =
      (addNoise q (discreteLaplace (β / ε) (by positivity)) x).map some := by
  have hemp : {x' : ι → X | ¬ LocalSensitivityAt HammingAdjacent (fun z => (q z : ℝ)) x' β} =
      ∅ := by
    ext x'
    simp [sensitivity_iff_forall_localSensitivityAt.mp hq x']
  unfold proposeTestRelease
  rw [(hammingDistSet_eq_top_iff x _).mpr hemp]
  rfl

/-- Explicit specification equation for `proposeTestRelease` when the distance to high-sensitivity
datasets is finite `k`. -/
theorem proposeTestRelease_eq_of_eq_coe (q : (ι → X) → ℤ) (β : ℝ) (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) {x : ι → X} {k : ℕ}
    (hk : hammingDistSet x {x' | ¬ LocalSensitivityAt HammingAdjacent (fun z => (q z : ℝ)) x' β} =
      k) :
    proposeTestRelease q β hβ ε hε δ x =
      (discreteLaplace (1 / ε) (by positivity)).bind fun z =>
        open Classical in
        if (k : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε then
          PMF.pure none
        else
          (addNoise q (discreteLaplace (β / ε) (by positivity)) x).map some := by
  unfold proposeTestRelease
  rw [hk]

/-- **Propose-Test-Release is `(2 ε, δ)`-differentially private**
([Vadhan2016, §3.2, Proposition 3.2, p. 23]). -/
theorem differentiallyPrivate_proposeTestRelease (q : (ι → X) → ℤ) {β : ℝ} (hβ : 0 < β) {ε : ℝ}
    (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiallyPrivate HammingAdjacent (proposeTestRelease q β hβ ε hε δ) (2 * ε)
      (ENNReal.ofReal δ) := by
  classical
  set S : Set (ι → X) := {x' | ¬ LocalSensitivityAt HammingAdjacent (fun z => (q z : ℝ)) x' β}
  by_cases hS : S = ∅
  · have hsens : Sensitivity HammingAdjacent (fun z => (q z : ℝ)) β := by
      rw [sensitivity_iff_forall_localSensitivityAt]
      intro x
      by_contra hnot
      exact Set.eq_empty_iff_forall_notMem.mp hS x hnot
    have hfun : proposeTestRelease q β hβ ε hε δ =
        fun x => (addNoise q (discreteLaplace (β / ε) (by positivity)) x).map some :=
      funext (proposeTestRelease_eq_of_sensitivity hβ hε δ hsens)
    rw [hfun]
    exact ((differentiallyPrivate_addNoise_discreteLaplace hβ hsens hε).map some).mono
      (by linarith) zero_le
  · intro x y hxy T
    have hx_ne : hammingDistSet x S ≠ ⊤ := mt (hammingDistSet_eq_top_iff x S).mp hS
    have hy_ne : hammingDistSet y S ≠ ⊤ := mt (hammingDistSet_eq_top_iff y S).mp hS
    obtain ⟨kx, hkx⟩ := ENat.ne_top_iff_exists.mp hx_ne
    obtain ⟨ky, hky⟩ := ENat.ne_top_iff_exists.mp hy_ne
    have hkx' : hammingDistSet x S = kx := hkx.symm
    have hky' : hammingDistSet y S = ky := hky.symm
    have hlip : |(kx : ℝ) - ky| ≤ 1 := by
      have h1 : kx ≤ ky + 1 := by
        have := hammingDistSet_le_add_one hxy S; rw [hkx', hky'] at this; exact_mod_cast this
      have h2 : ky ≤ kx + 1 := by
        have := hammingDistSet_le_add_one hxy.symm S; rw [hkx', hky'] at this; exact_mod_cast this
      rw [abs_sub_le_iff]
      constructor <;> cast_linarith
    rw [proposeTestRelease_eq_of_eq_coe q β hβ ε hε δ hkx',
      proposeTestRelease_eq_of_eq_coe q β hβ ε hε δ hky']
    have hnone_le :
        (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure
          {z : ℤ | (kx : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε} ≤
        ENNReal.ofReal (Real.exp ε) *
          (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure
            {z : ℤ | (ky : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε} :=
      discreteLaplace_shift_event_le hε hlip (· ≤ Real.log (1 / δ) / ε)
    have hexp_le : ENNReal.ofReal (Real.exp ε) ≤ ENNReal.ofReal (Real.exp (2 * ε)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    by_cases hls : LocalSensitivityAt HammingAdjacent (fun z => (q z : ℝ)) x β
    · have hpass_le := discreteLaplace_shift_event_le hε hlip (fun t => ¬ t ≤ Real.log (1 / δ) / ε)
      have hpoint : ∀ o : Option ℤ,
          ((discreteLaplace (1 / ε) (by positivity)).bind fun z =>
            if (kx : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε then PMF.pure none
            else (addNoise q (discreteLaplace (β / ε) (by positivity)) x).map some) o ≤
          ENNReal.ofReal (Real.exp (2 * ε)) *
            ((discreteLaplace (1 / ε) (by positivity)).bind fun z =>
              if (ky : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε then PMF.pure none
              else (addNoise q (discreteLaplace (β / ε) (by positivity)) y).map some) o := by
        rintro (_ | r)
        · rw [bind_option_apply_none, bind_option_apply_none]
          exact hnone_le.trans (by gcongr)
        · rw [bind_option_apply_some, bind_option_apply_some]
          have hr : addNoise q (discreteLaplace (β / ε) (by positivity)) x r ≤
              ENNReal.ofReal (Real.exp ε) *
                addNoise q (discreteLaplace (β / ε) (by positivity)) y r := by
            rw [addNoise_apply, addNoise_apply]
            have hshift := discreteLaplace_apply_le (β / ε) (by positivity) (r - q x) (q x - q y)
              (by push_cast; exact hls hxy)
            rw [show β / (β / ε) = ε by field_simp,
              show r - q x + (q x - q y) = r - q y by ring] at hshift
            exact hshift
          calc _ ≤ (ENNReal.ofReal (Real.exp ε) * _) * (ENNReal.ofReal (Real.exp ε) * _) :=
                mul_le_mul' hpass_le hr
            _ = ENNReal.ofReal (Real.exp (2 * ε)) * _ := by
                rw [show (2 * ε : ℝ) = ε + ε by ring, Real.exp_add,
                  ENNReal.ofReal_mul (Real.exp_pos _).le]
                ring
      have hT :
          ((discreteLaplace (1 / ε) (by positivity)).bind fun z =>
            if (kx : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε then PMF.pure none
            else (addNoise q (discreteLaplace (β / ε) (by positivity)) x).map some).toOuterMeasure
              T ≤
          ENNReal.ofReal (Real.exp (2 * ε)) *
            ((discreteLaplace (1 / ε) (by positivity)).bind fun z =>
              if (ky : ℝ) + (z : ℝ) ≤ Real.log (1 / δ) / ε then PMF.pure none
              else (addNoise q (discreteLaplace (β / ε) (by positivity)) y).map some).toOuterMeasure
                T := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun o => ?_
        by_cases ho : o ∈ T
        · simp only [Set.indicator_of_mem ho]
          exact hpoint o
        · simp [ho]
      exact hT.trans (le_add_right le_rfl)
    · have hkx0 : kx = 0 := by
        have : hammingDistSet x S = 0 := (hammingDistSet_eq_zero_iff x S).mpr hls
        rw [hkx'] at this
        exact_mod_cast this
      refine toOuterMeasure_option_le_of_none_le ?_ ?_ T
      · rw [bind_option_apply_none, bind_option_apply_none]
        exact hnone_le.trans (by gcongr)
      · rw [bind_option_toOuterMeasure_compl_none, hkx0]
        simpa only [Nat.cast_zero, zero_add, not_le] using
          discreteLaplace_toOuterMeasure_gt_log_le hε hδ

/-- **Propose-Test-Release non-abort utility bound**: if every dataset within Hamming radius
`ln (1 / δ) / ε + ln (1 / γ) / ε` of `x` has local sensitivity at most `β`, then
`proposeTestRelease` aborts (`none`) with probability at most `γ`. -/
theorem proposeTestRelease_toOuterMeasure_none_le (q : (ι → X) → ℤ) {β : ℝ} (hβ : 0 < β) {ε : ℝ}
    (hε : 0 < ε) {δ γ : ℝ} (hγ : 0 < γ) {x : ι → X}
    (hball : ∀ x', (hammingDist x x' : ℝ) < Real.log (1 / δ) / ε + Real.log (1 / γ) / ε →
      LocalSensitivityAt HammingAdjacent (fun z => (q z : ℝ)) x' β) :
    (proposeTestRelease q β hβ ε hε δ x).toOuterMeasure {none} ≤ ENNReal.ofReal γ := by
  classical
  set S : Set (ι → X) := {x' | ¬ LocalSensitivityAt HammingAdjacent (fun z => (q z : ℝ)) x' β}
  cases hd : hammingDistSet x S with
  | top =>
    have hsens : Sensitivity HammingAdjacent (fun z => (q z : ℝ)) β := by
      rw [sensitivity_iff_forall_localSensitivityAt]
      intro w
      by_contra hnot
      exact Set.eq_empty_iff_forall_notMem.mp ((hammingDistSet_eq_top_iff x S).mp hd) w hnot
    rw [proposeTestRelease_eq_of_sensitivity hβ hε δ hsens, PMF.toOuterMeasure_apply_singleton]
    simp [PMF.map_apply]
  | coe k =>
    obtain ⟨z₀, hz₀, hdz⟩ := exists_mem_hammingDist_eq hd
    have hk_ge : Real.log (1 / δ) / ε + Real.log (1 / γ) / ε ≤ (k : ℝ) := by
      by_contra hlt
      exact hz₀ (hball z₀ (hdz.symm ▸ not_le.mp hlt))
    rw [proposeTestRelease_eq_of_eq_coe q β hβ ε hε δ hd, PMF.toOuterMeasure_apply_singleton,
      bind_option_apply_none]
    refine ((discreteLaplace (1 / ε) (by positivity)).toOuterMeasure.mono fun z hz => ?_).trans
      (discreteLaplace_toOuterMeasure_le_neg_log_le hε hγ)
    simp only [Set.mem_ofPred_eq] at hz ⊢
    linarith

end ProposeTestRelease

section StableValue

variable {ι X Y : Type*} [Fintype ι] [DecidableEq X]

/-- **Releasing stable values (discrete Laplace)** ([Vadhan2016, §3.3, pp. 23–24]): given any
query `q : (ι → X) → Y` and privacy parameters `ε > 0`, `δ`, tests whether the noisy Hamming
distance from `x` to `{x' | q x' ≠ q x}` exceeds `1 + ln (1 / δ) / ε`; outputs `none` on failure
and `some (q x)` with zero noise on success (and always `some (q x)` when `q` is constant). -/
noncomputable def stableValueMechanism (q : (ι → X) → Y) (ε : ℝ) (hε : 0 < ε) (δ : ℝ)
    (x : ι → X) : PMF (Option Y) :=
  open Classical in
  match hammingDistSet x {x' | q x' ≠ q x} with
  | ⊤ => PMF.pure (some (q x))
  | (k : ℕ) =>
    (discreteLaplace (1 / ε) (by positivity)).map fun (z : ℤ) =>
      if (k : ℝ) + (z : ℝ) ≤ 1 + Real.log (1 / δ) / ε then none else some (q x)

/-- When `q` is constant, `stableValueMechanism` deterministically releases `some (q x)`. -/
theorem stableValueMechanism_eq_pure_of_const {q : (ι → X) → Y} (ε : ℝ) (hε : 0 < ε) (δ : ℝ)
    {x : ι → X} (hconst : ∀ x', q x' = q x) :
    stableValueMechanism q ε hε δ x = PMF.pure (some (q x)) := by
  have hemp : {x' : ι → X | q x' ≠ q x} = ∅ := by ext x'; simp [hconst x']
  unfold stableValueMechanism
  rw [(hammingDistSet_eq_top_iff x _).mpr hemp]
  rfl

/-- Explicit specification equation for `stableValueMechanism` when the distance to a differing
value is finite `k`. -/
theorem stableValueMechanism_eq_of_eq_coe (q : (ι → X) → Y) (ε : ℝ) (hε : 0 < ε) (δ : ℝ)
    {x : ι → X} {k : ℕ} (hk : hammingDistSet x {x' | q x' ≠ q x} = k) :
    stableValueMechanism q ε hε δ x =
      (discreteLaplace (1 / ε) (by positivity)).map fun (z : ℤ) =>
        open Classical in
        if (k : ℝ) + (z : ℝ) ≤ 1 + Real.log (1 / δ) / ε then none else some (q x) := by
  unfold stableValueMechanism
  rw [hk]

/-- **Releasing stable values is `(ε, δ)`-differentially private**
([Vadhan2016, §3.3, Proposition 3.3, p. 24]). -/
theorem differentiallyPrivate_stableValueMechanism (q : (ι → X) → Y) {ε : ℝ} (hε : 0 < ε) {δ : ℝ}
    (hδ : 0 < δ) :
    DifferentiallyPrivate HammingAdjacent (stableValueMechanism q ε hε δ) ε (ENNReal.ofReal δ) := by
  classical
  intro x y hxy T
  by_cases hconst : ∀ x', q x' = q x
  · have hqy : q y = q x := hconst y
    have hconst_y : ∀ x', q x' = q y := fun x' => (hconst x').trans hqy.symm
    rw [stableValueMechanism_eq_pure_of_const ε hε δ hconst,
      stableValueMechanism_eq_pure_of_const ε hε δ hconst_y, hqy]
    exact (le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le))).trans (le_add_right le_rfl)
  · push Not at hconst
    obtain ⟨w, hw⟩ := hconst
    have hx_ne : hammingDistSet x {x' | q x' ≠ q x} ≠ ⊤ :=
      mt (hammingDistSet_eq_top_iff x _).mp (Set.ne_empty_iff_nonempty.mpr ⟨w, hw⟩)
    have hy_ne : hammingDistSet y {x' | q x' ≠ q y} ≠ ⊤ := by
      refine mt (hammingDistSet_eq_top_iff y _).mp (Set.ne_empty_iff_nonempty.mpr ?_)
      by_cases hq : q y = q x
      · exact ⟨w, by simpa [hq] using hw⟩
      · exact ⟨x, Ne.symm hq⟩
    obtain ⟨kx, hkx⟩ := ENat.ne_top_iff_exists.mp hx_ne
    obtain ⟨ky, hky⟩ := ENat.ne_top_iff_exists.mp hy_ne
    have hkx' : hammingDistSet x {x' | q x' ≠ q x} = kx := hkx.symm
    have hky' : hammingDistSet y {x' | q x' ≠ q y} = ky := hky.symm
    rw [stableValueMechanism_eq_of_eq_coe q ε hε δ hkx',
      stableValueMechanism_eq_of_eq_coe q ε hε δ hky']
    by_cases hq : q x = q y
    · have hS : ({x' : ι → X | q x' ≠ q x} : Set (ι → X)) = {x' | q x' ≠ q y} := by simp [hq]
      have hlip : |(kx : ℝ) - ky| ≤ 1 := by
        have h1 : kx ≤ ky + 1 := by
          have hle : hammingDistSet x {x' | q x' ≠ q x} ≤
              hammingDistSet y {x' | q x' ≠ q y} + 1 := by
            rw [hS]; exact hammingDistSet_le_add_one hxy _
          rw [hkx', hky'] at hle; exact_mod_cast hle
        have h2 : ky ≤ kx + 1 := by
          have hle : hammingDistSet y {x' | q x' ≠ q y} ≤
              hammingDistSet x {x' | q x' ≠ q x} + 1 := by
            rw [hS]; exact hammingDistSet_le_add_one hxy.symm _
          rw [hkx', hky'] at hle; exact_mod_cast hle
        rw [abs_sub_le_iff]
        constructor <;> cast_linarith
      rw [hq, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      have hshift := discreteLaplace_shift_event_le hε hlip
        (fun t => (if t ≤ 1 + Real.log (1 / δ) / ε then none else some (q y)) ∈ T)
      exact hshift.trans (le_add_right le_rfl)
    · have hkx1 : kx = 1 := by
        have hle1 : hammingDistSet x {x' | q x' ≠ q x} ≤ 1 :=
          (hammingDistSet_le_of_mem (Ne.symm hq)).trans
            (by exact_mod_cast hammingAdjacent_iff_hammingDist_le_one.mp hxy)
        have hne0 : hammingDistSet x {x' | q x' ≠ q x} ≠ 0 :=
          mt (hammingDistSet_eq_zero_iff x _).mp (by simp)
        rw [hkx'] at hle1 hne0
        have hle1' : kx ≤ 1 := by exact_mod_cast hle1
        have hne0' : kx ≠ 0 := by exact_mod_cast hne0
        omega
      have hky1 : ky = 1 := by
        have hle1 : hammingDistSet y {x' | q x' ≠ q y} ≤ 1 :=
          (hammingDistSet_le_of_mem hq).trans
            (by exact_mod_cast hammingAdjacent_iff_hammingDist_le_one.mp hxy.symm)
        have hne0 : hammingDistSet y {x' | q x' ≠ q y} ≠ 0 :=
          mt (hammingDistSet_eq_zero_iff y _).mp (by simp)
        rw [hky'] at hle1 hne0
        have hle1' : ky ≤ 1 := by exact_mod_cast hle1
        have hne0' : ky ≠ 0 := by exact_mod_cast hne0
        omega
      rw [hkx1, hky1]
      refine toOuterMeasure_option_le_of_none_le ?_ ?_ T
      · rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
          PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        have heq : ((fun z : ℤ => if ((1 : ℕ) : ℝ) + (z : ℝ) ≤ 1 + Real.log (1 / δ) / ε
              then (none : Option Y) else some (q x)) ⁻¹' {none}) =
            ((fun z : ℤ => if ((1 : ℕ) : ℝ) + (z : ℝ) ≤ 1 + Real.log (1 / δ) / ε
              then (none : Option Y) else some (q y)) ⁻¹' {none}) := by
          ext z; by_cases h : ((1 : ℕ) : ℝ) + (z : ℝ) ≤ 1 + Real.log (1 / δ) / ε <;> simp
        rw [heq]
        exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le))
      · rw [PMF.toOuterMeasure_map_apply]
        refine ((discreteLaplace (1 / ε) (by positivity)).toOuterMeasure.mono fun z hz => ?_).trans
          (discreteLaplace_toOuterMeasure_gt_log_le hε hδ)
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
          Nat.cast_one, Set.mem_ofPred_eq] at hz ⊢
        by_contra hle
        rw [ite_eq_left (by linarith)] at hz
        exact hz rfl

/-- **Utility of releasing stable values**: if `q` is constant on every dataset within Hamming
radius `1 + ln (1 / δ) / ε + ln (1 / γ) / ε` of `x`, then `stableValueMechanism` outputs
`some (q x)` with probability at least `1 - γ`. -/
theorem stableValueMechanism_toOuterMeasure_some_ge (q : (ι → X) → Y) {ε : ℝ} (hε : 0 < ε)
    {δ γ : ℝ} (hγ : 0 < γ) {x : ι → X}
    (hstable : ∀ x', (hammingDist x x' : ℝ) < 1 + Real.log (1 / δ) / ε + Real.log (1 / γ) / ε →
      q x' = q x) :
    1 - ENNReal.ofReal γ ≤ (stableValueMechanism q ε hε δ x).toOuterMeasure {some (q x)} := by
  classical
  cases hd : hammingDistSet x {x' | q x' ≠ q x} with
  | top =>
    have hconst : ∀ x', q x' = q x := fun x' => by
      by_contra hne
      exact Set.eq_empty_iff_forall_notMem.mp ((hammingDistSet_eq_top_iff x _).mp hd) x' hne
    rw [stableValueMechanism_eq_pure_of_const ε hε δ hconst]
    simp
  | coe k =>
    obtain ⟨z₀, hz₀, hdz⟩ := exists_mem_hammingDist_eq hd
    have hk_ge : 1 + Real.log (1 / δ) / ε + Real.log (1 / γ) / ε ≤ (k : ℝ) := by
      by_contra hlt
      exact hz₀ (hstable z₀ (hdz.symm ▸ not_le.mp hlt))
    rw [stableValueMechanism_eq_of_eq_coe q ε hε δ hd, PMF.toOuterMeasure_map_apply]
    set B : Set ℤ := {z : ℤ | (k : ℝ) + (z : ℝ) ≤ 1 + Real.log (1 / δ) / ε}
    have hcompl : ((fun z : ℤ => if (k : ℝ) + (z : ℝ) ≤ 1 + Real.log (1 / δ) / ε
        then (none : Option Y) else some (q x)) ⁻¹' {some (q x)}) = Bᶜ := by
      ext z; simp [B]
    rw [hcompl]
    have hB : (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure B ≤ ENNReal.ofReal γ := by
      refine ((discreteLaplace (1 / ε) (by positivity)).toOuterMeasure.mono fun z hz => ?_).trans
        (discreteLaplace_toOuterMeasure_le_neg_log_le hε hγ)
      simp only [B, Set.mem_ofPred_eq] at hz ⊢
      linarith
    have huniv : (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure B +
        (discreteLaplace (1 / ε) (by positivity)).toOuterMeasure Bᶜ = 1 := by
      rw [← Probability.PMF.toOuterMeasure_union_of_disjoint _ disjoint_compl_right,
        Set.union_compl_self, PMF.toOuterMeasure_apply]
      simp
    exact tsub_le_iff_left.mpr (huniv.ge.trans (by gcongr))

end StableValue

section StabilityMode

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

/-- `a : X` is a mode of dataset `x : ι → X` when no item occurs strictly more often than `a`. -/
@[expose] def IsMode (x : ι → X) (a : X) : Prop :=
  ∀ b : X, rowCount x b ≤ rowCount x a

/-- Every dataset over a nonempty universe `X` has a mode (without requiring `X` to be finite). -/
theorem exists_mode [Nonempty X] (x : ι → X) : ∃ a : X, IsMode x a := by
  by_cases hι : IsEmpty ι
  · refine ⟨Classical.arbitrary X, fun b => ?_⟩
    simp [rowCount_apply, Finset.univ_eq_empty]
  · rw [not_isEmpty_iff] at hι
    have himg : (Finset.univ.image x).Nonempty := Finset.univ_nonempty.image x
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ.image x) (rowCount x) himg
    refine ⟨a, fun b => ?_⟩
    by_cases hb : b ∈ Finset.univ.image x
    · exact ha b hb
    · have h0 : rowCount x b = 0 := by
        rw [rowCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hxi
        exact hb (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxi⟩)
      omega

private theorem rowCount_le_add_hammingDist (x y : ι → X) (a : X) :
    rowCount x a ≤ rowCount y a + hammingDist x y := by
  classical
  rw [rowCount_apply, rowCount_apply, hammingDist]
  calc (Finset.univ.filter fun i => x i = a).card
      ≤ ((Finset.univ.filter fun i => y i = a) ∪ (Finset.univ.filter fun i => x i ≠ y i)).card :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_cases hxy : x i = y i
          · exact Or.inl (hxy ▸ hi)
          · exact Or.inr hxy
    _ ≤ (Finset.univ.filter fun i => y i = a).card +
          (Finset.univ.filter fun i => x i ≠ y i).card := Finset.card_union_le _ _

/-- **Stability-based mode accuracy** ([Vadhan2016, §3.3, Proposition 3.4, p. 24]): for any mode
selector `mode : (ι → X) → X` (`∀ x, IsMode x (mode x)`), `ε > 0`, and `δ > 0`, whenever item `a`
exceeds every other item's count in `x` by strictly more than `4 ⌈ln (1 / δ) / ε⌉`,
`stableValueMechanism mode ε hε δ` outputs `some a` with probability at least `1 - δ`. -/
theorem stableValueMechanism_mode_accuracy {mode : (ι → X) → X} (hmode : ∀ x, IsMode x (mode x))
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) {x : ι → X} {a : X}
    (hgap : ∀ b, b ≠ a → rowCount x b + 4 * ⌈Real.log (1 / δ) / ε⌉₊ < rowCount x a) :
    1 - ENNReal.ofReal δ ≤ (stableValueMechanism mode ε hε δ x).toOuterMeasure {some a} := by
  have hmx : mode x = a := by
    by_contra hne
    have h1 := hgap (mode x) hne
    have h2 := hmode x a
    omega
  by_cases hδ1 : 1 ≤ δ
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ := ENNReal.one_le_ofReal.mpr hδ1
    rw [tsub_eq_zero_of_le h1]
    exact zero_le
  · rw [← hmx]
    refine stableValueMechanism_toOuterMeasure_some_ge mode hε hδ fun x' hx' => ?_
    rw [hmx]
    by_contra hne
    have h1 := hgap (mode x') hne
    have h2 := hmode x' a
    have h3 := rowCount_le_add_hammingDist x x' a
    have h4 := rowCount_le_add_hammingDist x' x (mode x')
    rw [hammingDist_comm] at h4
    have h2d : 2 * ⌈Real.log (1 / δ) / ε⌉₊ + 1 ≤ hammingDist x x' := by omega
    have hceil : Real.log (1 / δ) / ε ≤ (⌈Real.log (1 / δ) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2dR : 1 + 2 * (Real.log (1 / δ) / ε) ≤ (hammingDist x x' : ℝ) := by
      have : (2 * (⌈Real.log (1 / δ) / ε⌉₊ : ℝ) + 1) ≤ (hammingDist x x' : ℝ) := by
        exact_mod_cast h2d
      linarith
    linarith

/-- **Stability-based mode mechanism** ([Vadhan2016, §3.3, Proposition 3.4, p. 24]): for every
nonempty (possibly infinite) data universe `X`, finite index type `ι`, and `ε, δ > 0`, there is an
`(ε, δ)`-differentially private mechanism `M : (ι → X) → PMF X` outputting the mode `a` with
probability at least `1 - δ` whenever `rowCount x a` exceeds every other item's count by strictly
more than `4 ⌈ln (1 / δ) / ε⌉`. -/
theorem exists_differentiallyPrivate_mode [Nonempty X] {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : (ι → X) → PMF X,
      DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ) ∧
      ∀ x a, (∀ b, b ≠ a → rowCount x b + 4 * ⌈Real.log (1 / δ) / ε⌉₊ < rowCount x a) →
        1 - ENNReal.ofReal δ ≤ (M x).toOuterMeasure {a} := by
  let x₀ : X := Classical.arbitrary X
  let mode : (ι → X) → X := fun x => Classical.choose (exists_mode x)
  have hmode : ∀ x, IsMode x (mode x) := fun x => Classical.choose_spec (exists_mode x)
  refine ⟨fun x => (stableValueMechanism mode ε hε δ x).map (Option.getD · x₀),
    (differentiallyPrivate_stableValueMechanism mode hε hδ).map _, fun x a hgap => ?_⟩
  rw [PMF.toOuterMeasure_map_apply]
  exact (stableValueMechanism_mode_accuracy hmode hε hδ hgap).trans
    ((stableValueMechanism mode ε hε δ x).toOuterMeasure.mono fun o ho => by
      simp only [Set.mem_singleton_iff] at ho
      simp [ho])

end StabilityMode

end Cslib.Privacy
