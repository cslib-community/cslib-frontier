/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.MonotoneBlockSensitivity
public import CslibFrontier.Computability.QueryComplexity.Sparsity
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-difference smoothness and the popular difference lemma

This module formalizes Section 2.1 and Section 3 of Sam McGuire's paper [McGuire2026]:
*t*-differences, smoothness with respect to short differences, high-multiplicity sets, and the
four core lemmas linking short-difference smoothness to fractional monotone block sensitivity
(`FMBS`).

## Definitions and results

For a family `𝓜` of finite subsets of a ground set:

* `diffFamilyLe t 𝓜` is the paper's `𝒟_t(𝓜)`. Its members are nonempty differences
  `S₀ \ (S₁ ∪ ⋯ ∪ Sⱼ)` with `0 ≤ j ≤ t` and all `Sᵢ ∈ 𝓜`. The helper `diffFamily j 𝓜`
  fixes the number of subtractions at `j`. We prove `|𝒟_t(𝓜)| ≤ |𝓜| (|𝓜| + 1)^t`
  (`card_diffFamilyLe_le`).
* `IsDiffSmoothLe p t 𝓜 ν` gives the condition in Definition 1 of [McGuire2026], p. 3.
  For every `D ∈ 𝒟_t(𝓜)` we require `Pr_{S ~ ν}[D ⊆ S] ≤ p`.
* `highMultiplicitySet r A` is the multiplicity-threshold set
  `Z_r(A₁, …, A_m) = {σ : |{i : σ ∈ A_i}| ≥ r}`.
* **Lemma 3** (`prob_subset_highMultiplicitySet_le_binomTail`) assumes a distribution `ν` on `𝓜`
  that is `p`-smooth with respect to `k`-differences, where `0 ≤ p ≤ 1`.
  For `m ≥ 1`, `t + m - 1 ≤ k`, and `D ∈ 𝒟_t(𝓜)`, independent samples satisfy
  `Pr_{A ~ ν^m}[D ⊆ Z_r(A)] ≤ Pr[Bin(m, p) ≥ r]`.
* **Lemma 4** (`exists_tuple_good_highMultiplicitySet`) takes a family `𝓜` of `s ≥ 1` nonempty
  sets, `0 < p ≤ 1/2`, `k = ⌈12 p⁻¹ ln(16s)⌉`, and `r = ⌈3kp/2⌉`. If a distribution `ν` on `𝓜`
  is `p`-smooth with respect to `k`-differences, there exist `A₁, …, A_k ∈ supp(ν)` such that
  `Z = Z_r(A)` satisfies `𝓜[Z] = ∅`,
  `𝓜[Z ∪ A_i] = 𝓜[A_i]` for at least `7k/8` indices `i`, and every `σ ∉ Z` belongs to fewer than
  `3kp/2` sets `A_i`.
* **Lemma 1** (`exists_coordSmooth_of_isDiffSmoothLe`, `le_fmbs_of_isDiffSmoothLe`) applies to
  nonconstant `f` and `0 < p ≤ 1/2`. A distribution on `𝓜(f)` that is `p`-smooth with respect
  to `⌈12 p⁻¹ ln(16 spar(f))⌉`-differences yields an input
  `Z` and a `(12p)/7`-coordinate-smooth distribution on `𝒲(f, Z)`, certifying
  `7 / (12p) ≤ FMBS(f, Z) ≤ FMBS(f)`.
* **Lemma 2 (Popular difference lemma)** (`exists_popular_diff`): for any non-constant `f` with
  `b = FMBS(f)`, `s = spar(f)`, and `t = ⌈24 b ln(16 s)⌉`, every distribution `μ` on `𝓜(f)` has
  some `B ∈ 𝒟_t(𝓜(f))` with `Pr_{S ~ μ}[B ⊆ S] ≥ 1 / (2b)`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
-/

public section

namespace Cslib.QueryComplexity

open BitString Finset

/-! ### `t`-differences and short-difference smoothness ([McGuire2026], Section 2.1) -/

section DiffFamily

variable {ι : Type*} [DecidableEq ι]

/-- Nonempty differences `S₀ \ (S₁ ∪ ⋯ ∪ S_t)` with exactly `t` subtractions.
Taking the union over all lengths up to `t` gives `diffFamilyLe t 𝓜`. -/
@[expose] def diffFamily : ℕ → Finset (Finset ι) → Finset (Finset ι)
  | 0, 𝓜 => 𝓜.filter Finset.Nonempty
  | t + 1, 𝓜 => ((diffFamily t 𝓜).biUnion fun D => 𝓜.image fun S => D \ S).filter Finset.Nonempty

/-- The family `𝒟_t(𝓜)` of [McGuire2026], Section 2.1, p. 3. At most `t` members of `𝓜`
are subtracted from a member of `𝓜`, including the case of zero subtractions. Empty
differences are excluded. -/
@[expose] def diffFamilyLe (t : ℕ) (𝓜 : Finset (Finset ι)) : Finset (Finset ι) :=
  (Finset.range (t + 1)).biUnion fun i => diffFamily i 𝓜

theorem nonempty_of_mem_diffFamily {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι}
    (hD : D ∈ diffFamily t 𝓜) : D.Nonempty := by
  cases t with
  | zero => exact (Finset.mem_filter.mp hD).2
  | succ t => exact (Finset.mem_filter.mp hD).2

theorem mem_diffFamily_zero {𝓜 : Finset (Finset ι)} {D : Finset ι} :
    D ∈ diffFamily 0 𝓜 ↔ D ∈ 𝓜 ∧ D.Nonempty :=
  Finset.mem_filter

theorem sdiff_mem_diffFamily_succ {t : ℕ} {𝓜 : Finset (Finset ι)} {D S : Finset ι}
    (hD : D ∈ diffFamily t 𝓜) (hS : S ∈ 𝓜) (hne : (D \ S).Nonempty) :
    D \ S ∈ diffFamily (t + 1) 𝓜 := by
  rw [diffFamily, Finset.mem_filter]
  refine ⟨Finset.mem_biUnion.mpr ⟨D, hD, Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩, hne⟩

/-- A member of `diffFamily t 𝓜` is a nonempty difference `S₀ \ (S₁ ∪ ⋯ ∪ S_t)`
with `S₀, …, S_t ∈ 𝓜`. -/
theorem mem_diffFamily_iff {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι} :
    D ∈ diffFamily t 𝓜 ↔
      D.Nonempty ∧ ∃ (S₀ : Finset ι) (S : Fin t → Finset ι),
        S₀ ∈ 𝓜 ∧ (∀ i, S i ∈ 𝓜) ∧ D = S₀ \ Finset.univ.biUnion S := by
  induction t generalizing D with
  | zero =>
    rw [mem_diffFamily_zero]
    constructor
    · rintro ⟨hD, hne⟩
      exact ⟨hne, D, Fin.elim0, hD, fun i => i.elim0, by simp⟩
    · rintro ⟨hne, S₀, S, hS₀, -, rfl⟩
      exact ⟨by simpa using hS₀, hne⟩
  | succ t ih =>
    constructor
    · intro hD
      rw [diffFamily, Finset.mem_filter] at hD
      obtain ⟨hmem, hne⟩ := hD
      obtain ⟨D', hD', hImg⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨S_last, hS_last, rfl⟩ := Finset.mem_image.mp hImg
      obtain ⟨-, S₀, S', hS₀, hS', rfl⟩ := ih.mp hD'
      refine ⟨hne, S₀, Fin.cons S_last S', hS₀, Fin.cases hS_last hS', ?_⟩
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      constructor
      · rintro ⟨⟨hx0, hx'⟩, hxlast⟩
        refine ⟨hx0, fun i => Fin.cases hxlast hx' i⟩
      · rintro ⟨hx0, hall⟩
        exact ⟨⟨hx0, fun i => hall i.succ⟩, hall 0⟩
    · rintro ⟨hne, S₀, S, hS₀, hS, rfl⟩
      let D' := S₀ \ Finset.univ.biUnion (fun i : Fin t => S i.succ)
      have heq : S₀ \ Finset.univ.biUnion S = D' \ S 0 := by
        ext x
        simp only [D', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
        constructor
        · rintro ⟨hx0, hall⟩
          exact ⟨⟨hx0, fun i => hall i.succ⟩, hall 0⟩
        · rintro ⟨⟨hx0, hx'⟩, hx0'⟩
          exact ⟨hx0, fun i => Fin.cases hx0' hx' i⟩
      have hD'ne : D'.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        rw [heq] at hx
        exact ⟨x, (Finset.mem_sdiff.mp hx).1⟩
      have hD' : D' ∈ diffFamily t 𝓜 := ih.mpr ⟨hD'ne, S₀, fun i => S i.succ, hS₀,
        fun i => hS i.succ, rfl⟩
      rw [heq]
      exact sdiff_mem_diffFamily_succ hD' (hS 0) (heq ▸ hne)

theorem mem_diffFamilyLe_iff {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι} :
    D ∈ diffFamilyLe t 𝓜 ↔ ∃ i ≤ t, D ∈ diffFamily i 𝓜 := by
  simp only [diffFamilyLe, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

theorem nonempty_of_mem_diffFamilyLe {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι}
    (hD : D ∈ diffFamilyLe t 𝓜) : D.Nonempty := by
  obtain ⟨_, _, h⟩ := mem_diffFamilyLe_iff.mp hD
  exact nonempty_of_mem_diffFamily h

theorem subset_diffFamilyLe {i t : ℕ} (hit : i ≤ t) (𝓜 : Finset (Finset ι)) :
    diffFamily i 𝓜 ⊆ diffFamilyLe t 𝓜 := fun _ hD =>
  mem_diffFamilyLe_iff.mpr ⟨i, hit, hD⟩

theorem diffFamilyLe_mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (𝓜 : Finset (Finset ι)) :
    diffFamilyLe t₁ 𝓜 ⊆ diffFamilyLe t₂ 𝓜 := fun _ hD => by
  obtain ⟨i, hi, h⟩ := mem_diffFamilyLe_iff.mp hD
  exact mem_diffFamilyLe_iff.mpr ⟨i, hi.trans ht, h⟩

/-- Cardinality bound `|𝒟_t(𝓜)| ≤ |𝓜| (|𝓜| + 1)^t` ([McGuire2026], Section 4). -/
theorem card_diffFamilyLe_le (t : ℕ) (𝓜 : Finset (Finset ι)) :
    #(diffFamilyLe t 𝓜) ≤ #𝓜 * (#𝓜 + 1) ^ t := by
  induction t with
  | zero =>
    have h0 : diffFamilyLe 0 𝓜 = diffFamily 0 𝓜 := by simp [diffFamilyLe]
    rw [h0, pow_zero, mul_one, diffFamily]
    exact Finset.card_filter_le _ _
  | succ t ih =>
    have hsplit : diffFamilyLe (t + 1) 𝓜 = diffFamily (t + 1) 𝓜 ∪ diffFamilyLe t 𝓜 := by
      rw [diffFamilyLe, Finset.range_add_one, Finset.biUnion_insert, diffFamilyLe]
    have hstep : #(diffFamily (t + 1) 𝓜) ≤ #(diffFamilyLe t 𝓜) * #𝓜 := by
      calc #(diffFamily (t + 1) 𝓜)
          ≤ #((diffFamily t 𝓜).biUnion fun D => 𝓜.image fun S => D \ S) :=
            Finset.card_filter_le _ _
        _ ≤ ∑ D ∈ diffFamily t 𝓜, #(𝓜.image fun S => D \ S) := Finset.card_biUnion_le
        _ ≤ ∑ _D ∈ diffFamily t 𝓜, #𝓜 := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = #(diffFamily t 𝓜) * #𝓜 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ #(diffFamilyLe t 𝓜) * #𝓜 :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (subset_diffFamilyLe le_rfl 𝓜))
    calc #(diffFamilyLe (t + 1) 𝓜)
        ≤ #(diffFamily (t + 1) 𝓜) + #(diffFamilyLe t 𝓜) := by
          rw [hsplit]
          exact Finset.card_union_le _ _
      _ ≤ #(diffFamilyLe t 𝓜) * #𝓜 + #(diffFamilyLe t 𝓜) := Nat.add_le_add_right hstep _
      _ = #(diffFamilyLe t 𝓜) * (#𝓜 + 1) := by ring
      _ ≤ #𝓜 * (#𝓜 + 1) ^ t * (#𝓜 + 1) := Nat.mul_le_mul_right _ ih
      _ = #𝓜 * (#𝓜 + 1) ^ (t + 1) := by rw [mul_assoc, pow_succ]

/-- Pulling a `t`-difference of a restricted family `𝓝 ⊆ {S \ Y : S ∈ 𝓜}` back to a
`t`-difference `K ∈ 𝒟_t(𝓜)` with `B = K \ Y` ([McGuire2026], Section 4). -/
theorem exists_mem_diffFamilyLe_sdiff_eq {t : ℕ} {𝓜 𝓝 : Finset (Finset ι)} {Y B : Finset ι}
    (hsub : 𝓝 ⊆ 𝓜.image (· \ Y)) (hB : B ∈ diffFamilyLe t 𝓝) :
    ∃ K ∈ diffFamilyLe t 𝓜, B = K \ Y := by
  obtain ⟨i, hi, hBi⟩ := mem_diffFamilyLe_iff.mp hB
  obtain ⟨hBne, T₀, T, hT₀, hT, rfl⟩ := mem_diffFamily_iff.mp hBi
  obtain ⟨S₀, hS₀, hS₀eq⟩ := Finset.mem_image.mp (hsub hT₀)
  have hS_ex (j : Fin i) : ∃ S ∈ 𝓜, S \ Y = T j := Finset.mem_image.mp (hsub (hT j))
  choose S hS hSeq using hS_ex
  let K := S₀ \ Finset.univ.biUnion S
  have heq : T₀ \ Finset.univ.biUnion T = K \ Y := by
    rw [← hS₀eq]
    ext x
    simp only [K, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    constructor
    · rintro ⟨⟨hx0, hxY⟩, hall⟩
      refine ⟨⟨hx0, fun j hxS => hall j ?_⟩, hxY⟩
      rw [← hSeq j]
      exact Finset.mem_sdiff.mpr ⟨hxS, hxY⟩
    · rintro ⟨⟨hx0, hall⟩, hxY⟩
      refine ⟨⟨hx0, hxY⟩, fun j hxT => ?_⟩
      rw [← hSeq j] at hxT
      exact hall j (Finset.mem_sdiff.mp hxT).1
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hBne
    rw [heq] at hx
    exact ⟨x, (Finset.mem_sdiff.mp hx).1⟩
  have hK : K ∈ diffFamilyLe t 𝓜 :=
    mem_diffFamilyLe_iff.mpr ⟨i, hi, mem_diffFamily_iff.mpr ⟨hKne, S₀, S, hS₀, hS, rfl⟩⟩
  exact ⟨K, hK, heq⟩

/-- The smoothness condition for differences formed with exactly `t` subtractions. -/
@[expose] def IsDiffSmooth (p : ℝ) (t : ℕ) (𝓜 : Finset (Finset ι))
    (ν : PMF (Finset ι)) : Prop :=
  ∀ D ∈ diffFamily t 𝓜, (ν.toOuterMeasure {S : Finset ι | D ⊆ S}).toReal ≤ p

/-- **Definition 1** ([McGuire2026], Section 2.1, p. 3). For a distribution `ν` on `𝓜`,
`p`-smoothness with respect to `t`-differences means `Pr_{S ~ ν}[D ⊆ S] ≤ p` for every
`D ∈ 𝒟_t(𝓜)`. The lemmas state support and parameter bounds separately. -/
@[expose] def IsDiffSmoothLe (p : ℝ) (t : ℕ) (𝓜 : Finset (Finset ι))
    (ν : PMF (Finset ι)) : Prop :=
  ∀ D ∈ diffFamilyLe t 𝓜, (ν.toOuterMeasure {S : Finset ι | D ⊆ S}).toReal ≤ p

theorem isDiffSmoothLe_iff {p : ℝ} {t : ℕ} {𝓜 : Finset (Finset ι)} {ν : PMF (Finset ι)} :
    IsDiffSmoothLe p t 𝓜 ν ↔ ∀ i ≤ t, IsDiffSmooth p i 𝓜 ν := by
  constructor
  · intro h i hi D hD
    exact h D (subset_diffFamilyLe hi 𝓜 hD)
  · intro h D hD
    obtain ⟨i, hi, hDi⟩ := mem_diffFamilyLe_iff.mp hD
    exact h i hi D hDi

theorem isDiffSmoothLe_of_isCoordSmooth {p : ℝ} {t : ℕ} {𝓜 : Finset (Finset ι)}
    {ν : PMF (Finset ι)} (h : IsCoordSmooth p ν) : IsDiffSmoothLe p t 𝓜 ν := by
  intro D hD
  obtain ⟨v, hv⟩ := nonempty_of_mem_diffFamilyLe hD
  have hmono : ν.toOuterMeasure {S : Finset ι | D ⊆ S} ≤ ν.toOuterMeasure {S : Finset ι | v ∈ S} :=
    MeasureTheory.measure_mono fun S hS => hS hv
  exact (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) hmono).trans (h v)

/-- Multiplicity `|{i ∈ Fin m : σ ∈ A i}|` of coordinate `σ` in a tuple of sets `A` ([McGuire2026],
Section 3). -/
@[expose] def multiplicity {m : ℕ} (A : Fin m → Finset ι) (σ : ι) : ℕ :=
  #(Finset.univ.filter fun i : Fin m => σ ∈ A i)

/-- The high-multiplicity set `Z_r(A₁, …, A_m) = {σ : |{i : σ ∈ A_i}| ≥ r}` ([McGuire2026],
Section 3). -/
@[expose] def highMultiplicitySet [Fintype ι] {m : ℕ} (r : ℕ) (A : Fin m → Finset ι) : Finset ι :=
  Finset.univ.filter fun σ : ι => r ≤ multiplicity A σ

@[simp]
theorem mem_highMultiplicitySet [Fintype ι] {m : ℕ} {r : ℕ} {A : Fin m → Finset ι} {σ : ι} :
    σ ∈ highMultiplicitySet r A ↔ r ≤ multiplicity A σ := by
  simp [highMultiplicitySet]

private theorem multiplicity_eq_sum {m : ℕ} (A : Fin m → Finset ι) (σ : ι) :
    multiplicity A σ = ∑ i : Fin m, if σ ∈ A i then 1 else 0 := by
  rw [multiplicity, Finset.card_filter]

private theorem multiplicity_cons {m : ℕ} (A₀ : Finset ι) (A' : Fin m → Finset ι) (σ : ι) :
    multiplicity (Fin.cons A₀ A') σ = (if σ ∈ A₀ then 1 else 0) + multiplicity A' σ := by
  rw [multiplicity_eq_sum, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, multiplicity_eq_sum]

end DiffFamily

/-! ### Binomial upper tail and Lemma 3 ([McGuire2026], Section 3) -/

section Lemma3

/-- Binomial upper tail `Pr[Bin(m, p) ≥ r]` realized via `Probability.PMF.pi` of biased coins
`Probability.PMF.coin p`. -/
@[expose] noncomputable def binomTail (m : ℕ) (p : unitInterval) (r : ℕ) : ℝ :=
  ((Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p).toOuterMeasure
    {ω : Fin m → Bool | (r : ℝ) ≤ ∑ i : Fin m, if ω i then (1 : ℝ) else 0}).toReal

private theorem binomTail_zero_right (m : ℕ) (p : unitInterval) : binomTail m p 0 = 1 := by
  have huniv : {ω : Fin m → Bool | ((0 : ℕ) : ℝ) ≤ ∑ i : Fin m, if ω i then (1 : ℝ) else 0} =
      Set.univ := by
    ext ω
    simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have h1 := Probability.PMF.toOuterMeasure_toReal_add_compl
    (Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p) ∅
  rw [MeasureTheory.measure_empty, ENNReal.toReal_zero, zero_add, Set.compl_empty] at h1
  rw [binomTail, huniv, h1]

private theorem binomTail_nonneg (m : ℕ) (p : unitInterval) (r : ℕ) : 0 ≤ binomTail m p r :=
  ENNReal.toReal_nonneg

private theorem binomTail_antitone_right (m : ℕ) (p : unitInterval) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    binomTail m p r₂ ≤ binomTail m p r₁ := by
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  refine MeasureTheory.measure_mono fun ω hω => ?_
  change (r₂ : ℝ) ≤ _ at hω
  exact (Nat.cast_le.mpr hr).trans hω

private theorem binomTail_one_one (p : unitInterval) : binomTail 1 p 1 = (p : ℝ) := by
  have hev : {ω : Fin 1 → Bool | ((1 : ℕ) : ℝ) ≤ ∑ i : Fin 1, if ω i then (1 : ℝ) else 0} =
      (fun ω : Fin 1 → Bool => ω 0) ⁻¹' {true} := by
    ext ω
    simp only [Nat.cast_one, Fin.sum_univ_one, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff]
    cases ω 0 <;> norm_num
  rw [binomTail, hev, ← _root_.PMF.toOuterMeasure_map_apply, Probability.PMF.pi_map_eval,
    PMF.toOuterMeasure_apply_singleton, Probability.PMF.coin_apply_toReal]
  simp

private theorem binomTail_succ_succ (m : ℕ) (p : unitInterval) (r : ℕ) :
    binomTail (m + 1) p (r + 1) =
      (p : ℝ) * binomTail m p r + (1 - (p : ℝ)) * binomTail m p (r + 1) := by
  classical
  rw [binomTail, Probability.PMF.toOuterMeasure_apply_toReal]
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.consEquiv fun _ : Fin (m + 1) => Bool
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
  have hfactor (b : Bool) (ω' : Fin m → Bool) :
      (Probability.PMF.pi (fun _ : Fin (m + 1) => Probability.PMF.coin p) (e (b, ω'))).toReal =
        (Probability.PMF.coin p b).toReal *
          (Probability.PMF.pi (fun _ : Fin m => Probability.PMF.coin p) ω').toReal := by
    simp only [e, Fin.consEquiv_apply, Probability.PMF.pi_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
  have htrue :
      ∑ ω' : Fin m → Bool,
          (if e (true, ω') ∈ {ω | ((r + 1 : ℕ) : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0} then
            (Probability.PMF.pi (fun _ : Fin (m + 1) => Probability.PMF.coin p)
              (e (true, ω'))).toReal
          else 0) =
        (p : ℝ) * binomTail m p r := by
    rw [binomTail, Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    have hiff : e (true, ω') ∈ {ω | ((r + 1 : ℕ) : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0} ↔
        ω' ∈ {ω | (r : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0} := by
      simp only [Set.mem_ofPred_eq, e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      constructor <;> intro h <;> linarith
    by_cases hω' : ω' ∈ {ω | (r : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0}
    · rw [ite_eq_left (hiff.mpr hω'), ite_eq_left hω', hfactor,
        Probability.PMF.coin_apply_toReal, ite_eq_left rfl]
    · rw [ite_eq_right (mt hiff.mp hω'), ite_eq_right hω', mul_zero]
  have hfalse :
      ∑ ω' : Fin m → Bool,
          (if e (false, ω') ∈ {ω | ((r + 1 : ℕ) : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0} then
            (Probability.PMF.pi (fun _ : Fin (m + 1) => Probability.PMF.coin p)
              (e (false, ω'))).toReal
          else 0) =
        (1 - (p : ℝ)) * binomTail m p (r + 1) := by
    rw [binomTail, Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    have hiff : e (false, ω') ∈ {ω | ((r + 1 : ℕ) : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0} ↔
        ω' ∈ {ω | ((r + 1 : ℕ) : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0} := by
      simp only [Set.mem_ofPred_eq, e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, zero_add]
    by_cases hω' : ω' ∈ {ω | ((r + 1 : ℕ) : ℝ) ≤ ∑ i, if ω i then (1 : ℝ) else 0}
    · rw [ite_eq_left (hiff.mpr hω'), ite_eq_left hω', hfactor,
        Probability.PMF.coin_apply_toReal, ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_right (mt hiff.mp hω'), ite_eq_right hω', mul_zero]
  rw [htrue, hfalse]

/-- Multiplicative Chernoff upper bound on `binomTail m p r` for `m ≤ k` and `r ≥ 3 k p / 2`:
`Pr[Bin(m, p) ≥ r] ≤ exp (-k p / 12)`. -/
private theorem binomTail_le_exp_of_le_of_three_halves {m k r : ℕ} (hmk : m ≤ k)
    (p : unitInterval) (hr : 3 * (k : ℝ) * (p : ℝ) / 2 ≤ (r : ℝ)) :
    binomTail m p r ≤ Real.exp (-((k : ℝ) * (p : ℝ) / 12)) := by
  let score : Fin m → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i b, b ∈ (Probability.PMF.coin p).support → score i b ∈ Set.Icc 0 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : ∑ i : Fin m, ∑ b : Bool, (Probability.PMF.coin p b).toReal * score i b ≤
      (k : ℝ) * (p : ℝ) := by
    have heq : ∑ i : Fin m, ∑ b : Bool, (Probability.PMF.coin p b).toReal * score i b =
        (m : ℝ) * (p : ℝ) := by
      have hcoord (i : Fin m) :
          ∑ b : Bool, (Probability.PMF.coin p b).toReal * score i b = (p : ℝ) := by
        rw [Fintype.sum_bool]
        simp [score, Probability.PMF.coin_apply_toReal]
      simp_rw [hcoord]
      simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) p.property.1
  have hsub :
      {ω : Fin m → Bool | (r : ℝ) ≤ ∑ i : Fin m, score i (ω i)} ⊆
        {ω : Fin m → Bool | (1 + (1 / 2 : ℝ)) * ((k : ℝ) * (p : ℝ)) ≤ ∑ i : Fin m, score i (ω i)} :=
    fun _ hω => by
      change (r : ℝ) ≤ _ at hω
      change (1 + (1 / 2 : ℝ)) * ((k : ℝ) * (p : ℝ)) ≤ _
      linarith
  have hmono :
      binomTail m p r ≤
        ((Probability.PMF.pi fun _ : Fin m => Probability.PMF.coin p).toOuterMeasure
          {ω : Fin m → Bool |
            (1 + (1 / 2 : ℝ)) * ((k : ℝ) * (p : ℝ)) ≤ ∑ i : Fin m, score i (ω i)}).toReal :=
    ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  have hch := Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
    (fun _ : Fin m => Probability.PMF.coin p) score hscore hmean
    (δ := 1 / 2) (by norm_num) (by norm_num)
  have hexp : -((1 / 2 : ℝ) ^ 2 * ((k : ℝ) * (p : ℝ)) / 3) = -((k : ℝ) * (p : ℝ) / 12) := by ring
  exact hmono.trans (hch.trans_eq (congrArg Real.exp hexp))

/-- Conditioning a product event on `Fin (m + 1) → α` on the first coordinate `A 0`. -/
private theorem toOuterMeasure_pi_fin_succ_toReal {α : Type*} [Fintype α]
    (ν : PMF α) (m : ℕ) (E : Set (Fin (m + 1) → α)) :
    ((Probability.PMF.pi fun _ : Fin (m + 1) => ν).toOuterMeasure E).toReal =
      ∑ a : α, (ν a).toReal *
        ((Probability.PMF.pi fun _ : Fin m => ν).toOuterMeasure
          {A' | Fin.cons a A' ∈ E}).toReal := by
  rw [Probability.PMF.pi_fin_succ_dep, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top ν a)
      (Probability.PMF.toOuterMeasure_ne_top _ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
  rfl

/-- **McGuire Lemma 3** ([McGuire2026], Section 3, pp. 4–5). Suppose `ν` is supported on
`𝓜` and is `p`-smooth with respect to `k`-differences. For `m ≥ 1`, `t + m - 1 ≤ k`, and any
`D ∈ 𝒟_t(𝓜)`, we have `Pr_{A ~ ν^m}[D ⊆ Z_r(A)] ≤ Pr[Bin(m, p) ≥ r]`.
Here `k` and `t` correspond to the paper's `t` and `d`, respectively. -/
theorem prob_subset_highMultiplicitySet_le_binomTail {n k : ℕ} {p : unitInterval}
    {𝓜 : Finset (Block n)} {ν : PMF (Block n)}
    (hsupp : ∀ S ∈ ν.support, S ∈ 𝓜) (hsmooth : IsDiffSmoothLe (p : ℝ) k 𝓜 ν) :
    ∀ {m t r : ℕ} (_hm : 1 ≤ m) (_hbound : t + m - 1 ≤ k) {D : Block n},
      D ∈ diffFamilyLe t 𝓜 →
      ((Probability.PMF.pi fun _ : Fin m => ν).toOuterMeasure
        {A : Fin m → Block n | D ⊆ highMultiplicitySet r A}).toReal ≤
        binomTail m p r := by
  classical
  intro m
  obtain _ | m' := m
  · intro _ _ hm; omega
  induction m' with
  | zero =>
    intro t r _ hbound D hD
    cases r with
    | zero =>
      rw [binomTail_zero_right]
      exact (ENNReal.toReal_mono (by simp)
        (Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
    | succ r' =>
      cases r' with
      | zero =>
        rw [binomTail_one_one]
        have hev : {A : Fin 1 → Block n | D ⊆ highMultiplicitySet 1 A} =
            (fun A : Fin 1 → Block n => A 0) ⁻¹' {S : Block n | D ⊆ S} := by
          ext A
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.subset_iff,
            mem_highMultiplicitySet, multiplicity_eq_sum, Fin.sum_univ_one]
          refine forall₂_congr fun σ _ => ?_
          by_cases hσ : σ ∈ A 0 <;> simp [hσ]
        rw [hev, ← _root_.PMF.toOuterMeasure_map_apply, Probability.PMF.pi_map_eval]
        exact hsmooth D (diffFamilyLe_mono (by omega) 𝓜 hD)
      | succ r'' =>
        have hempty : {A : Fin 1 → Block n | D ⊆ highMultiplicitySet (r'' + 2) A} = ∅ := by
          ext A
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hsub
          obtain ⟨σ, hσ⟩ := nonempty_of_mem_diffFamilyLe hD
          have hge := mem_highMultiplicitySet.mp (hsub hσ)
          have hle : multiplicity A σ ≤ 1 := by
            rw [multiplicity_eq_sum, Fin.sum_univ_one]
            split_ifs <;> omega
          omega
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact binomTail_nonneg 1 p (r'' + 2)
  | succ m' ih =>
    intro t r _ hbound D hD
    cases r with
    | zero =>
      rw [binomTail_zero_right]
      exact (ENNReal.toReal_mono (by simp)
        (Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
    | succ r' =>
      rw [toOuterMeasure_pi_fin_succ_toReal]
      set q := (ν.toOuterMeasure {S : Block n | D ⊆ S}).toReal
      have hqp : q ≤ (p : ℝ) := hsmooth D (diffFamilyLe_mono (by omega) 𝓜 hD)
      have hbt : binomTail (m' + 1) p (r' + 1) ≤ binomTail (m' + 1) p r' :=
        binomTail_antitone_right (m' + 1) p (Nat.le_succ r')
      have hcombine :
          ∑ A₀ : Block n, (ν A₀).toReal *
              (if D ⊆ A₀ then binomTail (m' + 1) p r' else binomTail (m' + 1) p (r' + 1)) =
            q * binomTail (m' + 1) p r' + (1 - q) * binomTail (m' + 1) p (r' + 1) := by
        have hq : q = ∑ A₀ : Block n, (ν A₀).toReal * if D ⊆ A₀ then (1 : ℝ) else 0 := by
          simpa only [Set.mem_ofPred_eq] using
            Probability.PMF.toOuterMeasure_toReal_eq_sum_ite ν {S : Block n | D ⊆ S}
        have h1q : 1 - q = ∑ A₀ : Block n, (ν A₀).toReal * if D ⊆ A₀ then (0 : ℝ) else 1 := by
          conv_lhs => rw [← Probability.PMF.sum_toReal ν, hq]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun A₀ _ => ?_
          split_ifs <;> ring
        rw [h1q, hq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        split_ifs <;> ring
      refine (Finset.sum_le_sum (g := fun A₀ : Block n => (ν A₀).toReal *
        if D ⊆ A₀ then binomTail (m' + 1) p r' else binomTail (m' + 1) p (r' + 1))
        fun A₀ _ => ?_).trans ?_
      · by_cases hA₀ : A₀ ∈ ν.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hDA₀ : D ⊆ A₀
          · rw [ite_eq_left hDA₀]
            have hsub : {A' : Fin (m' + 1) → Block n |
                Fin.cons A₀ A' ∈ {A | D ⊆ highMultiplicitySet (r' + 1) A}} ⊆
                {A' | D ⊆ highMultiplicitySet r' A'} := fun A' hA' σ hσ => by
              have hge := mem_highMultiplicitySet.mp (hA' hσ)
              rw [multiplicity_cons, ite_eq_left (hDA₀ hσ)] at hge
              exact mem_highMultiplicitySet.mpr (by omega)
            exact (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub)).trans (ih (by omega) (by omega) hD)
          · rw [ite_eq_right hDA₀]
            have hD' : D \ A₀ ∈ diffFamilyLe (t + 1) 𝓜 := by
              obtain ⟨i, hi, hDi⟩ := mem_diffFamilyLe_iff.mp hD
              exact subset_diffFamilyLe (Nat.succ_le_succ hi) 𝓜
                (sdiff_mem_diffFamily_succ hDi (hsupp A₀ hA₀) (Finset.sdiff_nonempty.mpr hDA₀))
            have hsub : {A' : Fin (m' + 1) → Block n |
                Fin.cons A₀ A' ∈ {A | D ⊆ highMultiplicitySet (r' + 1) A}} ⊆
                {A' | D \ A₀ ⊆ highMultiplicitySet (r' + 1) A'} := fun A' hA' σ hσ => by
              obtain ⟨hσD, hσA₀⟩ := Finset.mem_sdiff.mp hσ
              have hge := mem_highMultiplicitySet.mp (hA' hσD)
              rw [multiplicity_cons, ite_eq_right hσA₀, zero_add] at hge
              exact mem_highMultiplicitySet.mpr hge
            exact (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub)).trans (ih (by omega) (by omega) hD')
        · simp [(ν.apply_eq_zero_iff A₀).mpr hA₀]
      · calc ∑ A₀ : Block n, (ν A₀).toReal *
                (if D ⊆ A₀ then binomTail (m' + 1) p r' else binomTail (m' + 1) p (r' + 1))
            = q * binomTail (m' + 1) p r' + (1 - q) * binomTail (m' + 1) p (r' + 1) := hcombine
          _ ≤ (p : ℝ) * binomTail (m' + 1) p r' +
                (1 - (p : ℝ)) * binomTail (m' + 1) p (r' + 1) := by nlinarith
          _ = binomTail (m' + 2) p (r' + 1) := (binomTail_succ_succ (m' + 1) p r').symm

end Lemma3

/-! ### Lemma 4, Lemma 1, and Lemma 2 ([McGuire2026], Sections 2.1 & 3) -/

section Lemmas412

private theorem two_le_log_sixteen : (2 : ℝ) ≤ Real.log 16 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hhalf
    have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos (1 / 2 : ℝ))).mp hhalf
    linarith
  have hpow : Real.exp (2 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [hpow]
  calc (Real.exp (1 / 2 : ℝ)) ^ (4 : ℕ)
      ≤ (2 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4
    _ = 16 := by norm_num

/-- Per-coordinate bad-event bound in Lemma 4 ([McGuire2026], Section 3): for each index `i`,
`Pr[𝓜[Z_r(A) ∪ A_i] ≠ 𝓜[A_i]] ≤ |𝓜| · binomTail (k - 1) p r`. -/
private theorem prob_inducedFamily_union_ne_le {n k r : ℕ} (hk2 : 2 ≤ k)
    {𝓜 : Finset (Block n)} (h𝓜pos : ∀ S ∈ 𝓜, S.Nonempty)
    {p : unitInterval} {ν : PMF (Block n)} (hsupp : ∀ S ∈ ν.support, S ∈ 𝓜)
    (hsmooth : IsDiffSmoothLe (p : ℝ) k 𝓜 ν) (i : Fin k) :
    ((Probability.PMF.pi fun _ : Fin k => ν).toOuterMeasure
      {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)}).toReal ≤
      (#𝓜 : ℝ) * binomTail (k - 1) p r := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hev2_zero :
      ((Probability.PMF.pi fun _ : Fin (m + 1) => ν).toOuterMeasure
        {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A 0) ≠ inducedFamily 𝓜 (A 0)}).toReal ≤
        (#𝓜 : ℝ) * binomTail m p r := by
    rw [toOuterMeasure_pi_fin_succ_toReal]
    refine (Finset.sum_le_sum
      (g := fun A₀ : Block n => (ν A₀).toReal * ((#𝓜 : ℝ) * binomTail m p r))
      fun A₀ _ => ?_).trans_eq (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    by_cases hA₀ : A₀ ∈ ν.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hcov : ∀ A' ∈ {A' : Fin m → Block n |
          Fin.cons A₀ A' ∈ {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A 0) ≠
            inducedFamily 𝓜 (A 0)}},
          ∃ S ∈ 𝓜, A' ∈ {A' | ¬ S ⊆ A₀ ∧ S \ A₀ ⊆ highMultiplicitySet r A'} := by
        intro A' hA'
        have hne : inducedFamily 𝓜 (highMultiplicitySet r (Fin.cons A₀ A') ∪ A₀) ≠
            inducedFamily 𝓜 A₀ := by simpa only [Set.mem_ofPred_eq, Fin.cons_zero] using hA'
        have hnot_sub : ¬ inducedFamily 𝓜 (highMultiplicitySet r (Fin.cons A₀ A') ∪ A₀) ⊆
            inducedFamily 𝓜 A₀ :=
          fun h => hne (Finset.Subset.antisymm h (inducedFamily_mono Finset.subset_union_right))
        obtain ⟨S, hS1, hS2⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨hS𝓜, hSsub⟩ := mem_inducedFamily.mp hS1
        refine ⟨S, hS𝓜, fun h => hS2 (mem_inducedFamily.mpr ⟨hS𝓜, h⟩), fun σ hσ => ?_⟩
        obtain ⟨hσS, hσA₀⟩ := Finset.mem_sdiff.mp hσ
        have hge := mem_highMultiplicitySet.mp
          ((Finset.mem_union.mp (hSsub hσS)).resolve_right hσA₀)
        rw [multiplicity_cons, ite_eq_right hσA₀, zero_add] at hge
        exact mem_highMultiplicitySet.mpr hge
      have hperS (S : Block n) (hS : S ∈ 𝓜) :
          ((Probability.PMF.pi fun _ : Fin m => ν).toOuterMeasure
            {A' | ¬ S ⊆ A₀ ∧ S \ A₀ ⊆ highMultiplicitySet r A'}).toReal ≤ binomTail m p r := by
        by_cases hSA₀ : S ⊆ A₀
        · have hempty : {A' : Fin m → Block n |
              ¬ S ⊆ A₀ ∧ S \ A₀ ⊆ highMultiplicitySet r A'} = ∅ := by ext A'; simp [hSA₀]
          rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          exact binomTail_nonneg m p r
        · have hD : S \ A₀ ∈ diffFamily 1 𝓜 :=
            sdiff_mem_diffFamily_succ (mem_diffFamily_zero.mpr ⟨hS, h𝓜pos S hS⟩)
              (hsupp A₀ hA₀) (Finset.sdiff_nonempty.mpr hSA₀)
          have hsub : {A' : Fin m → Block n | ¬ S ⊆ A₀ ∧ S \ A₀ ⊆ highMultiplicitySet r A'} ⊆
              {A' | S \ A₀ ⊆ highMultiplicitySet r A'} := fun _ h => h.2
          exact (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hsub)).trans
            (prob_subset_highMultiplicitySet_le_binomTail (p := p) hsupp hsmooth hm1
              (t := 1) (by omega) (subset_diffFamilyLe le_rfl 𝓜 hD))
      exact Probability.PMF.toOuterMeasure_toReal_le_card_mul
        (Probability.PMF.pi fun _ : Fin m => ν) 𝓜
        (fun S => {A' | ¬ S ⊆ A₀ ∧ S \ A₀ ⊆ highMultiplicitySet r A'}) hcov hperS
    · simp [(ν.apply_eq_zero_iff A₀).mpr hA₀]
  let e : Fin (m + 1) ≃ Fin k := (finCongr hm.symm).trans (Equiv.swap (finCongr hm.symm 0) i)
  have he0 : e 0 = i := by simp [e]
  have hmap : (Probability.PMF.pi fun _ : Fin k => ν).map (fun A : Fin k → Block n => A ∘ e) =
      Probability.PMF.pi (fun _ : Fin (m + 1) => ν) := by
    ext B
    rw [PMF.map_apply, tsum_eq_single (B ∘ e.symm)]
    · rw [ite_eq_left (by funext j; simp)]
      simp only [Probability.PMF.pi_apply, Function.comp_apply]
      exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
    · intro A hA
      rw [ite_eq_right fun h => hA (by funext j; simpa using (congrFun h (e.symm j)).symm)]
  have hmult (A : Fin k → Block n) : highMultiplicitySet r (A ∘ e) = highMultiplicitySet r A := by
    ext σ
    simp only [mem_highMultiplicitySet, multiplicity_eq_sum]
    have hsum : (∑ j : Fin (m + 1), if σ ∈ A (e j) then (1 : ℕ) else 0) =
        ∑ j : Fin k, if σ ∈ A j then 1 else 0 := Fintype.sum_equiv e _ _ fun _ => rfl
    rw [show (∑ j : Fin (m + 1), if σ ∈ (A ∘ e) j then (1 : ℕ) else 0) = _ from hsum]
  have hpre :
      {A : Fin k → Block n |
        inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)} =
      (fun A : Fin k → Block n => A ∘ e) ⁻¹'
        {B | inducedFamily 𝓜 (highMultiplicitySet r B ∪ B 0) ≠ inducedFamily 𝓜 (B 0)} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmult, Function.comp_apply, he0]
  rw [hpre, ← _root_.PMF.toOuterMeasure_map_apply, hmap, show k - 1 = m by omega]
  exact hev2_zero

/-- **McGuire Lemma 4** ([McGuire2026], Section 3): for a nonempty family `𝓜` of nonempty blocks
with `s = #𝓜`, `0 < p ≤ 1/2`, `k = ⌈12 p⁻¹ ln(16s)⌉`, `r = ⌈3kp/2⌉`, and a distribution `ν` on `𝓜`
that is `p`-smooth with respect to `k`-differences, there exist `A : Fin k → Block n` in
`supp(ν)` whose high-multiplicity set `Z = Z_r(A)` satisfies:
1. `𝓜[Z] = ∅`,
2. `𝓜[Z ∪ A i] = 𝓜[A i]` for at least `7k / 8` indices `i : Fin k`,
3. `multiplicity A σ < 3kp / 2` for every `σ ∉ Z`. -/
theorem exists_tuple_good_highMultiplicitySet {n : ℕ} {𝓜 : Finset (Block n)}
    (h𝓜ne : 𝓜.Nonempty) (h𝓜pos : ∀ S ∈ 𝓜, S.Nonempty)
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) {ν : PMF (Block n)}
    (hsupp : ∀ S ∈ ν.support, S ∈ 𝓜)
    (hsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))) 𝓜 ν) :
    let k := Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))
    let r := Nat.ceil (3 * (k : ℝ) * p / 2)
    ∃ A : Fin k → Block n,
      (∀ i, A i ∈ ν.support) ∧
      inducedFamily 𝓜 (highMultiplicitySet r A) = ∅ ∧
      (7 * (k : ℝ) / 8) ≤
        (#(Finset.univ.filter fun i : Fin k =>
          inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) = inducedFamily 𝓜 (A i)) : ℝ) ∧
      ∀ σ ∉ highMultiplicitySet r A, (multiplicity A σ : ℝ) < 3 * (k : ℝ) * p / 2 := by
  classical
  intro k r
  have hsmooth' : IsDiffSmoothLe p k 𝓜 ν := hsmooth
  set s : ℕ := #𝓜
  have hs1 : 1 ≤ s := Finset.card_pos.mpr h𝓜ne
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hlog : (2 : ℝ) ≤ Real.log (16 * (s : ℝ)) :=
    two_le_log_sixteen.trans (Real.log_le_log (by norm_num) (by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      linarith))
  have hk_ge_real : 12 * p⁻¹ * Real.log (16 * (s : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : 2 ≤ k := by
    have hpinv : (2 : ℝ) ≤ p⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hp0]
      linarith
    have hge : (48 : ℝ) ≤ (k : ℝ) := by nlinarith
    have : 48 ≤ k := by exact_mod_cast hge
    omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let pI : unitInterval := ⟨p, hp0.le, hp_half.trans (by norm_num)⟩
  have hkp : Real.log (16 * (s : ℝ)) ≤ (k : ℝ) * p / 12 := by
    have hmul := mul_le_mul_of_nonneg_right hk_ge_real hp0.le
    have hsimp : 12 * p⁻¹ * Real.log (16 * (s : ℝ)) * p = 12 * Real.log (16 * (s : ℝ)) := by
      field_simp [hp0.ne']
    linarith
  have hbt_le {m : ℕ} (hmk : m ≤ k) : binomTail m pI r ≤ (16 * (s : ℝ))⁻¹ := by
    refine (binomTail_le_exp_of_le_of_three_halves hmk pI (Nat.le_ceil _)).trans ?_
    calc Real.exp (-((k : ℝ) * p / 12))
        ≤ Real.exp (-Real.log (16 * (s : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (16 * (s : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  set π := Probability.PMF.pi fun _ : Fin k => ν
  -- Event 1: some `S ∈ 𝓜` is contained in `Z_r(A)`.
  have hev1 : (π.toOuterMeasure {A | ∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A}).toReal ≤ 1 / 16 := by
    have hle := Probability.PMF.toOuterMeasure_toReal_le_card_mul π 𝓜
      (E := {A | ∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A})
      (fun S => {A | S ⊆ highMultiplicitySet r A})
      (fun A hA => hA)
      (fun S hS =>
        (prob_subset_highMultiplicitySet_le_binomTail (p := pI) hsupp hsmooth'
          (m := k) (t := 0) (r := r) (by omega) (by omega)
          (subset_diffFamilyLe le_rfl 𝓜 (mem_diffFamily_zero.mpr ⟨hS, h𝓜pos S hS⟩))).trans
          (hbt_le le_rfl))
    calc (π.toOuterMeasure {A | ∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A}).toReal
        ≤ (s : ℝ) * (16 * (s : ℝ))⁻¹ := hle
      _ = 1 / 16 := by field_simp [hspos.ne']
  -- Event 2: per-coordinate bad probability bound from `prob_inducedFamily_union_ne_le`.
  have hev2_coord (i : Fin k) :
      (π.toOuterMeasure
        {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)}).toReal ≤
        1 / 16 := by
    calc (π.toOuterMeasure
          {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)}).toReal
        ≤ (s : ℝ) * binomTail (k - 1) pI r :=
          prob_inducedFamily_union_ne_le (r := r) hk2 h𝓜pos (p := pI) hsupp hsmooth' i
      _ ≤ (s : ℝ) * (16 * (s : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (hbt_le (by omega)) (Nat.cast_nonneg s)
      _ = 1 / 16 := by field_simp [hspos.ne']
  -- Markov's inequality on the fraction of bad indices `score A`.
  let score : (Fin k → Block n) → ℝ := fun A =>
    (#(Finset.univ.filter fun i : Fin k =>
      inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)) : ℝ) / (k : ℝ)
  have hscore0 (A : Fin k → Block n) : 0 ≤ score A := by positivity
  have hscore1 (A : Fin k → Block n) : score A ≤ 1 := by
    rw [div_le_one hkpos]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)
  have hexp_score : ∑' A : Fin k → Block n, (π A).toReal * score A ≤ 1 / 16 := by
    rw [tsum_fintype]
    have hswap :
        ∑ A : Fin k → Block n, (π A).toReal * score A =
          (∑ i : Fin k,
            (π.toOuterMeasure
              {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠
                inducedFamily 𝓜 (A i)}).toReal) / (k : ℝ) := by
      simp_rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
      congr 1
      simp only [score, Finset.sum_boole]
    rw [hswap, div_le_iff₀ hkpos]
    calc ∑ i : Fin k,
            (π.toOuterMeasure
              {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠
                inducedFamily 𝓜 (A i)}).toReal
        ≤ ∑ _i : Fin k, (1 / 16 : ℝ) := Finset.sum_le_sum fun i _ => hev2_coord i
      _ = (k : ℝ) * (1 / 16) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = 1 / 16 * (k : ℝ) := mul_comm _ _
  have hev2 : (π.toOuterMeasure {A | (1 / 8 : ℝ) ≤ score A}).toReal ≤ 1 / 2 := by
    have hmk := Probability.PMF.toOuterMeasure_toReal_le_tsum_div π hscore0 hscore1
      (t := 1 / 8) (by norm_num)
    exact hmk.trans (by linarith)
  -- Union bound of Event 1 and Event 2.
  let bad := {A : Fin k → Block n |
    (∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A) ∨ (1 / 8 : ℝ) ≤ score A}
  have hbad_lt : (π.toOuterMeasure bad).toReal < 1 := by
    have hadd := Probability.PMF.toOuterMeasure_toReal_le_add π (E := bad)
      (s := {A | ∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A})
      (t := {A | (1 / 8 : ℝ) ≤ score A}) (fun _ h => h)
    linarith
  have hgood_pos : 0 < (π.toOuterMeasure badᶜ).toReal := by
    have := Probability.PMF.toOuterMeasure_toReal_add_compl π bad
    linarith
  obtain ⟨A, hAgood, hAsupp⟩ := (Probability.PMF.toOuterMeasure_toReal_pos_iff π _).mp hgood_pos
  have hAsupp' : ∀ i, A i ∈ ν.support := (Probability.PMF.mem_support_pi_iff _ A).mp hAsupp
  have hnot1 : ¬ ∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A := fun h => hAgood (Or.inl h)
  have hnot2 : ¬ (1 / 8 : ℝ) ≤ score A := fun h => hAgood (Or.inr h)
  refine ⟨A, hAsupp', ?_, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hS𝓜, hSsub⟩ := mem_inducedFamily.mp hS
    exact hnot1 ⟨S, hS𝓜, hSsub⟩
  · have hlt : score A < 1 / 8 := lt_of_not_ge hnot2
    have hbad_lt' :
        (#(Finset.univ.filter fun i : Fin k =>
          inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)) : ℝ) <
          (k : ℝ) / 8 := by
      have := (div_lt_iff₀ hkpos).mp hlt
      linarith
    have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin k => inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) = inducedFamily 𝓜 (A i))
    rw [Finset.card_fin] at hcompl
    have hcompl_r :
        (#(Finset.univ.filter fun i : Fin k =>
          inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) = inducedFamily 𝓜 (A i)) : ℝ) +
        (#(Finset.univ.filter fun i : Fin k =>
          inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)) : ℝ) =
        (k : ℝ) := by exact_mod_cast hcompl
    linarith
  · intro σ hσ
    have hlt : multiplicity A σ < r := by
      rw [mem_highMultiplicitySet] at hσ
      omega
    exact Nat.lt_ceil.mp hlt

/-- **McGuire Lemma 1 (distribution form)** ([McGuire2026], Section 2.1 & 3): if `f` is a
non-constant Boolean function, `0 < p ≤ 1/2`, `t = ⌈12 p⁻¹ ln(16 spar(f))⌉`, and `μ` is a
`p`-smooth distribution on `𝓜(f)` with respect to `t`-differences, then there exist an input
`xZ : BitString n` and a `(12p / 7)`-coordinate-smooth distribution `ρ` supported on `𝒲(f, xZ)`. -/
theorem exists_coordSmooth_of_isDiffSmoothLe {n : ℕ} {f : BooleanFunction n}
    (hnc : ∃ x y, f x ≠ f y) {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    {μ : PMF (Block n)}
    (hsupp : ∀ S ∈ μ.support, S ∈ nonemptyMonomialSupport fun x => bitVal ℝ (f x))
    (hsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (sparsity f : ℝ))))
      (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) μ) :
    ∃ (xZ : BitString n) (ρ : PMF (Block n)),
      (∀ B ∈ ρ.support, IsMonotoneSensitiveBlock f xZ B) ∧
      IsCoordSmooth (12 * p / 7) ρ := by
  classical
  set 𝓜 := nonemptyMonomialSupport fun x => bitVal ℝ (f x)
  have hs_pos : 0 < sparsity f := by
    by_contra h0
    have h0' : sparsity f = 0 := by omega
    have hconst := (sparsity_eq_zero_iff f).mp h0'
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (hconst x y)
  have h𝓜ne : 𝓜.Nonempty := Finset.card_pos.mp hs_pos
  have h𝓜pos : ∀ S ∈ 𝓜, S.Nonempty := fun S hS => (mem_nonemptyMonomialSupport.mp hS).1
  -- Map each `S` to an inclusion-minimal element of `𝓜[S]` (or `S` if `𝓜[S] = ∅`).
  let minSub (S : Block n) : Block n :=
    if h : (inducedFamily 𝓜 S).Nonempty then
      Classical.choose (Finset.exists_min_image (inducedFamily 𝓜 S) Finset.card h)
    else S
  have hmin_sub (S : Block n) : minSub S ⊆ S := by
    unfold minSub
    by_cases h : (inducedFamily 𝓜 S).Nonempty
    · rw [dite_eq_left h]
      have hspec := Classical.choose_spec
        (Finset.exists_min_image (inducedFamily 𝓜 S) Finset.card h)
      exact (mem_inducedFamily.mp hspec.1).2
    · rw [dite_eq_right h]
  have hmin_mem {S : Block n} (hS : S ∈ 𝓜) : minSub S ∈ 𝓜 := by
    have hne : (inducedFamily 𝓜 S).Nonempty := ⟨S, mem_inducedFamily.mpr ⟨hS, Subset.rfl⟩⟩
    unfold minSub
    rw [dite_eq_left hne]
    exact (mem_inducedFamily.mp
      (Classical.choose_spec (Finset.exists_min_image (inducedFamily 𝓜 S) Finset.card hne)).1).1
  have hmin_induced {S : Block n} (hS : S ∈ 𝓜) : inducedFamily 𝓜 (minSub S) = {minSub S} := by
    have hne : (inducedFamily 𝓜 S).Nonempty := ⟨S, mem_inducedFamily.mpr ⟨hS, Subset.rfl⟩⟩
    have hspec := Classical.choose_spec
      (Finset.exists_min_image (inducedFamily 𝓜 S) Finset.card hne)
    have hEq : minSub S =
        Classical.choose (Finset.exists_min_image (inducedFamily 𝓜 S) Finset.card hne) := by
      unfold minSub
      rw [dite_eq_left hne]
    ext T
    rw [mem_inducedFamily, Finset.mem_singleton]
    constructor
    · rintro ⟨hT𝓜, hTsub⟩
      have hTin : T ∈ inducedFamily 𝓜 S := mem_inducedFamily.mpr ⟨hT𝓜, hTsub.trans (hmin_sub S)⟩
      have hcard : #(minSub S) ≤ #T := by
        rw [hEq]
        exact hspec.2 T hTin
      exact Finset.eq_of_subset_of_card_le hTsub hcard
    · rintro rfl
      exact ⟨hmin_mem hS, Subset.rfl⟩
  let ν : PMF (Block n) := μ.map minSub
  have hνsupp : ∀ T ∈ ν.support, T ∈ 𝓜 ∧ inducedFamily 𝓜 T = {T} := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := (PMF.mem_support_map_iff minSub μ T).mp hT
    exact ⟨hmin_mem (hsupp S hS), hmin_induced (hsupp S hS)⟩
  have hνsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))) 𝓜 ν := by
    intro D hD
    have hsub : {S : Block n | D ⊆ minSub S} ⊆ {S : Block n | D ⊆ S} :=
      fun S hS => hS.trans (hmin_sub S)
    have heq : (ν.toOuterMeasure {T : Block n | D ⊆ T}).toReal =
        (μ.toOuterMeasure {S : Block n | D ⊆ minSub S}).toReal := by
      have : {S : Block n | D ⊆ minSub S} = minSub ⁻¹' {T : Block n | D ⊆ T} := rfl
      rw [this, ← _root_.PMF.toOuterMeasure_map_apply]
    rw [heq]
    exact (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)).trans (hsmooth D hD)
  set t := Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))
  set r := Nat.ceil (3 * (t : ℝ) * p / 2)
  obtain ⟨A, hAsupp, hZempty, hgood_card, hmult_lt⟩ :=
    exists_tuple_good_highMultiplicitySet h𝓜ne h𝓜pos hp0 hp_half (fun T hT => (hνsupp T hT).1)
      hνsmooth
  set Z := highMultiplicitySet r A
  set G := Finset.univ.filter fun i : Fin t =>
    inducedFamily 𝓜 (Z ∪ A i) = inducedFamily 𝓜 (A i)
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have h1 : (1 : ℝ) ≤ (#𝓜 : ℝ) := by exact_mod_cast hs_pos
    have hlog : (2 : ℝ) ≤ Real.log (16 * (#𝓜 : ℝ)) :=
      two_le_log_sixteen.trans (Real.log_le_log (by norm_num) (by linarith))
    have hpos : 0 < 12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)) := by positivity
    exact hpos.trans_le (Nat.le_ceil _)
  have hGpos : (0 : ℝ) < (#G : ℝ) := by linarith
  have hGne : G.Nonempty := Finset.card_pos.mp (by exact_mod_cast hGpos)
  let xZ : BitString n := fun j => decide (j ∈ Z)
  let ρ : PMF (Block n) := (Probability.PMF.uniformOfFinset G hGne).map fun i => A i \ Z
  refine ⟨xZ, ρ, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, hiG, rfl⟩ := (PMF.mem_support_map_iff _ _ B).mp hB
    rw [Probability.PMF.mem_support_uniformOfFinset_iff] at hiG
    have hi_eq : inducedFamily 𝓜 (Z ∪ A i) = inducedFamily 𝓜 (A i) :=
      (Finset.mem_filter.mp hiG).2
    refine ⟨fun j hj => by
      simp [xZ, (Finset.mem_sdiff.mp hj).2], ?_⟩
    have hflip : flipBlock (A i \ Z) xZ = fun j => decide (j ∈ Z ∪ A i) := by
      funext j
      by_cases hjZ : j ∈ Z <;> by_cases hjA : j ∈ A i <;> simp [flipBlock, xZ, hjZ, hjA]
    intro hfeq
    have hval := congrArg (bitVal ℝ) hfeq
    rw [hflip] at hval
    have h1 := apply_indicator_eq_const_add_sum_induced (fun x => bitVal ℝ (f x)) (Z ∪ A i)
    have h2 := apply_indicator_eq_const_add_sum_induced (fun x => bitVal ℝ (f x)) Z
    change bitVal ℝ (f fun j => decide (j ∈ Z ∪ A i)) =
      bitVal ℝ (f fun _ => false) + ∑ S ∈ inducedFamily 𝓜 (Z ∪ A i),
        monomialCoeff (fun x => bitVal ℝ (f x)) S at h1
    change bitVal ℝ (f xZ) =
      bitVal ℝ (f fun _ => false) + ∑ S ∈ inducedFamily 𝓜 Z,
        monomialCoeff (fun x => bitVal ℝ (f x)) S at h2
    rw [hZempty, Finset.sum_empty, add_zero] at h2
    rw [hi_eq, (hνsupp (A i) (hAsupp i)).2, Finset.sum_singleton] at h1
    have hnz : monomialCoeff (fun x => bitVal ℝ (f x)) (A i) ≠ 0 :=
      (mem_nonemptyMonomialSupport.mp (hνsupp (A i) (hAsupp i)).1).2
    apply hnz
    linarith
  · intro σ
    by_cases hσZ : σ ∈ Z
    · have hempty : {i : Fin t | σ ∈ A i \ Z} = ∅ := by
        ext i
        simp [hσZ]
      have hpre : (fun i : Fin t => A i \ Z) ⁻¹' {B : Block n | σ ∈ B} =
          {i : Fin t | σ ∈ A i \ Z} := rfl
      rw [show ρ = (Probability.PMF.uniformOfFinset G hGne).map fun i => A i \ Z from rfl,
        _root_.PMF.toOuterMeasure_map_apply, hpre, hempty, MeasureTheory.measure_empty,
        ENNReal.toReal_zero]
      positivity
    · have hpre : (fun i : Fin t => A i \ Z) ⁻¹' {B : Block n | σ ∈ B} =
          {i : Fin t | σ ∈ A i \ Z} := rfl
      rw [show ρ = (Probability.PMF.uniformOfFinset G hGne).map fun i => A i \ Z from rfl,
        _root_.PMF.toOuterMeasure_map_apply, hpre,
        Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
      have hcard_le : #(G.filter (· ∈ {i : Fin t | σ ∈ A i \ Z})) ≤ multiplicity A σ := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_sdiff] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2.1⟩
      have hnum : (#(G.filter (· ∈ {i : Fin t | σ ∈ A i \ Z})) : ℝ) ≤ 3 * (t : ℝ) * p / 2 :=
        (Nat.cast_le.mpr hcard_le).trans (hmult_lt σ hσZ).le
      calc (#(G.filter (· ∈ {i : Fin t | σ ∈ A i \ Z})) : ℝ) / (#G : ℝ)
          ≤ (3 * (t : ℝ) * p / 2) / (7 * (t : ℝ) / 8) :=
            div_le_div₀ (by positivity) hnum (by positivity) hgood_card
        _ = 12 * p / 7 := by field_simp [htpos.ne']; ring

/-- **McGuire Lemma 1 (`FMBS` bound)** ([McGuire2026], Section 2.1): if `f` is non-constant,
`0 < p ≤ 1/2`, `t = ⌈12 p⁻¹ ln(16 spar(f))⌉`, and `μ` is `p`-smooth on `𝓜(f)` with respect to
`t`-differences, then `7 / (12p) ≤ FMBS(f)`. -/
theorem le_fmbs_of_isDiffSmoothLe {n : ℕ} {f : BooleanFunction n}
    (hnc : ∃ x y, f x ≠ f y) {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    {μ : PMF (Block n)}
    (hsupp : ∀ S ∈ μ.support, S ∈ nonemptyMonomialSupport fun x => bitVal ℝ (f x))
    (hsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (sparsity f : ℝ))))
      (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) μ) :
    7 / (12 * p) ≤ fractionalMonotoneBlockSensitivity f := by
  obtain ⟨xZ, ρ, hρsupp, hρsmooth⟩ :=
    exists_coordSmooth_of_isDiffSmoothLe hnc hp0 hp_half hsupp hsmooth
  have hinv := inv_le_fractionalMonotoneBlockSensitivityAt_of_isCoordSmooth
    (by positivity : 0 < 12 * p / 7) hρsupp hρsmooth
  have heq : (12 * p / 7)⁻¹ = 7 / (12 * p) := by field_simp
  rw [heq] at hinv
  exact hinv.trans (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f xZ)

/-- **McGuire Lemma 2 (Popular difference lemma)** ([McGuire2026], Section 2.1): for every
non-constant Boolean function `f : BooleanFunction n` with `b = FMBS(f)`, `s = spar(f)`, and
`t = ⌈24 b ln(16 s)⌉`, and every distribution `μ` supported on `𝓜(f)`, there exists a short
difference `B ∈ 𝒟_t(𝓜(f))` with `Pr_{S ~ μ}[B ⊆ S] ≥ 1 / (2b)`. -/
theorem exists_popular_diff {n : ℕ} {f : BooleanFunction n} (hnc : ∃ x y, f x ≠ f y)
    {μ : PMF (Block n)}
    (hsupp : ∀ S ∈ μ.support, S ∈ nonemptyMonomialSupport fun x => bitVal ℝ (f x)) :
    let b := fractionalMonotoneBlockSensitivity f
    let t := Nat.ceil (24 * b * Real.log (16 * (sparsity f : ℝ)))
    ∃ B ∈ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (f x)),
      (2 * b)⁻¹ ≤ (μ.toOuterMeasure {S : Block n | B ⊆ S}).toReal := by
  intro b t
  have hb1 : 1 ≤ b := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hnc
  have hbpos : 0 < b := by linarith
  by_contra hnone
  push Not at hnone
  let p : ℝ := (2 * b)⁻¹
  have hp0 : 0 < p := by positivity
  have hp_half : p ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have ht_eq : Nat.ceil (12 * p⁻¹ * Real.log (16 * (sparsity f : ℝ))) = t := by
    have hcoeff : 12 * p⁻¹ = 24 * b := by
      simp only [p, inv_inv]
      ring
    rw [hcoeff]
  have hsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (sparsity f : ℝ))))
      (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) μ := by
    rw [ht_eq]
    intro B hB
    exact (hnone B hB).le
  have hfmbs := le_fmbs_of_isDiffSmoothLe hnc hp0 hp_half hsupp hsmooth
  have hval : 7 / (12 * p) = 7 * b / 6 := by
    simp only [p]
    field_simp [hbpos.ne']
    ring
  rw [hval] at hfmbs
  linarith

end Lemmas412

end Cslib.QueryComplexity
