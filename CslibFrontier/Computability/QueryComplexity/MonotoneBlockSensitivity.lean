/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.DegreeSeparation
public import CslibFrontier.Computability.QueryComplexity.FractionalBlockSensitivity
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.BooleanAnalysis.MonomialSparsity
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Computability.QueryComplexity.Monotone
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Monotone block sensitivity and fractional monotone block sensitivity

For a Boolean function `f : BooleanFunction n` and an input `x : BitString n`, a block
`B : Block n` is *monotone-sensitive* at `x` (`IsMonotoneSensitiveBlock f x B`) when every bit of
`x` in `B` is `false` and flipping `B` flips `f` (equivalently, `B ⊆ [n] \ supp(x)` is nonempty
and `f(supp(x) ∪ B) ≠ f(supp(x))`; [KnopLovettMcGuireYuan2021b]; [McGuire2026], Sections 2 and
2.2).

* **Monotone block sensitivity** `monotoneBlockSensitivityAt f x` (`MBS(f, x)`) is the maximum
  number of pairwise disjoint monotone-sensitive blocks at `x`, and `monotoneBlockSensitivity f`
  (`MBS(f)`) is its maximum over `x`.
* **Fractional monotone block sensitivity** `fractionalMonotoneBlockSensitivityAt f x`
  (`FMBS(f, x)`) is the optimum of the fractional packing linear program over monotone-sensitive
  blocks at `x` with total weight at most `1` through each coordinate, and
  `fractionalMonotoneBlockSensitivity f` (`FMBS(f)`) is its maximum over `x`.
* **Smooth distribution equivalence** ([McGuire2026], Section 2): a distribution `ν` on blocks is
  `p`-smooth with respect to coordinates (`IsCoordSmooth p ν`) when `Pr_{B ~ ν}[i ∈ B] ≤ p` for
  every coordinate `i`. Because the packing polytope is compact, `FMBS(f, x)` is attained by an
  optimal packing (`exists_optimal_monotoneFractionalPacking`); rescaling yields a
  `(FMBS(f, x))⁻¹`-smooth distribution over `monotoneSensitiveBlocks f x`
  (`exists_isCoordSmooth_of_pos`), and conversely any `p`-smooth distribution over
  `monotoneSensitiveBlocks f x` certifies `p⁻¹ ≤ FMBS(f, x)`
  (`inv_le_fractionalMonotoneBlockSensitivityAt_of_isCoordSmooth`).

## Main definitions

* `Cslib.QueryComplexity.IsMonotoneSensitiveBlock`, `Cslib.QueryComplexity.monotoneSensitiveBlocks`:
  monotone-sensitive blocks `𝒲(f, x)`.
* `Cslib.QueryComplexity.monotoneBlockSensitivityAt`,
  `Cslib.QueryComplexity.monotoneBlockSensitivity`: `MBS(f, x)` and `MBS(f)`.
* `Cslib.QueryComplexity.IsMonotoneFractionalPacking`: feasible packings for `FMBS(f, x)`.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivityAt`,
  `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity`: `FMBS(f, x)` and `FMBS(f)`.
* `Cslib.QueryComplexity.IsCoordSmooth`: coordinatewise `p`-smoothness of a distribution on sets.

## Main results

* `Cslib.QueryComplexity.monotoneBlockSensitivity_le_blockSensitivity`: `MBS(f) ≤ bs(f)`.
* `Cslib.QueryComplexity.monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity`:
  `MBS(f) ≤ FMBS(f)`.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivityAt_le_fractionalBlockSensitivityAt`,
  `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity`,
  `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_le_certificateComplexity`:
  `FMBS(f, x) ≤ fbs(f, x)` and `FMBS(f) ≤ fbs(f) ≤ C(f)`.
* `Cslib.QueryComplexity.monotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone`,
  `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone`:
  for monotone `f`, `MBS(f) = FMBS(f) = s₀(f)`.
* `Cslib.QueryComplexity.exists_optimal_monotoneFractionalPacking`,
  `Cslib.QueryComplexity.exists_isCoordSmooth_of_pos`,
  `Cslib.QueryComplexity.inv_le_fractionalMonotoneBlockSensitivityAt_of_isCoordSmooth`:
  compactness attainment and equivalence between packings and coordinate-smooth distributions.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_eq_zero_iff`: `FMBS(f) = 0` iff `f`
  is constant.
* `Cslib.QueryComplexity.one_le_fractionalMonotoneBlockSensitivity_of_nonconst`: non-constant `f`
  has `1 ≤ FMBS(f)`.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_restrictOnes_le`:
  `FMBS(restrictOnes Z f) ≤ FMBS(f)`.
* `Cslib.QueryComplexity.monotoneBlockSensitivity_threshold`,
  `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_threshold`,
  `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_threshold_one_right`,
  `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_kushilevitzIter`: exact values
  `MBS(Th^n_j) = FMBS(Th^n_j) = n + 1 - j` (in particular `FMBS(OR_n) = n` and
  `FMBS(AND_n) = 1` vs `bs(AND_n) = n`) and `FMBS(kushilevitzIter t) = 6 ^ t`
  ([McGuire2026], Section 2.2).

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
* [F. Byramji, V. Jha, C. Kayal, R. Mittal, *Relations between monotone complexity measures based
  on decision tree complexity*][ByramjiJhaKayalMittal2025]
-/

public section

namespace Cslib.QueryComplexity

open BitString Finset

variable {n : ℕ}

/-! ### Monotone-sensitive blocks -/

/-- A block `B` is monotone-sensitive for `f` at `x` when every coordinate of `B` is `false` in
`x` and flipping `B` changes the value of `f` ([McGuire2026], Section 2). -/
@[expose] def IsMonotoneSensitiveBlock (f : BooleanFunction n) (x : BitString n)
    (B : Block n) : Prop :=
  (∀ i ∈ B, x i = false) ∧ IsSensitiveBlock f x B

instance (f : BooleanFunction n) (x : BitString n) (B : Block n) :
    Decidable (IsMonotoneSensitiveBlock f x B) :=
  inferInstanceAs (Decidable ((∀ i ∈ B, x i = false) ∧ IsSensitiveBlock f x B))

/-- Every monotone-sensitive block is nonempty. -/
theorem IsMonotoneSensitiveBlock.nonempty {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsMonotoneSensitiveBlock f x B) : B.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  subst h
  exact hB.2 (by simp)

/-- Flipping a monotone-sensitive block `B` at `x` sets the coordinates of `B` to `true`. -/
theorem flipBlock_eq_or_of_forall_false {x : BitString n} {B : Block n}
    (hB : ∀ i ∈ B, x i = false) :
    flipBlock B x = fun i => x i || decide (i ∈ B) := by
  funext i
  by_cases hi : i ∈ B
  · rw [flipBlock_apply_of_mem hi, hB i hi]
    simp [hi]
  · rw [flipBlock_apply_of_notMem hi]
    simp [hi]

/-- Characterization of monotone-sensitive blocks at set indicators `1_X` ([McGuire2026],
Section 2): `B` is disjoint from `X` and `f(X ∪ B) ≠ f(X)`. -/
theorem isMonotoneSensitiveBlock_indicator_iff (f : BooleanFunction n) (X B : Block n) :
    IsMonotoneSensitiveBlock f (fun i => decide (i ∈ X)) B ↔
      Disjoint B X ∧ f (fun i => decide (i ∈ X ∪ B)) ≠ f (fun i => decide (i ∈ X)) := by
  have hdisj : (∀ i ∈ B, decide (i ∈ X) = false) ↔ Disjoint B X := by
    simp [Finset.disjoint_left]
  constructor
  · intro ⟨h0, hsens⟩
    refine ⟨hdisj.mp h0, ?_⟩
    have hfl := flipBlock_eq_or_of_forall_false h0
    have heq : (fun i => decide (i ∈ X) || decide (i ∈ B)) = fun i => decide (i ∈ X ∪ B) := by
      funext i
      by_cases hX : i ∈ X <;> by_cases hB : i ∈ B <;> simp [hX, hB]
    rw [IsSensitiveBlock, hfl, heq] at hsens
    exact hsens
  · intro ⟨hd, hne⟩
    have h0 : ∀ i ∈ B, decide (i ∈ X) = false := hdisj.mpr hd
    refine ⟨h0, ?_⟩
    have hfl := flipBlock_eq_or_of_forall_false h0
    have heq : (fun i => decide (i ∈ X) || decide (i ∈ B)) = fun i => decide (i ∈ X ∪ B) := by
      funext i
      by_cases hX : i ∈ X <;> by_cases hB : i ∈ B <;> simp [hX, hB]
    rw [IsSensitiveBlock, hfl, heq]
    exact hne

/-- The set `𝒲(f, x)` of all blocks to which `f` is monotone-sensitive at `x` ([McGuire2026],
Section 2). -/
@[expose] def monotoneSensitiveBlocks (f : BooleanFunction n) (x : BitString n) :
    Finset (Block n) :=
  Finset.univ.filter (IsMonotoneSensitiveBlock f x)

@[simp]
theorem mem_monotoneSensitiveBlocks {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    B ∈ monotoneSensitiveBlocks f x ↔ IsMonotoneSensitiveBlock f x B := by
  simp [monotoneSensitiveBlocks]

@[simp]
theorem isMonotoneSensitiveBlock_not {f : BooleanFunction n} {x : BitString n} {B : Block n} :
    IsMonotoneSensitiveBlock (fun y => !f y) x B ↔ IsMonotoneSensitiveBlock f x B := by
  simp [IsMonotoneSensitiveBlock, IsSensitiveBlock]

/-! ### Monotone block sensitivity `MBS` -/

/-- A family of pairwise disjoint monotone-sensitive blocks for `f` at `x`. -/
@[expose] def IsMonotoneSensitiveFamily (f : BooleanFunction n) (x : BitString n)
    (F : Finset (Block n)) : Prop :=
  (∀ B ∈ F, IsMonotoneSensitiveBlock f x B) ∧ (F : Set (Block n)).PairwiseDisjoint id

instance (f : BooleanFunction n) (x : BitString n) (F : Finset (Block n)) :
    Decidable (IsMonotoneSensitiveFamily f x F) :=
  decidable_of_iff ((∀ B ∈ F, IsMonotoneSensitiveBlock f x B) ∧
    ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q) Iff.rfl

/-- All pairwise-disjoint families of monotone-sensitive blocks at `x`. -/
@[expose] def monotoneSensitiveFamilies (f : BooleanFunction n) (x : BitString n) :
    Finset (Finset (Block n)) :=
  Finset.univ.filter (IsMonotoneSensitiveFamily f x)

@[simp]
theorem mem_monotoneSensitiveFamilies {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} :
    F ∈ monotoneSensitiveFamilies f x ↔ IsMonotoneSensitiveFamily f x F := by
  simp [monotoneSensitiveFamilies]

/-- The monotone block sensitivity `MBS(f, x)` of `f` at `x` ([KnopLovettMcGuireYuan2021b];
[McGuire2026], Section 2.2). -/
@[expose] def monotoneBlockSensitivityAt (f : BooleanFunction n) (x : BitString n) : ℕ :=
  (monotoneSensitiveFamilies f x).sup Finset.card

/-- The monotone block sensitivity `MBS(f) = max_x MBS(f, x)` ([McGuire2026], Section 2.2). -/
@[expose] def monotoneBlockSensitivity (f : BooleanFunction n) : ℕ :=
  Finset.univ.sup (monotoneBlockSensitivityAt f)

theorem card_le_monotoneBlockSensitivityAt {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} (h : IsMonotoneSensitiveFamily f x F) :
    F.card ≤ monotoneBlockSensitivityAt f x :=
  Finset.le_sup (mem_monotoneSensitiveFamilies.mpr h)

theorem monotoneBlockSensitivityAt_le_monotoneBlockSensitivity (f : BooleanFunction n)
    (x : BitString n) : monotoneBlockSensitivityAt f x ≤ monotoneBlockSensitivity f :=
  Finset.le_sup (Finset.mem_univ x)

theorem card_le_monotoneBlockSensitivity {f : BooleanFunction n} {x : BitString n}
    {F : Finset (Block n)} (h : IsMonotoneSensitiveFamily f x F) :
    F.card ≤ monotoneBlockSensitivity f :=
  (card_le_monotoneBlockSensitivityAt h).trans
    (monotoneBlockSensitivityAt_le_monotoneBlockSensitivity f x)

/-- Pointwise `MBS(f, x) ≤ bs(f, x)`. -/
theorem monotoneBlockSensitivityAt_le_blockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) : monotoneBlockSensitivityAt f x ≤ blockSensitivityAt f x :=
  Finset.sup_mono fun F hF => by
    rw [mem_monotoneSensitiveFamilies] at hF
    exact mem_sensitiveFamilies.mpr ⟨fun B hB => (hF.1 B hB).2, hF.2⟩

/-- `MBS(f) ≤ bs(f)`. -/
theorem monotoneBlockSensitivity_le_blockSensitivity (f : BooleanFunction n) :
    monotoneBlockSensitivity f ≤ blockSensitivity f :=
  Finset.sup_mono_fun fun x _ => monotoneBlockSensitivityAt_le_blockSensitivityAt f x

theorem monotoneBlockSensitivity_not (f : BooleanFunction n) :
    monotoneBlockSensitivity (fun x => !f x) = monotoneBlockSensitivity f := by
  have hAt (x : BitString n) :
      monotoneBlockSensitivityAt (fun y => !f y) x = monotoneBlockSensitivityAt f x := by
    unfold monotoneBlockSensitivityAt monotoneSensitiveFamilies
    congr 1
    ext F
    simp [IsMonotoneSensitiveFamily]
  rw [monotoneBlockSensitivity, monotoneBlockSensitivity, funext hAt]

/-! ### Fractional monotone block sensitivity `FMBS` -/

/-- A feasible fractional packing of monotone-sensitive blocks of `f` at `x`: nonnegative weights
supported on `𝒲(f, x)` with total weight at most `1` through each coordinate ([McGuire2026],
Section 2). -/
@[expose] def IsMonotoneFractionalPacking (f : BooleanFunction n) (x : BitString n)
    (w : Block n → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧ (∀ B, ¬ IsMonotoneSensitiveBlock f x B → w B = 0) ∧
    ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B ≤ 1

/-- Every monotone fractional packing is an ordinary fractional block packing. -/
theorem IsMonotoneFractionalPacking.toIsFractionalBlockPacking {f : BooleanFunction n}
    {x : BitString n} {w : Block n → ℝ} (hw : IsMonotoneFractionalPacking f x w) :
    IsFractionalBlockPacking f x w :=
  ⟨hw.1, fun B hB => hw.2.1 B fun h => hB h.2, hw.2.2⟩

/-- The fractional monotone block sensitivity `FMBS(f, x)` at `x`: the optimum of the fractional
packing program over `𝒲(f, x)` ([McGuire2026], Section 2). -/
@[expose] noncomputable def fractionalMonotoneBlockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) : ℝ :=
  ⨆ w : {w : Block n → ℝ // IsMonotoneFractionalPacking f x w}, ∑ B, w.val B

/-- The fractional monotone block sensitivity `FMBS(f) = max_x FMBS(f, x)` ([McGuire2026],
Section 2). -/
@[expose] noncomputable def fractionalMonotoneBlockSensitivity (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalMonotoneBlockSensitivityAt f)

private theorem isMonotoneFractionalPacking_zero (f : BooleanFunction n) (x : BitString n) :
    IsMonotoneFractionalPacking f x 0 :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

private instance (f : BooleanFunction n) (x : BitString n) :
    Nonempty {w : Block n → ℝ // IsMonotoneFractionalPacking f x w} :=
  ⟨⟨0, isMonotoneFractionalPacking_zero f x⟩⟩

theorem sum_le_card_of_isMonotoneFractionalPacking {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsMonotoneFractionalPacking f x w) : ∑ B, w B ≤ n :=
  sum_le_card_of_isFractionalBlockPacking hw.toIsFractionalBlockPacking

private theorem bddAbove_range_sum_monotone (f : BooleanFunction n) (x : BitString n) :
    BddAbove (Set.range fun w : {w : Block n → ℝ // IsMonotoneFractionalPacking f x w} =>
      ∑ B, w.val B) :=
  ⟨n, by rintro _ ⟨w, rfl⟩; exact sum_le_card_of_isMonotoneFractionalPacking w.property⟩

theorem sum_le_fractionalMonotoneBlockSensitivityAt {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsMonotoneFractionalPacking f x w) :
    ∑ B, w B ≤ fractionalMonotoneBlockSensitivityAt f x :=
  le_ciSup (f := fun w : {w : Block n → ℝ // IsMonotoneFractionalPacking f x w} => ∑ B, w.val B)
    (bddAbove_range_sum_monotone f x) ⟨w, hw⟩

theorem fractionalMonotoneBlockSensitivityAt_le_iff {f : BooleanFunction n} {x : BitString n}
    {c : ℝ} :
    fractionalMonotoneBlockSensitivityAt f x ≤ c ↔
      ∀ w, IsMonotoneFractionalPacking f x w → ∑ B, w B ≤ c := by
  constructor
  · intro h w hw
    exact (sum_le_fractionalMonotoneBlockSensitivityAt hw).trans h
  · intro h
    exact ciSup_le fun w => h w.val w.property

theorem fractionalMonotoneBlockSensitivityAt_nonneg (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalMonotoneBlockSensitivityAt f x := by
  simpa using sum_le_fractionalMonotoneBlockSensitivityAt (isMonotoneFractionalPacking_zero f x)

theorem fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity
    (f : BooleanFunction n) (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x ≤ fractionalMonotoneBlockSensitivity f :=
  Finset.le_sup' (fractionalMonotoneBlockSensitivityAt f) (Finset.mem_univ x)

theorem fractionalMonotoneBlockSensitivity_nonneg (f : BooleanFunction n) :
    0 ≤ fractionalMonotoneBlockSensitivity f :=
  (fractionalMonotoneBlockSensitivityAt_nonneg f fun _ => false).trans
    (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f _)

theorem exists_at_eq_fractionalMonotoneBlockSensitivity (f : BooleanFunction n) :
    ∃ x : BitString n,
      fractionalMonotoneBlockSensitivityAt f x = fractionalMonotoneBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fractionalMonotoneBlockSensitivityAt f)
  exact ⟨x, hx.symm⟩

theorem fractionalMonotoneBlockSensitivityAt_le_fractionalBlockSensitivityAt
    (f : BooleanFunction n) (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x ≤ fractionalBlockSensitivityAt f x :=
  fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun _ hw =>
    sum_le_fractionalBlockSensitivityAt hw.toIsFractionalBlockPacking

/-- `FMBS(f) ≤ fbs(f)`. -/
theorem fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ fractionalBlockSensitivity f :=
  Finset.sup'_le _ _ fun x _ =>
    (fractionalMonotoneBlockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
      (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

/-- Pointwise certificate bound: `FMBS(f, x) ≤ C(f, x)`. -/
theorem fractionalMonotoneBlockSensitivityAt_le_certificateComplexityAt (f : BooleanFunction n)
    (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x ≤ certificateComplexityAt f x :=
  (fractionalMonotoneBlockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
    (fractionalBlockSensitivityAt_le_certificateComplexityAt f x)

/-- `FMBS(f) ≤ C(f)`. -/
theorem fractionalMonotoneBlockSensitivity_le_certificateComplexity (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ certificateComplexity f :=
  (fractionalMonotoneBlockSensitivity_le_fractionalBlockSensitivity f).trans
    (fractionalBlockSensitivity_le_certificateComplexity f)

theorem fractionalMonotoneBlockSensitivityAt_le_card (f : BooleanFunction n) (x : BitString n) :
    fractionalMonotoneBlockSensitivityAt f x ≤ n :=
  fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun _ hw =>
    sum_le_card_of_isMonotoneFractionalPacking hw

theorem fractionalMonotoneBlockSensitivity_le_card (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ n :=
  Finset.sup'_le _ _ fun x _ => fractionalMonotoneBlockSensitivityAt_le_card f x

/-- Pointwise `MBS(f, x) ≤ FMBS(f, x)` ([McGuire2026], Section 2.2). -/
theorem monotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) :
    (monotoneBlockSensitivityAt f x : ℝ) ≤ fractionalMonotoneBlockSensitivityAt f x := by
  have hne : (monotoneSensitiveFamilies f x).Nonempty :=
    ⟨∅, by simp [IsMonotoneSensitiveFamily]⟩
  obtain ⟨F, hF, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [mem_monotoneSensitiveFamilies] at hF
  have hw : IsMonotoneFractionalPacking f x fun B => if B ∈ F then 1 else 0 := by
    refine ⟨fun B => by dsimp only; split_ifs <;> norm_num, fun B hB => ?_, fun i => ?_⟩
    · exact ite_eq_right fun hBF => hB (hF.1 B hBF)
    · rw [Finset.sum_boole]
      have : ((Finset.univ.filter fun B : Block n => i ∈ B).filter (· ∈ F)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun P hP Q hQ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
        by_contra hPQ
        exact Finset.disjoint_left.mp (hF.2 hP.2 hQ.2 hPQ) hP.1 hQ.1
      exact_mod_cast this
  have hsum := sum_le_fractionalMonotoneBlockSensitivityAt hw
  rw [Finset.sum_boole] at hsum
  rw [monotoneBlockSensitivityAt, hsup]
  simpa using hsum

/-- `MBS(f) ≤ FMBS(f)` ([McGuire2026], Section 2.2). -/
theorem monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity (f : BooleanFunction n) :
    (monotoneBlockSensitivity f : ℝ) ≤ fractionalMonotoneBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (monotoneBlockSensitivityAt f)
  rw [monotoneBlockSensitivity, hx]
  exact (monotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivityAt f x).trans
    (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f x)

theorem fractionalMonotoneBlockSensitivity_not (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity (fun x => !f x) = fractionalMonotoneBlockSensitivity f := by
  have hAt (x : BitString n) :
      fractionalMonotoneBlockSensitivityAt (fun y => !f y) x =
        fractionalMonotoneBlockSensitivityAt f x := by
    refine le_antisymm ?_ ?_ <;>
    · refine fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun w hw =>
        sum_le_fractionalMonotoneBlockSensitivityAt ⟨hw.1, fun B hB => hw.2.1 B (by simpa using hB),
          hw.2.2⟩
  simp only [fractionalMonotoneBlockSensitivity, hAt]

/-! ### Compactness attainment and coordinate-smooth distributions -/

/-- A distribution `ν` on finite sets is `p`-smooth with respect to coordinates when
`Pr_{B ~ ν}[i ∈ B] ≤ p` for every coordinate `i` ([McGuire2026], Section 2). -/
@[expose] def IsCoordSmooth {ι : Type*} (p : ℝ) (ν : PMF (Finset ι)) : Prop :=
  ∀ i : ι, (ν.toOuterMeasure {B : Finset ι | i ∈ B}).toReal ≤ p

/-- Every feasible monotone fractional packing has entries in `[0, 1]`. -/
private theorem isMonotoneFractionalPacking_le_one {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsMonotoneFractionalPacking f x w) (B : Block n) : w B ≤ 1 := by
  by_cases hB : IsMonotoneSensitiveBlock f x B
  · obtain ⟨i, hi⟩ := hB.nonempty
    have hmem : B ∈ Finset.univ.filter fun B' : Block n => i ∈ B' := by simp [hi]
    exact (Finset.single_le_sum (fun B' _ => hw.1 B') hmem).trans (hw.2.2 i)
  · rw [hw.2.1 B hB]
    exact zero_le_one

private theorem continuous_finset_sum_apply (s : Finset (Block n)) :
    Continuous fun w : Block n → ℝ => ∑ B ∈ s, w B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (continuous_apply a) ih

/-- Compactness attainment: there exists a feasible monotone fractional packing attaining
`FMBS(f, x)` ([McGuire2026], Section 2). -/
theorem exists_optimal_monotoneFractionalPacking (f : BooleanFunction n) (x : BitString n) :
    ∃ w : Block n → ℝ,
      IsMonotoneFractionalPacking f x w ∧ ∑ B, w B = fractionalMonotoneBlockSensitivityAt f x := by
  let S : Set (Block n → ℝ) := {w | IsMonotoneFractionalPacking f x w}
  have hclosed : IsClosed S := by
    have h1 : IsClosed {w : Block n → ℝ | ∀ B, 0 ≤ w B} := by
      have : {w : Block n → ℝ | ∀ B, 0 ≤ w B} = ⋂ B : Block n, {w | 0 ≤ w B} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun B => isClosed_le continuous_const (continuous_apply B)
    have h2 : IsClosed {w : Block n → ℝ | ∀ B, ¬ IsMonotoneSensitiveBlock f x B → w B = 0} := by
      have : {w : Block n → ℝ | ∀ B, ¬ IsMonotoneSensitiveBlock f x B → w B = 0} =
          ⋂ B : Block n, ⋂ (_ : ¬ IsMonotoneSensitiveBlock f x B), {w | w B = 0} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun B => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply B) continuous_const
    have h3 : IsClosed {w : Block n → ℝ |
        ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B ≤ 1} := by
      have : {w : Block n → ℝ |
          ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B ≤ 1} =
          ⋂ i : Fin n, {w | ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B ≤ 1} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_finset_sum_apply _) continuous_const
    have hSeq : S = ({w : Block n → ℝ | ∀ B, 0 ≤ w B} ∩
        {w : Block n → ℝ | ∀ B, ¬ IsMonotoneSensitiveBlock f x B → w B = 0}) ∩
        {w : Block n → ℝ |
          ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B ≤ 1} := by
      ext w
      simp only [S, IsMonotoneFractionalPacking, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hSeq]
    exact (h1.inter h2).inter h3
  have hsub : S ⊆ Set.pi Set.univ fun _ : Block n => Set.Icc (0 : ℝ) 1 := by
    intro w hw B _
    exact ⟨hw.1 B, isMonotoneFractionalPacking_le_one hw B⟩
  have hcompact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : S.Nonempty := ⟨0, isMonotoneFractionalPacking_zero f x⟩
  have hcont : ContinuousOn (fun w : Block n → ℝ => ∑ B, w B) S :=
    (continuous_finset_sum_apply Finset.univ).continuousOn
  obtain ⟨w, hwS, hmax⟩ := hcompact.exists_isMaxOn hne hcont
  refine ⟨w, hwS, le_antisymm (sum_le_fractionalMonotoneBlockSensitivityAt hwS) ?_⟩
  exact fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun v hv => hmax hv

/-- Rescaling an optimal packing yields a `(FMBS(f, x))⁻¹`-smooth distribution over
`monotoneSensitiveBlocks f x` whenever `0 < FMBS(f, x)` ([McGuire2026], Section 2). -/
theorem exists_isCoordSmooth_of_pos {f : BooleanFunction n} {x : BitString n}
    (hpos : 0 < fractionalMonotoneBlockSensitivityAt f x) :
    ∃ ν : PMF (Block n),
      (∀ B ∈ ν.support, IsMonotoneSensitiveBlock f x B) ∧
      IsCoordSmooth (fractionalMonotoneBlockSensitivityAt f x)⁻¹ ν := by
  obtain ⟨w, hw, hsum⟩ := exists_optimal_monotoneFractionalPacking f x
  set b := fractionalMonotoneBlockSensitivityAt f x
  have htsum : ∑ B : Block n, ENNReal.ofReal (w B / b) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ => div_nonneg (hw.1 B) hpos.le),
      ← Finset.sum_div, hsum, div_self hpos.ne', ENNReal.ofReal_one]
  refine ⟨PMF.ofFintype (fun B => ENNReal.ofReal (w B / b)) htsum, ?_, ?_⟩
  · intro B hB
    rw [PMF.mem_support_iff, PMF.ofFintype_apply] at hB
    by_contra hnot
    apply hB
    rw [hw.2.1 B hnot, zero_div, ENNReal.ofReal_zero]
  · intro i
    calc ((PMF.ofFintype (fun B => ENNReal.ofReal (w B / b)) htsum).toOuterMeasure
            {B : Block n | i ∈ B}).toReal
        = ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), (w B / b) := by
          rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ => ?_
          by_cases hi : i ∈ B
          · simp [hi, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hw.1 B) hpos.le)]
          · simp [hi]
      _ = (∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B) / b := (Finset.sum_div ..).symm
      _ ≤ 1 / b := div_le_div_of_nonneg_right (hw.2.2 i) hpos.le
      _ = b⁻¹ := one_div b

/-- Conversely, any `p`-smooth distribution (`p > 0`) supported on `𝒲(f, x)` certifies
`p⁻¹ ≤ FMBS(f, x)` ([McGuire2026], Section 2). -/
theorem inv_le_fractionalMonotoneBlockSensitivityAt_of_isCoordSmooth {f : BooleanFunction n}
    {x : BitString n} {p : ℝ} (hp : 0 < p) {ν : PMF (Block n)}
    (hsupp : ∀ B ∈ ν.support, IsMonotoneSensitiveBlock f x B) (hsmooth : IsCoordSmooth p ν) :
    p⁻¹ ≤ fractionalMonotoneBlockSensitivityAt f x := by
  let w : Block n → ℝ := fun B => (ν B).toReal / p
  have hw : IsMonotoneFractionalPacking f x w := by
    refine ⟨fun B => div_nonneg ENNReal.toReal_nonneg hp.le, fun B hB => ?_, fun i => ?_⟩
    · have h0 : ν B = 0 := by
        by_contra hne
        exact hB (hsupp B ((ν.mem_support_iff B).mpr hne))
      simp [w, h0]
    · have hsum_eq :
          ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B =
            (ν.toOuterMeasure {B : Block n | i ∈ B}).toReal / p := by
        rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => ?_
        simp only [Set.mem_ofPred_eq, w]
        split_ifs <;> simp
      rw [hsum_eq, div_le_one hp]
      exact hsmooth i
  have htot : ∑ B : Block n, w B = p⁻¹ := by
    simp only [w, ← Finset.sum_div, Probability.PMF.sum_toReal, one_div]
  exact htot ▸ sum_le_fractionalMonotoneBlockSensitivityAt hw

/-! ### Non-constant functions, restrictions, and exact witnesses -/

/-- Any non-constant Boolean function has `MBS(f) ≥ 1` (at the all-`false` input `0^n`, every
input differing from `f(0^n)` gives a monotone-sensitive block). -/
theorem one_le_monotoneBlockSensitivity_of_nonconst {f : BooleanFunction n}
    (hnc : ∃ x y, f x ≠ f y) : 1 ≤ monotoneBlockSensitivity f := by
  obtain ⟨x, y, hxy⟩ := hnc
  have hex : ∃ z : BitString n, f z ≠ f (fun _ => false) := by
    by_cases hx : f x = f (fun _ => false)
    · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hex
  let B : Block n := supportEquiv z
  have hB : IsMonotoneSensitiveBlock f (fun _ => false) B := by
    refine ⟨fun _ _ => rfl, ?_⟩
    have hfl : flipBlock B (fun _ => false) = z := by
      funext i
      by_cases hi : i ∈ B
      · rw [flipBlock_apply_of_mem hi, Bool.not_false]
        exact (mem_supportEquiv z i).mp hi |>.symm
      · rw [flipBlock_apply_of_notMem hi]
        have := mt (mem_supportEquiv z i).mpr hi
        cases hzi : z i <;> simp_all
    rw [IsSensitiveBlock, hfl]
    exact hz
  have hfam : IsMonotoneSensitiveFamily f (fun _ => false) {B} :=
    ⟨fun B' hB' => by simpa [mem_singleton.mp hB'] using hB, by simp⟩
  simpa using card_le_monotoneBlockSensitivity hfam

/-- Any non-constant Boolean function has `1 ≤ FMBS(f)` ([McGuire2026], Lemma 2 proof). -/
theorem one_le_fractionalMonotoneBlockSensitivity_of_nonconst {f : BooleanFunction n}
    (hnc : ∃ x y, f x ≠ f y) : 1 ≤ fractionalMonotoneBlockSensitivity f := by
  have h1 : (1 : ℝ) ≤ (monotoneBlockSensitivity f : ℝ) := by
    exact_mod_cast one_le_monotoneBlockSensitivity_of_nonconst hnc
  exact h1.trans (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f)

/-- `FMBS(f) = 0` if and only if `f` is constant. -/
theorem fractionalMonotoneBlockSensitivity_eq_zero_iff (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f = 0 ↔ ∀ x y : BitString n, f x = f y := by
  constructor
  · intro h0
    by_contra hnc
    push Not at hnc
    have h1 := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hnc
    linarith
  · intro hconst
    refine le_antisymm ?_ (fractionalMonotoneBlockSensitivity_nonneg f)
    refine Finset.sup'_le _ _ fun x _ =>
      fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun w hw => ?_
    have hw0 : ∀ B, w B = 0 := fun B => hw.2.1 B fun h => h.2 (hconst _ _)
    simp [hw0]

/-- Setting coordinates in `Z` to `1` does not increase `FMBS` ([McGuire2026], Section 4):
every monotone-sensitive block `B` of `f_Z` at `x` yields the monotone-sensitive block `B \ Z` of
`f` at `x ∨ 1_Z`. -/
theorem fractionalMonotoneBlockSensitivity_restrictOnes_le (Z : Finset (Fin n))
    (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity (restrictOnes Z f) ≤
      fractionalMonotoneBlockSensitivity f := by
  refine Finset.sup'_le _ _ fun x _ => ?_
  let y : BitString n := fun i => x i || decide (i ∈ Z)
  refine le_trans ?_
    (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f y)
  refine fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun w hw => ?_
  let w' : Block n → ℝ := fun C =>
    ∑ B ∈ Finset.univ.filter (fun B : Block n => B \ Z = C), w B
  have hw' : IsMonotoneFractionalPacking f y w' := by
    refine ⟨fun C => Finset.sum_nonneg fun B _ => hw.1 B, fun C hC => ?_, fun i => ?_⟩
    · refine Finset.sum_eq_zero fun B hB => hw.2.1 B fun hBsens => hC ?_
      have hBZ : B \ Z = C := (Finset.mem_filter.mp hB).2
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [← hBZ, Finset.mem_sdiff] at hi
        simp [y, hBsens.1 i hi.1, hi.2]
      · have hfl₁ := flipBlock_eq_or_of_forall_false hBsens.1
        have hfl₂ : flipBlock C y = fun i => x i || decide (i ∈ B) || decide (i ∈ Z) := by
          funext i
          by_cases hiC : i ∈ C
          · rw [← hBZ, Finset.mem_sdiff] at hiC
            rw [flipBlock_apply_of_mem (hBZ ▸ Finset.mem_sdiff.mpr hiC)]
            simp [y, hBsens.1 i hiC.1, hiC.1, hiC.2]
          · rw [flipBlock_apply_of_notMem hiC]
            by_cases hiZ : i ∈ Z
            · simp [y, hiZ]
            · have hiB : i ∉ B := fun h => hiC (hBZ ▸ Finset.mem_sdiff.mpr ⟨h, hiZ⟩)
              simp [y, hiB, hiZ]
        have hsens := hBsens.2
        rw [IsSensitiveBlock, hfl₁, restrictOnes] at hsens
        rw [IsSensitiveBlock, hfl₂]
        have heq : (fun i => x i || decide (i ∈ B) || decide (i ∈ Z)) =
            (fun i => (x i || decide (i ∈ B)) || decide (i ∈ Z)) := rfl
        exact hsens
    · calc ∑ C ∈ Finset.univ.filter (fun C : Block n => i ∈ C), w' C
          = ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B \ Z), w B := by
            simp only [w']
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext B
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨C, hC, hBC⟩ => hBC ▸ hC, fun h => ⟨B \ Z, h, rfl⟩⟩
            · intro C₁ _ C₂ _ hne
              exact Finset.disjoint_left.mpr fun B h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) (fun B _ _ => hw.1 B)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hB ⊢
            exact hB.1
        _ ≤ 1 := hw.2.2 i
  have hsum : ∑ C : Block n, w' C = ∑ B : Block n, w B := by
    simp only [w']
    exact Finset.sum_fiberwise_of_maps_to (g := fun B : Block n => B \ Z)
      (fun _ _ => Finset.mem_univ _) w
  exact hsum ▸ sum_le_fractionalMonotoneBlockSensitivityAt hw'

/-- For a monotone function, every sensitive coordinate at a `0`-input is a `0`-bit, while
`1`-inputs have no monotone-sensitive blocks, so `MBS(f) = s₀(f)`. -/
theorem monotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone {f : BooleanFunction n}
    (hf : Monotone f) : monotoneBlockSensitivity f = sensitivityFor f false := by
  have hle : (monotoneBlockSensitivity f : ℝ) ≤ (sensitivityFor f false : ℝ) := by
    refine (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f).trans ?_
    refine Finset.sup'_le _ _ fun x _ => ?_
    cases hx : f x with
    | false =>
      exact (fractionalMonotoneBlockSensitivityAt_le_certificateComplexityAt f x).trans
        (by exact_mod_cast hx ▸ certificateComplexityAt_le_sensitivityFor_of_monotone hf x)
    | true =>
      have h0 : fractionalMonotoneBlockSensitivityAt f x ≤ 0 := by
        refine fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun w hw => ?_
        have hw0 : ∀ B, w B = 0 := fun B => hw.2.1 B fun hB => by
          have hle_x : x ≤ flipBlock B x := fun i => by
            by_cases hi : i ∈ B
            · rw [flipBlock_apply_of_mem hi, hB.1 i hi]
              exact Bool.false_le _
            · rw [flipBlock_apply_of_notMem hi]
          exact hB.2 (le_antisymm (Bool.le_true _) (hx ▸ hf hle_x) |>.trans hx.symm)
        simp [hw0]
      exact h0.trans (Nat.cast_nonneg _)
  refine le_antisymm (by exact_mod_cast hle) ?_
  refine Finset.sup_le fun x hx => ?_
  have hfx : f x = false := (Finset.mem_filter.mp hx).2
  let F : Finset (Block n) := (sensitiveCoords f x).image fun i => ({i} : Block n)
  have hfam : IsMonotoneSensitiveFamily f x F := by
    refine ⟨fun B hB => ?_, fun P hP Q hQ hPQ => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
      have hsens : IsSensitiveCoord f x i := (mem_sensitiveCoords (f := f)).mp hi
      have hxi : x i = false := by
        cases hval : x i with
        | false => rfl
        | true =>
          have hle_y : Function.update x i (!x i) ≤ x := fun j => by
            by_cases hj : j = i
            · subst hj; simp [hval]
            · simp [hj]
          exact absurd (le_antisymm (hfx ▸ hf hle_y) (Bool.false_le _) |>.trans hfx.symm) hsens
      refine ⟨fun j hj => (Finset.mem_singleton.mp hj) ▸ hxi, ?_⟩
      rwa [isSensitiveBlock_singleton]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
      exact Finset.disjoint_singleton.mpr fun h => hPQ (by rw [h])
  have hcard : F.card = sensitivityAt f x := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]
    rfl
  exact hcard.symm.trans_le (card_le_monotoneBlockSensitivity hfam)

/-- For a monotone function, `FMBS(f) = s₀(f)` (matching `MBS(f)`). -/
theorem fractionalMonotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone
    {f : BooleanFunction n} (hf : Monotone f) :
    fractionalMonotoneBlockSensitivity f = (sensitivityFor f false : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun x _ => ?_
    cases hx : f x with
    | false =>
      exact (fractionalMonotoneBlockSensitivityAt_le_certificateComplexityAt f x).trans
        (by exact_mod_cast hx ▸ certificateComplexityAt_le_sensitivityFor_of_monotone hf x)
    | true =>
      have h0 : fractionalMonotoneBlockSensitivityAt f x ≤ 0 := by
        refine fractionalMonotoneBlockSensitivityAt_le_iff.mpr fun w hw => ?_
        have hw0 : ∀ B, w B = 0 := fun B => hw.2.1 B fun hB => by
          have hle_x : x ≤ flipBlock B x := fun i => by
            by_cases hi : i ∈ B
            · rw [flipBlock_apply_of_mem hi, hB.1 i hi]
              exact Bool.false_le _
            · rw [flipBlock_apply_of_notMem hi]
          exact hB.2 (le_antisymm (Bool.le_true _) (hx ▸ hf hle_x) |>.trans hx.symm)
        simp [hw0]
      exact h0.trans (Nat.cast_nonneg _)
  · simpa only [monotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone hf] using
      monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f

/-- **Monotone block sensitivity of threshold functions**: for `1 ≤ j ≤ n`,
`MBS(Th^n_j) = n + 1 - j`. In particular `MBS(AND_n) = 1` whereas `bs(AND_n) = n`. -/
theorem monotoneBlockSensitivity_threshold {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    monotoneBlockSensitivity (threshold n j) = n + 1 - j := by
  rw [monotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone (monotone_threshold j)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun x hx => ?_
    have hlt : weight x < j := by
      have h0 := (Finset.mem_filter.mp hx).2
      rw [threshold_apply, decide_eq_false_iff_not] at h0
      omega
    by_cases hw : weight x + 1 = j
    · exact (sensitivityAt_threshold_of_weight_add_one_eq hw).le
    · have hzero : sensitiveCoords (threshold n j) x = ∅ := by
        ext i
        simp [isSensitiveCoord_threshold_iff, show weight x ≠ j by omega, hw]
      simp [sensitivityAt, hzero]
  · obtain ⟨x, hx⟩ := weightLayer_nonempty (n := n) (k := j - 1) (by omega)
    have hwx : weight x = j - 1 := mem_weightLayer.mp hx
    have hfx : threshold n j x = false := by
      rw [threshold_apply, decide_eq_false_iff_not]
      omega
    exact (sensitivityAt_threshold_of_weight_add_one_eq (by omega)).ge.trans
      (sensitivityAt_le_sensitivityFor hfx)

/-- **Fractional monotone block sensitivity of threshold functions**: for `1 ≤ j ≤ n`,
`FMBS(Th^n_j) = n + 1 - j`. In particular `FMBS(AND_n) = 1` whereas `bs(AND_n) = n`. -/
theorem fractionalMonotoneBlockSensitivity_threshold {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    fractionalMonotoneBlockSensitivity (threshold n j) = ((n + 1 - j : ℕ) : ℝ) := by
  rw [fractionalMonotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone (monotone_threshold j),
    ← monotoneBlockSensitivity_eq_sensitivityFor_false_of_monotone (monotone_threshold j),
    monotoneBlockSensitivity_threshold hj hjn]

/-- **Monotone and fractional monotone block sensitivity of disjunction** ([McGuire2026],
Section 2.2): `MBS(OR_n) = n` and `FMBS(OR_n) = n`. -/
theorem monotoneBlockSensitivity_threshold_one_right (n : ℕ) :
    monotoneBlockSensitivity (threshold n 1) = n := by
  refine le_antisymm
    ((monotoneBlockSensitivity_le_blockSensitivity _).trans (blockSensitivity_le_card _)) ?_
  let F : Finset (Block n) := Finset.univ.image fun i : Fin n => ({i} : Block n)
  have hfam : IsMonotoneSensitiveFamily (threshold n 1) (fun _ => false) F := by
    refine ⟨fun B hB => ?_, fun P hP Q hQ hPQ => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨fun _ _ => rfl, ?_⟩
      rw [isSensitiveBlock_singleton, IsSensitiveCoord]
      have h0 : threshold n 1 (fun _ => false) = false := by simp [threshold_one_right]
      have h1 : threshold n 1 (Function.update (fun _ => false) i (!false)) = true := by
        simp only [threshold_one_right, Bool.not_false, decide_eq_true_eq]
        exact ⟨i, by simp⟩
      rw [h0, h1]
      decide
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
      exact Finset.disjoint_singleton.mpr fun h => hPQ (by rw [h])
  have hcard : F.card = n := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  exact hcard.symm.trans_le (card_le_monotoneBlockSensitivity hfam)

/-- `FMBS(OR_n) = n` ([McGuire2026], Section 2.2). -/
theorem fractionalMonotoneBlockSensitivity_threshold_one_right (n : ℕ) :
    fractionalMonotoneBlockSensitivity (threshold n 1) = n := by
  refine le_antisymm (fractionalMonotoneBlockSensitivity_le_card _) ?_
  simpa [monotoneBlockSensitivity_threshold_one_right n] using
    monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity (threshold n 1)

/-- **Monotone and fractional monotone block sensitivity of Kushilevitz's iterated function**
([McGuire2026], Section 2.2): `kushilevitzIter t` is sensitive to all `6 ^ t` coordinates at `0`,
where every sensitive flip is `0 → 1`, so
`MBS(kushilevitzIter t) = FMBS(kushilevitzIter t) = 6 ^ t`. -/
theorem monotoneBlockSensitivity_kushilevitzIter (t : ℕ) :
    monotoneBlockSensitivity (kushilevitzIter t) = 6 ^ t := by
  refine le_antisymm
    ((monotoneBlockSensitivity_le_blockSensitivity _).trans (blockSensitivity_le_card _)) ?_
  let F : Finset (Block (6 ^ t)) := Finset.univ.image fun i : Fin (6 ^ t) => ({i} : Block (6 ^ t))
  have hfam : IsMonotoneSensitiveFamily (kushilevitzIter t) (fun _ => false) F := by
    refine ⟨fun B hB => ?_, fun P hP Q hQ hPQ => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨fun _ _ => rfl, ?_⟩
      rw [isSensitiveBlock_singleton, IsSensitiveCoord, Bool.not_false,
        kushilevitzIter_update_true, kushilevitzIter_false]
      decide
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
      exact Finset.disjoint_singleton.mpr fun h => hPQ (by rw [h])
  have hcard : F.card = 6 ^ t := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  exact hcard.symm.trans_le (card_le_monotoneBlockSensitivity hfam)

/-- `FMBS(kushilevitzIter t) = 6 ^ t` ([McGuire2026], Section 2.2). -/
theorem fractionalMonotoneBlockSensitivity_kushilevitzIter (t : ℕ) :
    fractionalMonotoneBlockSensitivity (kushilevitzIter t) = (6 ^ t : ℕ) := by
  refine le_antisymm (fractionalMonotoneBlockSensitivity_le_card _) ?_
  simpa [monotoneBlockSensitivity_kushilevitzIter t] using
    monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity (kushilevitzIter t)

end Cslib.QueryComplexity
