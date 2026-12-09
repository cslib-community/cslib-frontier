/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierLevelL1
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.HashFamily.Polynomial
public import CslibFrontier.Probability.SmallBias.Powering
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SmallBias.Perm
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forbes–Kelley (2018): Order-Invariant PRGs for Read-Once Branching Programs

Formalizes the distribution-level and algebraic pseudorandomness results of Michael A. Forbes and
Zander Kelley [ForbesKelley2018] for read-once branching programs (ROBPs) in arbitrary coordinate
order:

1. **Order-invariant level-`k` Fourier bound for width-2 ROBPs (`L_{1,k} ≤ 1`)**: for every
   length-`L` read-once branching program `P` of width at most `2` and every coordinate
   permutation `π : Equiv.Perm (Fin L)`, the `0/1` indicator `x ↦ bitVal ℝ (P.evalPerm π x)`
   has level-`k` Fourier `ℓ₁` weight `fourierLevelL1 ≤ 1` for every `k ≥ 1` (folklore; cf.
   [ForbesKelley2018], proved unconditionally for all `L` and `k ≥ 1` via a 1D forward affine
   recurrence). Consequently any `δ`-biased distribution fools every width-2 ROBP in any order
   within `L * δ` (`isSmallBias_fools_widthTwo_evalPerm`), giving seed length `O(log(L / ε))`
   via `Powering`.
2. **Order-invariant Forbes–Kelley construction for arbitrary width `w`**: `O(log L)` nested
   rounds of pseudorandom restrictions `(T_r ∧ ·) ⊕ X_r` using `k`-wise independent coordinate
   masks `T_r` and `δ`-biased shifts `X_r` fool every width-`w` ROBP in arbitrary order
   (`fkDist_fools_evalPerm`). Instantiating `T_r` and the base with `polynomialHash`
   (`polyKWiseGen`) and `X_r` with `Powering.powering` yields the concrete algebraic generator
   `fkGen` of seed length `fkSeedLen L w invEps = O(log(L + w + 1/ε) · log² L)`
   (`fkGen_fools_evalPerm`, `fkSeedLen_le`).

**Scope note on explicitness:** matching `CslibFrontier.Probability.SmallBias.Powering`, `fkGen`
is an algebraic generator parametrized by additive finite-field bit encodings `bitsK` and `bitsX`;
uniform machine-level polynomial-time computability requires explicit finite-field arithmetic and
is not certified here. The bare existential corollaries (`exists_widthTwoPRG_fools_evalPerm`,
`exists_forbesKelleyPRG`, `exists_forbesKelleyPRG_logBound`) merely witness field existence at
those degrees; taken as bare existentials alone, `exists_forbesKelleyPRG_logBound`'s seed
`O(log(Lw/ε) · log² L)` is larger than the folklore non-explicit counting bound `O(log(Lw/ε))`.

## Main definitions

* `Cslib.BranchingPrograms.ReadOnceProgram.evalPerm`: evaluation of an ROBP under a coordinate
  permutation.
* `Cslib.BranchingPrograms.fkStep`, `Cslib.BranchingPrograms.fkCompose`,
  `Cslib.BranchingPrograms.fkDist`: single-round restriction, iterated bit-string composition, and
  multi-round Forbes–Kelley distribution.
* `Cslib.BranchingPrograms.polyKWiseGen`, `Cslib.BranchingPrograms.fkGenOf`,
  `Cslib.BranchingPrograms.fkGen`, `Cslib.BranchingPrograms.fkSeedLen`: concrete algebraic
  `polynomialHash` + `Powering.powering` Forbes–Kelley generator and its seed-length formula.

## Main results

* `Cslib.BitString.fools_of_isSmallBias_of_fourierLevelL1`: small-bias fooling from level-`k`
  Fourier `ℓ₁` weight bounds.
* `Cslib.BranchingPrograms.fourierLevelL1_evalPerm_bitVal_le_one`: every width-`≤ 2` ROBP under
  any coordinate permutation has level-`k` Fourier `ℓ₁` mass at most `1` for all `k ≥ 1`.
* `Cslib.BranchingPrograms.isSmallBias_fools_widthTwo_evalPerm`: any `δ`-biased distribution
  `(L * δ)`-fools all width-`≤ 2` ROBPs in arbitrary coordinate order.
* `Cslib.BranchingPrograms.fkDist_fools_evalPerm`: distribution-level order-invariant
  Forbes–Kelley theorem for arbitrary `k`-wise independent masks/base and `δ`-biased shifts.
* `Cslib.BranchingPrograms.fkGen_fools_evalPerm` and `Cslib.BranchingPrograms.fkSeedLen_le`:
  order-invariant fooling for the concrete algebraic generator `fkGen` with seed length
  `O(log(L + w + 1 / ε) · log² L)`.
* `Cslib.BranchingPrograms.exists_widthTwoPRG_fools_evalPerm`,
  `Cslib.BranchingPrograms.exists_forbesKelleyPRG`, and
  `Cslib.BranchingPrograms.exists_forbesKelleyPRG_logBound`: non-explicit existential corollaries
  witnessing field existence (uniform machine-level polynomial-time computability is not certified
  here).

## References

* [M. A. Forbes and Z. Kelley, *Pseudorandom Generators for Read-Once Branching Programs, in Any
  Order*, FOCS 2018, pp. 946–955][ForbesKelley2018]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.BitString

section LevelL1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fourierLevelL1_one_sub (f : (ι → Bool) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => 1 - f x) k = fourierLevelL1 f k := by
  refine sum_congr rfl fun S hS => ?_
  have hSne : S ≠ ∅ := by
    intro h0
    have hc := (mem_filter.1 hS).2
    rw [h0, card_empty] at hc
    omega
  rw [fourierCoeff_sub, fourierCoeff_const, ite_eq_right hSne, zero_sub, abs_neg]

/-- Permuting coordinates preserves the level-`k` Fourier `ℓ₁` weight `fourierLevelL1`. -/
theorem fourierLevelL1_comp_perm (π : Equiv.Perm ι) (f : (ι → Bool) → ℝ) (k : ℕ) :
    fourierLevelL1 (fun x => f (fun i => x (π i))) k = fourierLevelL1 f k := by
  unfold fourierLevelL1
  refine Finset.sum_bij (fun S _ => S.map π.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, card_map] at hS ⊢
    exact hS
  · intro S₁ _ S₂ _ h
    exact Finset.map_injective π.symm.toEmbedding h
  · intro T hT
    refine ⟨T.map π.toEmbedding, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, card_map] at hT ⊢
      exact hT
    · ext i
      simp
  · intro S _
    rw [← fourierCoeff_comp_arrowCongr π.symm f S]
    rfl

/-- For every `k ≥ 1`, the level-`k` Fourier `ℓ₁` weight of `signVal ∘ f` is twice that of
`bitVal ℝ ∘ f`. -/
theorem fourierLevelL1_signVal_eq_two_mul_bitVal (f : (ι → Bool) → Bool) {k : ℕ}
    (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => signVal (f x)) k = 2 * fourierLevelL1 (fun x => bitVal ℝ (f x)) k := by
  rw [fourierLevelL1, fourierLevelL1, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hSne : S ≠ ∅ := by
    intro h0
    have hc := (mem_filter.1 hS).2
    rw [h0, card_empty] at hc
    omega
  have hfun : (fun x => signVal (f x)) = fun x => 1 - 2 * bitVal ℝ (f x) := by
    funext x; cases f x <;> norm_num [signVal, bitVal]
  rw [hfun, fourierCoeff_sub, fourierCoeff_const, ite_eq_right hSne, zero_sub,
    fourierCoeff_const_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- A small-bias distribution fools any real function bounded by the sum of its level-`k`
Fourier `ℓ₁` weights for `1 ≤ k ≤ Fintype.card ι`. -/
theorem fools_of_isSmallBias_of_fourierLevelL1 {X : PMF (ι → Bool)} {ε B : ℝ}
    (hε : 0 ≤ ε) (hX : IsSmallBias ε X) (f : (ι → Bool) → ℝ)
    (hsum : ∑ k ∈ Finset.Icc 1 (Fintype.card ι), fourierLevelL1 f k ≤ B) :
    Fools X (B * ε) f := by
  have hB : 0 ≤ B :=
    (sum_nonneg fun k _ => fourierLevelL1_nonneg f k).trans hsum
  have htotal : ∑ S ∈ Finset.univ.erase ∅, |fourierCoeff f S| =
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι), fourierLevelL1 f k := by
    have hsplit : (Finset.univ.erase ∅ : Finset (Finset ι)) =
        (Finset.Icc 1 (Fintype.card ι)).biUnion fun k =>
          (Finset.univ : Finset (Finset ι)).filter fun S => #S = k := by
      ext S
      simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_filter, true_and]
      constructor
      · intro hS
        exact ⟨#S, ⟨Finset.card_pos.2 (ne_empty_iff_nonempty.1 hS), card_le_univ S⟩, rfl⟩
      · rintro ⟨k, ⟨hk, _⟩, hk_eq⟩
        subst hk_eq
        exact (Finset.card_pos.1 (by omega)).ne_empty
    rw [hsplit, Finset.sum_biUnion]
    · rfl
    · intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro S hSa hSb
      exact hab (hSa.symm.trans hSb)
  rw [Fools, sum_mul_eq_sum_fourierCoeff_mul_bias,
    ← Finset.add_sum_erase univ (fun S => fourierCoeff f S * bias X S) (mem_univ ∅),
    fourierCoeff_empty, bias_empty, mul_one, add_sub_cancel_left]
  calc |∑ S ∈ Finset.univ.erase ∅, fourierCoeff f S * bias X S|
      ≤ ∑ S ∈ Finset.univ.erase ∅, |fourierCoeff f S * bias X S| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ Finset.univ.erase ∅, |fourierCoeff f S| * ε := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hX S (ne_empty_iff_nonempty.1 (mem_erase.1 hS).1))
          (abs_nonneg _)
    _ = (∑ S ∈ Finset.univ.erase ∅, |fourierCoeff f S|) * ε := (sum_mul _ _ _).symm
    _ ≤ B * ε := by
        rw [htotal]
        exact mul_le_mul_of_nonneg_right hsum hε

end LevelL1

end Cslib.BitString

namespace Cslib.BranchingPrograms

open Cslib.BitString Cslib.Probability

namespace ReadOnceProgram

/-- Evaluate a read-once branching program `P` on `x` after permuting coordinates by `π`: at step
`i`, `P` reads `x (π i)`. -/
@[expose] def evalPerm {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (π : Equiv.Perm (Fin L)) (x : Fin L → X) : Bool :=
  P.eval (fun i => x (π i))

private def prefixState {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X) :
    ℕ → (Fin L → X) → S
  | 0, _ => P.start
  | m + 1, x =>
    if hm : m < L then P.step ⟨m, hm⟩ (P.prefixState m x) (x ⟨m, hm⟩) else P.prefixState m x

private theorem prefixState_zero {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (x : Fin L → X) : P.prefixState 0 x = P.start := rfl

private theorem prefixState_succ {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (m : ℕ) (x : Fin L → X) :
    P.prefixState (m + 1) x =
      if hm : m < L then P.step ⟨m, hm⟩ (P.prefixState m x) (x ⟨m, hm⟩) else P.prefixState m x :=
  rfl

private theorem prefixState_agrees_of_lt {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (m : ℕ) {x y : Fin L → X} (h : ∀ i : Fin L, i.val < m → x i = y i) :
    P.prefixState m x = P.prefixState m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixState_succ]
    split_ifs with hm
    · rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

private theorem prefixState_length {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (x : Fin L → X) : P.prefixState L x = P.finalState x := by
  suffices h : ∀ m (hm : m ≤ L),
      P.prefixState m x = Fin.foldl m (fun s i => P.step ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ s
        (x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) P.start by
    exact h L le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixState_succ, dite_eq_left (Nat.lt_of_succ_le hm), Fin.foldl_succ_last,
      ih (Nat.le_of_succ_le hm)]
    rfl

private def mapState {L : ℕ} {S T X : Type*} (P : ReadOnceProgram L S X) (e : S ≃ T) :
    ReadOnceProgram L T X where
  start := e P.start
  step i t a := e (P.step i (e.symm t) a)
  accept t := P.accept (e.symm t)

private theorem eval_mapState {L : ℕ} {S T X : Type*} (P : ReadOnceProgram L S X) (e : S ≃ T)
    (x : Fin L → X) : (P.mapState e).eval x = P.eval x := by
  have hpref : ∀ m, (P.mapState e).prefixState m x = e (P.prefixState m x) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [prefixState_succ]
      split_ifs with hm
      · rw [ih]
        simp [mapState]
      · exact ih
  rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← prefixState_length, ← prefixState_length,
    hpref L]
  simp [mapState]

private def mask {L : ℕ} {S X Y : Type*} (P : ReadOnceProgram L S X) (f : Fin L → Y → X) :
    ReadOnceProgram L S Y where
  start := P.start
  step i s y := P.step i s (f i y)
  accept := P.accept

private theorem eval_mask {L : ℕ} {S X Y : Type*} (P : ReadOnceProgram L S X) (f : Fin L → Y → X)
    (y : Fin L → Y) : (P.mask f).eval y = P.eval (fun i => f i (y i)) := rfl

end ReadOnceProgram

open ReadOnceProgram (prefixState prefixState_length prefixState_agrees_of_lt)

section WidthTwoFourier

private theorem fourierCoeff_prefix_eq_zero_of_ge {L : ℕ} (P : ReadOnceProgram L (Fin 2) Bool)
    (m : ℕ) {S : Finset (Fin L)} {j : Fin L} (hjS : j ∈ S) (hjm : m ≤ j.val) :
    fourierCoeff (fun x => if prefixState P m x = 1 then (1 : ℝ) else 0) S = 0 := by
  let y0 : Fin L → Bool := fun i => decide (i = j)
  have hy0_cancel : ∀ (x : Fin L → Bool) (i : Fin L), i.val < m → (x + y0) i = x i := by
    intro x i him
    have hij : i ≠ j := fun h => by subst h; omega
    simp [y0, Pi.add_apply, hij, Bool.zero_eq_false]
  have hpref : ∀ x : Fin L → Bool, prefixState P m (x + y0) = prefixState P m x := fun x =>
    prefixState_agrees_of_lt P m fun i him => hy0_cancel x i him
  have hchi_y0 : chi ℝ S y0 = -1 := by
    have hprod : chi ℝ S y0 = ∏ i ∈ S, if i = j then (-1 : ℝ) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i = j <;> simp [y0, hi]
    rw [hprod, prod_ite_eq']
    simp [hjS]
  have heq : fourierCoeff (fun x => if prefixState P m x = 1 then (1 : ℝ) else 0) S =
      -fourierCoeff (fun x => if prefixState P m x = 1 then (1 : ℝ) else 0) S := by
    rw [fourierCoeff]
    calc 𝔼 x : Fin L → Bool,
          (if prefixState P m x = 1 then (1 : ℝ) else 0) * chi ℝ S x
        = 𝔼 x : Fin L → Bool,
            (if prefixState P m (x + y0) = 1 then (1 : ℝ) else 0) * chi ℝ S (x + y0) :=
          (Fintype.expect_equiv (Equiv.addRight y0) _ _ fun _ => rfl).symm
      _ = 𝔼 x : Fin L → Bool,
            (-1 : ℝ) * ((if prefixState P m x = 1 then (1 : ℝ) else 0) * chi ℝ S x) := by
          refine expect_congr rfl fun x _ => ?_
          rw [chi_add, hchi_y0, hpref]
          ring
      _ = -fourierCoeff (fun x => if prefixState P m x = 1 then (1 : ℝ) else 0) S := by
          rw [← mul_expect, fourierCoeff]
          ring
  linarith

private theorem fin2_eq_zero_or_one (s : Fin 2) : s = 0 ∨ s = 1 := by
  have hlt : s.val < 2 := s.isLt
  have hv : s.val = 0 ∨ s.val = 1 := by omega
  rcases hv with h0 | h1
  · left; exact Fin.ext h0
  · right; exact Fin.ext h1

private theorem width2_affine_coeff_bounds {b00 b01 b10 b11 μ : ℝ}
    (hb00 : b00 = 0 ∨ b00 = 1) (hb01 : b01 = 0 ∨ b01 = 1)
    (hb10 : b10 = 0 ∨ b10 = 1) (hb11 : b11 = 0 ∨ b11 = 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |((b10 - b00) + (b11 - b01)) / 2| + |((b10 - b00) - (b11 - b01)) / 2| ≤ 1 ∧
      |((b10 - b00) + (b11 - b01)) / 2| +
        |(b00 - b01) / 2 + (((b10 - b00) - (b11 - b01)) / 2) * μ| ≤ 1 := by
  have h1 : |((b10 - b00) + (b11 - b01)) / 2| + |((b10 - b00) - (b11 - b01)) / 2| ≤ 1 := by
    rcases hb00 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
      rcases hb10 with rfl | rfl <;> rcases hb11 with rfl | rfl <;> norm_num
  have h2 : |((b10 - b00) + (b11 - b01)) / 2| +
      |(b00 - b01) / 2 + (((b10 - b00) - (b11 - b01)) / 2) * μ| ≤ 1 := by
    rw [← le_sub_iff_add_le', abs_le]
    rcases hb00 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
      rcases hb10 with rfl | rfl <;> rcases hb11 with rfl | rfl <;>
      constructor <;> norm_num <;> linarith
  exact ⟨h1, h2⟩

private theorem fourierLevelL1_affine_step_le {L : ℕ} {i : Fin L} {a : (Fin L → Bool) → ℝ}
    {c p q r : ℝ} (ha_indep : ∀ S : Finset (Fin L), i ∈ S → fourierCoeff a S = 0)
    (hpr : |p| + |r| ≤ 1) (hpqr : |p| + |q + r * fourierCoeff a ∅| ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (ihk : fourierLevelL1 a k ≤ 1)
    (ihkm1 : 1 < k → fourierLevelL1 a (k - 1) ≤ 1) :
    fourierLevelL1 (fun x => (c + p * a x) + chi ℝ {i} x * (q + r * a x)) k ≤ 1 := by
  classical
  let f : (Fin L → Bool) → ℝ := fun x => (c + p * a x) + chi ℝ {i} x * (q + r * a x)
  have hfc (S : Finset (Fin L)) (hS_ne : S ≠ ∅) :
      fourierCoeff f S =
        p * fourierCoeff a S +
          ((if symmDiff {i} S = ∅ then q else 0) + r * fourierCoeff a (symmDiff {i} S)) := by
    dsimp only [f]
    rw [fourierCoeff_add, fourierCoeff_add, fourierCoeff_const]
    simp only [hS_ne, ↓reduceIte, zero_add, fourierCoeff_const_mul, fourierCoeff_chi_mul,
      fourierCoeff_add, fourierCoeff_const]
  have hnot_mem_fc (S : Finset (Fin L)) (hS_ne : S ≠ ∅) (hiS : i ∉ S) :
      fourierCoeff f S = p * fourierCoeff a S := by
    rw [hfc S hS_ne]
    have hmem : i ∈ symmDiff {i} S := mem_symmDiff.2 (Or.inl ⟨mem_singleton_self _, hiS⟩)
    simp [ne_empty_of_mem hmem, ha_indep _ hmem]
  have hmem_fc (S : Finset (Fin L)) (hiS : i ∈ S) :
      fourierCoeff f S =
        if S.erase i = ∅ then q + r * fourierCoeff a ∅ else r * fourierCoeff a (S.erase i) := by
    rw [hfc S (ne_empty_of_mem hiS), ha_indep S hiS, mul_zero, zero_add]
    have hsym : symmDiff {i} S = S.erase i := by
      ext j
      by_cases hj : j = i <;> simp [mem_symmDiff, hj, hiS]
    rw [hsym]
    split_ifs with h0 <;> simp [h0]
  let Fk := (Finset.univ : Finset (Finset (Fin L))).filter fun S => #S = k
  have hnot_mem : ∑ S ∈ Fk.filter (fun S => i ∉ S), |fourierCoeff f S| ≤
      |p| * fourierLevelL1 a k := by
    calc ∑ S ∈ Fk.filter (fun S => i ∉ S), |fourierCoeff f S|
        = ∑ S ∈ Fk.filter (fun S => i ∉ S), |p| * |fourierCoeff a S| := by
          refine sum_congr rfl fun S hS => ?_
          simp only [Fk, mem_filter, mem_univ, true_and] at hS
          have hne : S ≠ ∅ := (Finset.card_ne_zero.1 (by omega)).ne_empty
          rw [hnot_mem_fc S hne hS.2, abs_mul]
      _ = |p| * ∑ S ∈ Fk.filter (fun S => i ∉ S), |fourierCoeff a S| := (mul_sum _ _ _).symm
      _ ≤ |p| * fourierLevelL1 a k :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)
            (abs_nonneg p)
  rw [fourierLevelL1, ← Finset.sum_filter_add_sum_filter_not Fk (fun S => i ∈ S)]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hsing : Fk.filter (fun S => i ∈ S) = {{i}} := by
      ext S
      simp only [Fk, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hc, hiS⟩ => by
        obtain ⟨j, rfl⟩ := card_eq_one.1 hc
        exact congrArg singleton (mem_singleton.1 hiS).symm,
        fun h => h ▸ ⟨card_singleton _, mem_singleton_self _⟩⟩
    rw [hsing, sum_singleton, hmem_fc {i} (mem_singleton_self _)]
    simp only [Finset.erase_singleton, ite_true]
    nlinarith [abs_nonneg p]
  · let fS := Fk.filter (fun S => i ∈ S)
    have hmem_le : ∑ S ∈ fS, |fourierCoeff f S| ≤ |r| * fourierLevelL1 a (k - 1) := by
      have hinj : Set.InjOn (fun S : Finset (Fin L) => S.erase i) (↑fS) := fun S₁ hS₁ S₂ hS₂ h => by
        simp only [fS, Fk, mem_coe, mem_filter, mem_univ, true_and] at hS₁ hS₂
        dsimp only at h
        rw [← insert_erase hS₁.2, ← insert_erase hS₂.2, h]
      have hsub : fS.image (fun S => S.erase i) ⊆
          (Finset.univ : Finset (Finset (Fin L))).filter fun T => #T = k - 1 := by
        intro T hT
        rcases mem_image.1 hT with ⟨S, hS, rfl⟩
        simp only [fS, Fk, mem_filter, mem_univ, true_and] at hS ⊢
        rw [card_erase_of_mem hS.2, hS.1]
      calc ∑ S ∈ fS, |fourierCoeff f S|
          = ∑ S ∈ fS, |r| * |fourierCoeff a (S.erase i)| := by
            refine sum_congr rfl fun S hS => ?_
            simp only [fS, Fk, mem_filter, mem_univ, true_and] at hS
            have hne : S.erase i ≠ ∅ := by
              intro h0
              have hc := card_erase_of_mem hS.2
              rw [h0, card_empty] at hc
              omega
            rw [hmem_fc S hS.2]
            simp [hne, abs_mul]
        _ = ∑ T ∈ fS.image (fun S => S.erase i), |r| * |fourierCoeff a T| :=
            (Finset.sum_image (f := fun T => |r| * |fourierCoeff a T|) hinj).symm
        _ ≤ ∑ T ∈ (Finset.univ : Finset (Finset (Fin L))).filter fun T => #T = k - 1,
              |r| * |fourierCoeff a T| :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = |r| * fourierLevelL1 a (k - 1) := (mul_sum _ _ _).symm
    have ih1 := ihkm1 hk2
    nlinarith [abs_nonneg p, abs_nonneg r]

private theorem fourierLevelL1_prefix_fin2_le_one {L : ℕ} (P : ReadOnceProgram L (Fin 2) Bool)
    (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => if prefixState P m x = 1 then (1 : ℝ) else 0) k ≤ 1 := by
  induction m generalizing k with
  | zero =>
    have hconst : (fun x : Fin L → Bool => if prefixState P 0 x = 1 then (1 : ℝ) else 0) =
        fun _ => if P.start = 1 then 1 else 0 := rfl
    rw [hconst, fourierLevelL1_const _ (by omega)]
    norm_num
  | succ m ih =>
    by_cases hm : m < L
    · let a : (Fin L → Bool) → ℝ := fun x => if prefixState P m x = 1 then 1 else 0
      let b00 : ℝ := if P.step ⟨m, hm⟩ 0 false = 1 then 1 else 0
      let b01 : ℝ := if P.step ⟨m, hm⟩ 0 true = 1 then 1 else 0
      let b10 : ℝ := if P.step ⟨m, hm⟩ 1 false = 1 then 1 else 0
      let b11 : ℝ := if P.step ⟨m, hm⟩ 1 true = 1 then 1 else 0
      have hstep_eq : (fun x : Fin L → Bool => if prefixState P (m + 1) x = 1 then (1 : ℝ) else 0) =
          fun x => ((b00 + b01) / 2 + ((b10 - b00) + (b11 - b01)) / 2 * a x) +
            chi ℝ {⟨m, hm⟩} x * ((b00 - b01) / 2 + ((b10 - b00) - (b11 - b01)) / 2 * a x) := by
        funext x
        simp only [ReadOnceProgram.prefixState_succ, hm, ↓reduceDIte]
        have hfin := fin2_eq_zero_or_one (prefixState P m x)
        cases hxm : x ⟨m, hm⟩ <;> rcases hfin with hs | hs <;>
          · simp only [a, b00, b01, b10, b11, hs, hxm, chi_singleton, ite_true]
            simp
            ring
      have ha0 : 0 ≤ fourierCoeff a ∅ := by
        rw [fourierCoeff_empty]
        exact expect_nonneg fun x _ => by dsimp only [a]; split_ifs <;> norm_num
      have ha1 : fourierCoeff a ∅ ≤ 1 := by
        rw [fourierCoeff_empty]
        exact expect_le univ_nonempty fun x _ => by dsimp only [a]; split_ifs <;> norm_num
      have hbd := width2_affine_coeff_bounds (b00 := b00) (b01 := b01) (b10 := b10) (b11 := b11)
        (by dsimp only [b00]; split_ifs <;> simp) (by dsimp only [b01]; split_ifs <;> simp)
        (by dsimp only [b10]; split_ifs <;> simp) (by dsimp only [b11]; split_ifs <;> simp) ha0 ha1
      rw [hstep_eq]
      exact fourierLevelL1_affine_step_le
        (fun S hS => fourierCoeff_prefix_eq_zero_of_ge P m hS le_rfl)
        hbd.1 hbd.2 hk (ih hk) fun hk2 => ih (by omega)
    · have hsame : (fun x : Fin L → Bool => if prefixState P (m + 1) x = 1 then (1 : ℝ) else 0) =
          fun x => if prefixState P m x = 1 then 1 else 0 := by
        funext x
        simp [ReadOnceProgram.prefixState_succ, hm]
      rw [hsame]
      exact ih hk

/-- **Order-invariant level-`k` Fourier bound for width-2 ROBPs** (folklore; cf.
[ForbesKelley2018]): for every read-once branching program `P` of width at most `2`, every
coordinate permutation `π`, and every `k ≥ 1`, the level-`k` Fourier `ℓ₁` weight of
`x ↦ bitVal ℝ (P.evalPerm π x)` is at most `1`. This holds unconditionally for all `L` and
`k ≥ 1`. -/
theorem fourierLevelL1_evalPerm_bitVal_le_one {L : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ 2) (P : ReadOnceProgram L State Bool)
    (π : Equiv.Perm (Fin L)) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => bitVal ℝ (P.evalPerm π x)) k ≤ 1 := by
  have hstd : ∀ (Q : ReadOnceProgram L (Fin 2) Bool),
      fourierLevelL1 (fun x => bitVal ℝ (Q.eval x)) k ≤ 1 := by
    intro Q
    let aL : (Fin L → Bool) → ℝ := fun x => if prefixState Q L x = 1 then 1 else 0
    have hL : fourierLevelL1 aL k ≤ 1 := fourierLevelL1_prefix_fin2_le_one Q L hk
    have hcases : (Q.accept 0 = Q.accept 1) ∨
        (Q.accept 0 = false ∧ Q.accept 1 = true) ∨
        (Q.accept 0 = true ∧ Q.accept 1 = false) := by
      cases h0 : Q.accept 0 <;> cases h1 : Q.accept 1 <;> simp
    rcases hcases with heq | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hfn : (fun x => bitVal ℝ (Q.eval x)) = fun _ => bitVal ℝ (Q.accept 0) := by
        funext x
        rcases fin2_eq_zero_or_one (Q.finalState x) with hs | hs <;>
          simp [ReadOnceProgram.eval, hs, heq]
      rw [hfn, fourierLevelL1_const _ (by omega)]
      norm_num
    · have hfn : (fun x => bitVal ℝ (Q.eval x)) = aL := by
        funext x
        rcases fin2_eq_zero_or_one (Q.finalState x) with hs | hs <;>
          simp [aL, prefixState_length, ReadOnceProgram.eval, hs, h0, h1, bitVal]
      rwa [hfn]
    · have hfn : (fun x => bitVal ℝ (Q.eval x)) = fun x => 1 - aL x := by
        funext x
        rcases fin2_eq_zero_or_one (Q.finalState x) with hs | hs <;>
          simp [aL, prefixState_length, ReadOnceProgram.eval, hs, h0, h1, bitVal]
      rwa [hfn, fourierLevelL1_one_sub aL hk]
  rw [show (fun x => bitVal ℝ (P.evalPerm π x)) = fun x => bitVal ℝ (P.eval fun i => x (π i)) from
      rfl, fourierLevelL1_comp_perm π (fun y => bitVal ℝ (P.eval y)) k]
  have hpos : 0 < Fintype.card State := Fintype.card_pos_iff.2 ⟨P.start⟩
  have h12 : Fintype.card State = 1 ∨ Fintype.card State = 2 := by omega
  rcases h12 with hc1 | hc2
  · have : Subsingleton State := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hconst : (fun x => bitVal ℝ (P.eval x)) = fun _ => bitVal ℝ (P.accept P.start) := by
      funext x
      rw [ReadOnceProgram.eval, Subsingleton.elim (P.finalState x) P.start]
    rw [hconst, fourierLevelL1_const _ (by omega)]
    norm_num
  · let e : State ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
    have heval : (fun x => bitVal ℝ (P.eval x)) = fun x => bitVal ℝ ((P.mapState e).eval x) := by
      funext x; rw [ReadOnceProgram.eval_mapState]
    rw [heval]
    exact hstd (P.mapState e)

/-- Order-invariant level-`k` Fourier bound for `±1`-valued width-`≤ 2` ROBPs (`L_{1,k} ≤ 2`). -/
theorem fourierLevelL1_evalPerm_signVal_le_two {L : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ 2) (P : ReadOnceProgram L State Bool)
    (π : Equiv.Perm (Fin L)) {k : ℕ} (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => signVal (P.evalPerm π x)) k ≤ 2 := by
  rw [fourierLevelL1_signVal_eq_two_mul_bitVal _ hk]
  linarith [fourierLevelL1_evalPerm_bitVal_le_one hState P π hk]

/-- **Distribution-level small-bias fooling for width-`≤ 2` ROBPs**: any `δ`-biased distribution
(`0 ≤ δ`) on `BitString L` fools every width-`≤ 2` read-once branching program in arbitrary
coordinate order within `L * δ`. -/
theorem isSmallBias_fools_widthTwo_evalPerm {L : ℕ} {X : PMF (BitString L)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hX : IsSmallBias δ X)
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ 2)
    (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)) :
    Fools X ((L : ℝ) * δ) (fun x => bitVal ℝ (P.evalPerm π x)) := by
  have hsum_le : ∑ k ∈ Finset.Icc 1 (Fintype.card (Fin L)),
      fourierLevelL1 (fun x => bitVal ℝ (P.evalPerm π x)) k ≤ L := by
    calc ∑ k ∈ Finset.Icc 1 (Fintype.card (Fin L)),
          fourierLevelL1 (fun x => bitVal ℝ (P.evalPerm π x)) k
        ≤ ∑ _k ∈ Finset.Icc 1 L, (1 : ℝ) := by
          rw [Fintype.card_fin]
          refine sum_le_sum fun k hk => ?_
          exact fourierLevelL1_evalPerm_bitVal_le_one hState P π (mem_Icc.1 hk).1
      _ = L := by simp
  exact fools_of_isSmallBias_of_fourierLevelL1 hδ hX (fun x => bitVal ℝ (P.evalPerm π x)) hsum_le

/-- Existential `O(log(L / ε))`-seed generator fooling every width-`≤ 2` ROBP in arbitrary
coordinate order, obtained by instantiating `isSmallBias_fools_widthTwo_evalPerm` with
`exists_isSmallBias_uniformOfFintype_map` (`Powering`).

**Scope note:** this existential corollary does not certify uniform machine-level
polynomial-time computability. The substantive statements are the distribution-level
`isSmallBias_fools_widthTwo_evalPerm` together with `fourierLevelL1_evalPerm_bitVal_le_one` and
`Powering.isSmallBias_powering`. -/
theorem exists_widthTwoPRG_fools_evalPerm (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℕ) (g : BitString s → BitString L),
      s ≤ 2 * (Nat.clog 2 (max 2 (L * L * (Nat.ceil (1 / ε) + 1)))) ∧
      ∀ {State : Type*} [Fintype State], Fintype.card State ≤ 2 →
        ∀ (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)),
          Fools ((PMF.uniformOfFintype (BitString s)).map g) ε
            (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let invE : ℕ := Nat.ceil (1 / ε) + 1
  let m : ℕ := Nat.clog 2 (max 2 (L * L * invE))
  have hm0 : m ≠ 0 := by
    have h2 : 2 ≤ max 2 (L * L * invE) := le_max_left _ _
    exact Nat.ne_of_gt (Nat.clog_pos (by decide) h2)
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map L hm0
  refine ⟨2 * m, g, le_rfl, ?_⟩
  intro State _ hState P π
  have hbias0 : 0 ≤ ((L - 1 : ℕ) / 2 ^ m : ℝ) := by positivity
  have hfools := isSmallBias_fools_widthTwo_evalPerm hbias0 hg hState P π
  refine hfools.mono ?_
  have hpow : L * L * invE ≤ 2 ^ m :=
    (le_max_right 2 _).trans (Nat.le_pow_clog (by decide) _)
  have hpowR : ((L : ℝ) * L * invE) ≤ (2 : ℝ) ^ m := by exact_mod_cast hpow
  have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  have hinv_pos : (0 : ℝ) < invE := by
    dsimp only [invE]
    positivity
  have h1e : 1 / (invE : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ Nat.ceil (1 / ε) := Nat.le_ceil _
    have hceil1 : 1 / ε ≤ (invE : ℝ) := by
      dsimp only [invE]
      cast_linarith
    rw [div_le_iff₀ hinv_pos]
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * invE := mul_le_mul_of_nonneg_left hceil1 hε.le
  calc (L : ℝ) * (((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
      ≤ (L : ℝ) * ((L : ℝ) / (2 : ℝ) ^ m) := by gcongr
    _ = ((L : ℝ) * L) / (2 : ℝ) ^ m := by ring
    _ ≤ 1 / (invE : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hinv_pos]
        linarith
    _ ≤ ε := h1e

end WidthTwoFourier

section MatrixTruncation

private noncomputable def segProd {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ) (a : ℕ) :
    ℕ → Matrix (Fin w) (Fin w) ℝ
  | 0 => 1
  | d + 1 => segProd F a d * F (a + d)

private theorem segProd_zero {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ) (a : ℕ) :
    segProd F a 0 = 1 := rfl

private theorem segProd_succ {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ) (a d : ℕ) :
    segProd F a (d + 1) = segProd F a d * F (a + d) := rfl

private noncomputable def choiceProd {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (S : Finset ℕ) (a d : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  segProd (fun i => if i ∈ S then B i else A i) a d

private theorem choiceProd_smul {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (c : ℕ → ℝ) (S : Finset ℕ) (a d : ℕ) :
    choiceProd A (fun i => c i • B i) S a d =
      (∏ i ∈ S ∩ Finset.Ico a (a + d), c i) • choiceProd A B S a d := by
  induction d with
  | zero =>
    simp [choiceProd, segProd]
  | succ d ih =>
    have hsplit : S ∩ Finset.Ico a (a + (d + 1)) =
        if a + d ∈ S then insert (a + d) (S ∩ Finset.Ico a (a + d))
        else S ∩ Finset.Ico a (a + d) := by
      ext i
      by_cases had : a + d ∈ S <;> by_cases hiS : i ∈ S <;> by_cases heq : i = a + d <;>
        simp [had, hiS, heq] <;> omega
    rw [choiceProd, segProd_succ]
    change choiceProd A (fun i => c i • B i) S a d * _ = _
    rw [ih]
    conv_rhs => rw [choiceProd, segProd_succ]
    dsimp only [choiceProd]
    by_cases had : a + d ∈ S
    · have hnot : a + d ∉ S ∩ Finset.Ico a (a + d) := by simp
      simp only [had, ↓reduceIte, hsplit, Finset.prod_insert hnot]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    · simp only [had, ↓reduceIte, hsplit]
      rw [Matrix.smul_mul]

private theorem choiceProd_smul_zero {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (c : ℕ → ℝ) {S : Finset ℕ} {m : ℕ} (hS : S ⊆ Finset.range m) :
    choiceProd A (fun i => c i • B i) S 0 m = (∏ i ∈ S, c i) • choiceProd A B S 0 m := by
  have hinter : S ∩ Finset.Ico 0 (0 + m) = S := by
    ext i
    simp only [mem_inter, mem_Ico, Nat.zero_le, zero_add, true_and, and_iff_left_iff_imp]
    intro hi
    exact mem_range.1 (hS hi)
  have h := choiceProd_smul A B c S 0 m
  rwa [hinter] at h

private theorem choiceProd_agrees {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    {S T : Finset ℕ} (a d : ℕ) (hST : ∀ i, a ≤ i → i < a + d → (i ∈ S ↔ i ∈ T)) :
    choiceProd A B S a d = choiceProd A B T a d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [choiceProd, segProd_succ, choiceProd, segProd_succ]
    have ih' := ih fun i hi hlt => hST i hi (lt_trans hlt (by omega))
    have hlast : a + d ∈ S ↔ a + d ∈ T := hST (a + d) (by omega) (by omega)
    change choiceProd A B S a d * _ = choiceProd A B T a d * _
    rw [ih']
    simp [hlast]

private noncomputable def lowPart {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (k m : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  ∑ S ∈ (Finset.range m).powerset.filter (fun S => #S < k), choiceProd A B S 0 m

private noncomputable def exactHit {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (j k : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  ∑ S ∈ (Finset.range j).powerset.filter (fun S => #S = k - 1),
    choiceProd A B (insert j S) 0 (j + 1)

private theorem lowPart_mul_add {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    lowPart A B k m * (A m + B m) = lowPart A B k (m + 1) + exactHit A B m k := by
  let P0 := (Finset.range m).powerset.filter fun S => #S < k
  let P1 := (Finset.range (m + 1)).powerset.filter fun S => #S < k
  have hnotMem {S : Finset ℕ} (hS : S ⊆ Finset.range m) : m ∉ S := fun hm =>
    Nat.lt_irrefl m (mem_range.1 (hS hm))
  have hA : lowPart A B k m * A m =
      ∑ S ∈ P1.filter (fun S => m ∉ S), choiceProd A B S 0 (m + 1) := by
    rw [lowPart, Finset.sum_mul]
    have heq_set : P1.filter (fun S => m ∉ S) = P0 := by
      ext S
      simp only [P1, P0, mem_filter, mem_powerset]
      refine ⟨fun ⟨⟨hsub, hlt⟩, hmS⟩ => ⟨fun i hi => mem_range.2 ?_, hlt⟩,
        fun ⟨hsub, hlt⟩ => ⟨⟨fun i hi => mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 (hsub hi))),
          hlt⟩, hnotMem hsub⟩⟩
      have hi' := mem_range.1 (hsub hi)
      have him : i ≠ m := fun h => hmS (h ▸ hi)
      omega
    rw [heq_set]
    refine sum_congr rfl fun S hS => ?_
    dsimp only [choiceProd]
    rw [segProd_succ, Nat.zero_add]
    simp [hnotMem (mem_powerset.1 (mem_filter.1 hS).1)]
  have hinsert (S : Finset ℕ) :
      choiceProd A B S 0 m * B m = choiceProd A B (insert m S) 0 (m + 1) := by
    have hpref : choiceProd A B S 0 m = choiceProd A B (insert m S) 0 m :=
      choiceProd_agrees A B 0 m fun i _ him => by
        rw [Nat.zero_add] at him
        simp only [mem_insert]
        exact ⟨Or.inr, by rintro (rfl | hi) <;> [omega; exact hi]⟩
    dsimp only [choiceProd]
    rw [segProd_succ, Nat.zero_add]
    simp only [mem_insert_self, ↓reduceIte]
    exact congrArg (· * B m) hpref
  have hhit : ∑ S ∈ P0.filter (fun S => #S = k - 1), choiceProd A B S 0 m * B m =
      exactHit A B m k := by
    have heq_set : P0.filter (fun S => #S = k - 1) =
        (Finset.range m).powerset.filter fun S => #S = k - 1 := by
      ext S
      simp only [P0, mem_filter, mem_powerset]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩
    rw [heq_set, exactHit]
    exact sum_congr rfl fun S _ => hinsert S
  have hlt_B : ∑ S ∈ P0.filter (fun S => #S ≠ k - 1), choiceProd A B S 0 m * B m =
      ∑ S ∈ P1.filter (fun S => m ∈ S), choiceProd A B S 0 (m + 1) := by
    refine Finset.sum_bij (fun S _ => insert m S) ?_ ?_ ?_ (fun S _ => hinsert S)
    · intro S hS
      simp only [P0, P1, mem_filter, mem_powerset] at hS ⊢
      refine ⟨⟨fun i hi => mem_range.2 ?_, ?_⟩, mem_insert_self _ _⟩
      · rcases mem_insert.1 hi with rfl | hiS
        · omega
        · exact Nat.lt_succ_of_lt (mem_range.1 (hS.1.1 hiS))
      · rw [card_insert_of_notMem (hnotMem hS.1.1)]
        omega
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [P0, mem_filter, mem_powerset] at hS₁ hS₂
      have her := congrArg (fun T : Finset ℕ => T.erase m) h
      simpa [erase_insert (hnotMem hS₁.1.1), erase_insert (hnotMem hS₂.1.1)] using her
    · intro T hT
      simp only [P0, P1, mem_filter, mem_powerset] at hT ⊢
      have hce := card_erase_of_mem hT.2
      have hpos := Finset.card_pos.2 ⟨m, hT.2⟩
      refine ⟨T.erase m, ⟨⟨fun i hi => mem_range.2 ?_, by omega⟩, by omega⟩, insert_erase hT.2⟩
      have hiT := mem_erase.1 hi
      have := mem_range.1 (hT.1.1 hiT.2)
      omega
  have hB : lowPart A B k m * B m =
      exactHit A B m k + ∑ S ∈ P1.filter (fun S => m ∈ S), choiceProd A B S 0 (m + 1) := by
    rw [lowPart, Finset.sum_mul,
      ← Finset.sum_filter_add_sum_filter_not P0 (fun S => #S = k - 1), hhit, hlt_B]
  rw [Matrix.mul_add, hA, hB, lowPart, ← Finset.sum_filter_add_sum_filter_not P1 (fun S => m ∈ S)]
  abel

private theorem truncProd_eq {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    segProd (fun i => A i + B i) 0 m =
      lowPart A B k m +
        ∑ j ∈ Finset.range m, exactHit A B j k *
          segProd (fun i => A i + B i) (j + 1) (m - (j + 1)) := by
  induction m with
  | zero =>
    have hpow : ((Finset.range 0).powerset.filter fun S => #S < k) = {∅} := by
      ext S
      simp only [Finset.range_zero, powerset_empty, mem_filter, mem_singleton]
      exact ⟨fun ⟨h, _⟩ => h, fun h => by
        subst h; exact ⟨rfl, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩⟩
    rw [lowPart, hpow, sum_singleton, choiceProd, segProd_zero]
    simp [segProd]
  | succ m ih =>
    rw [segProd_succ, Nat.zero_add, ih, Matrix.add_mul, lowPart_mul_add A B hk m, Finset.sum_mul,
      Finset.sum_range_succ, show m + 1 - (m + 1) = 0 by omega, segProd_zero, Matrix.mul_one]
    have htail : ∑ j ∈ Finset.range m,
          (exactHit A B j k * segProd (fun i => A i + B i) (j + 1) (m - (j + 1))) * (A m + B m) =
        ∑ j ∈ Finset.range m,
          exactHit A B j k * segProd (fun i => A i + B i) (j + 1) (m + 1 - (j + 1)) := by
      refine sum_congr rfl fun j hj => ?_
      have hjm : j < m := mem_range.1 hj
      rw [Matrix.mul_assoc]
      congr 1
      rw [show m + 1 - (j + 1) = (m - (j + 1)) + 1 by omega, segProd_succ,
        show j + 1 + (m - (j + 1)) = m by omega]
    rw [htail]
    abel

private def rowL1LeOne {w : ℕ} (M : Matrix (Fin w) (Fin w) ℝ) : Prop :=
  ∀ u : Fin w, ∑ v : Fin w, |M u v| ≤ 1

private theorem rowL1LeOne_one {w : ℕ} : rowL1LeOne (1 : Matrix (Fin w) (Fin w) ℝ) := fun u => by
  simp only [Matrix.one_apply]
  calc ∑ v : Fin w, |if u = v then (1 : ℝ) else 0|
      = ∑ v : Fin w, (if u = v then (1 : ℝ) else 0) :=
        sum_congr rfl fun v _ => by split_ifs <;> norm_num
    _ ≤ 1 := by simp

private theorem rowL1LeOne_mul {w : ℕ} {A B : Matrix (Fin w) (Fin w) ℝ}
    (hA : rowL1LeOne A) (hB : rowL1LeOne B) : rowL1LeOne (A * B) := fun u => by
  calc ∑ v : Fin w, |(A * B) u v|
      = ∑ v : Fin w, |∑ r : Fin w, A u r * B r v| := by simp [Matrix.mul_apply]
    _ ≤ ∑ v : Fin w, ∑ r : Fin w, |A u r| * |B r v| :=
        sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun r _ => abs_mul _ _)
    _ = ∑ r : Fin w, |A u r| * ∑ v : Fin w, |B r v| := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ r : Fin w, |A u r| * 1 :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hB r) (abs_nonneg _)
    _ ≤ 1 := by simpa using hA u

private theorem rowL1LeOne_segProd {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (hF : ∀ i, rowL1LeOne (F i)) (a d : ℕ) : rowL1LeOne (segProd F a d) := by
  induction d with
  | zero => exact rowL1LeOne_one
  | succ d ih => exact rowL1LeOne_mul ih (hF (a + d))

private noncomputable def stepMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) : Matrix (Fin w) (Fin w) ℝ :=
  fun u v => if h : i < L then if P.step ⟨i, h⟩ u b = v then 1 else 0
    else if u = v then 1 else 0

private noncomputable def stepMat₀ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  ((1 / 2 : ℝ) • (stepMat P i false + stepMat P i true))

private noncomputable def stepMat₁ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  ((1 / 2 : ℝ) • (stepMat P i false - stepMat P i true))

private theorem stepMat_eq {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) :
    stepMat P i b = stepMat₀ P i + (if b then (-1 : ℝ) else 1) • stepMat₁ P i := by
  ext u v
  cases b <;> simp [stepMat₀, stepMat₁] <;> ring

private theorem stepMat_nonneg {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) (u v : Fin w) : 0 ≤ stepMat P i b u v := by
  dsimp only [stepMat]
  split_ifs <;> norm_num

private theorem stepMat_row_sum {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) (u : Fin w) : ∑ v : Fin w, stepMat P i b u v = 1 := by
  dsimp only [stepMat]
  split_ifs with h <;> simp

private theorem rowL1LeOne_stepMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) : rowL1LeOne (stepMat P i b) := fun u => by
  calc ∑ v : Fin w, |stepMat P i b u v|
      = ∑ v : Fin w, stepMat P i b u v :=
        sum_congr rfl fun v _ => abs_of_nonneg (stepMat_nonneg P i b u v)
    _ ≤ 1 := (stepMat_row_sum P i b u).le

private theorem rowL1LeOne_stepMat₀ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) : rowL1LeOne (stepMat₀ P i) := fun u => by
  calc ∑ v : Fin w, |stepMat₀ P i u v|
      ≤ ∑ v : Fin w, (1 / 2 : ℝ) * (|stepMat P i false u v| + |stepMat P i true u v|) := by
        refine sum_le_sum fun v _ => ?_
        simp only [stepMat₀, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = (1 / 2 : ℝ) * (∑ v, |stepMat P i false u v| + ∑ v, |stepMat P i true u v|) := by
        simp_rw [← mul_sum, sum_add_distrib]
    _ ≤ (1 / 2 : ℝ) * (1 + 1) := by
        gcongr
        · exact rowL1LeOne_stepMat P i false u
        · exact rowL1LeOne_stepMat P i true u
    _ = 1 := by norm_num

private noncomputable def startVec {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    Fin w → ℝ :=
  fun u => if u = P.start then 1 else 0

private noncomputable def accVec {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    Fin w → ℝ :=
  fun v => bitVal ℝ (P.accept v)

private theorem startVec_vecMul_stepMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (x : Fin L → Bool) :
    Matrix.vecMul (startVec P)
        (segProd (fun i => stepMat P i (if hi : i < L then x ⟨i, hi⟩ else false)) 0 m) =
      fun s => if prefixState P m x = s then 1 else 0 := by
  induction m with
  | zero =>
    ext s
    simp [segProd, startVec, ReadOnceProgram.prefixState_zero, eq_comm]
  | succ m ih =>
    rw [segProd_succ, Nat.zero_add, ← Matrix.vecMul_vecMul, ih]
    ext s
    simp only [Matrix.vecMul, dotProduct, ReadOnceProgram.prefixState_succ]
    have hsum : ∑ u : Fin w, (if prefixState P m x = u then (1 : ℝ) else 0) *
        stepMat P m (if hm : m < L then x ⟨m, hm⟩ else false) u s =
        stepMat P m (if hm : m < L then x ⟨m, hm⟩ else false) (prefixState P m x) s := by
      simp
    rw [hsum, stepMat]
    split_ifs <;> simp_all [eq_comm]

private theorem eval_eq_startVec_dotProduct {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (x : Fin L → Bool) :
    bitVal ℝ (P.eval x) =
      startVec P ⬝ᵥ Matrix.mulVec
        (segProd (fun i => stepMat P i (if hi : i < L then x ⟨i, hi⟩ else false)) 0 L)
        (accVec P) := by
  rw [Matrix.dotProduct_mulVec, startVec_vecMul_stepMat, prefixState_length]
  simp [dotProduct, accVec, ReadOnceProgram.eval]

private noncomputable def restrShift {L : ℕ} (T X : Fin L → Bool) (i : ℕ) : ℝ :=
  if hi : i < L then if T ⟨i, hi⟩ then 0 else if X ⟨i, hi⟩ then -1 else 1 else 0

private noncomputable def restrMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) (i : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  stepMat₀ P i + restrShift T X i • stepMat₁ P i

private theorem expect_update_split {L : ℕ} (i : Fin L) (h : (Fin L → Bool) → ℝ) :
    𝔼 u : Fin L → Bool, h u =
      (1 / 2 : ℝ) * (𝔼 u : Fin L → Bool, h (Function.update u i false) +
        𝔼 u : Fin L → Bool, h (Function.update u i true)) := by
  let flip : Fin L → Bool := fun j => decide (j = i)
  have hswap : 𝔼 u : Fin L → Bool, h u = 𝔼 u : Fin L → Bool, h (u + flip) :=
    (Fintype.expect_equiv (Equiv.addRight flip) _ _ fun _ => rfl).symm
  have hsum : 𝔼 u : Fin L → Bool, h u + 𝔼 u : Fin L → Bool, h (u + flip) =
      𝔼 u : Fin L → Bool, h (Function.update u i false) +
        𝔼 u : Fin L → Bool, h (Function.update u i true) := by
    rw [← expect_add_distrib, ← expect_add_distrib]
    refine expect_congr rfl fun u _ => ?_
    have hself (b : Bool) (hu : u i = b) : u = Function.update u i b := by
      funext j
      by_cases hj : j = i <;> simp [hj, hu]
    have hflip (b : Bool) (hu : u i = b) : u + flip = Function.update u i (!b) := by
      funext j
      by_cases hj : j = i <;> simp [flip, Pi.add_apply, hj, hu, Bool.add_eq_xor]
    cases hu : u i
    · rw [← hself false hu, hflip false hu]
      rfl
    · rw [← hself true hu, hflip true hu, add_comm]
      rfl
  linarith

private theorem expect_restr_vecMul {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) (m : ℕ) (hm : m ≤ L) (s : Fin w) :
    (𝔼 u : Fin L → Bool,
        Matrix.vecMul (startVec P) (segProd (fun i =>
          stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
          0 m) s) =
      Matrix.vecMul (startVec P) (segProd (restrMat P T X) 0 m) s := by
  induction m generalizing s with
  | zero => simp [segProd]
  | succ m ih =>
    have hmL : m < L := Nat.lt_of_succ_le hm
    let idx : Fin L := ⟨m, hmL⟩
    have hupd_step (u : Fin L → Bool) (b : Bool) :
        Matrix.vecMul (startVec P) (segProd (fun i =>
          stepMat P i (if hi : i < L then
            (T ⟨i, hi⟩ && Function.update u idx b ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
            0 (m + 1)) s =
        ∑ r : Fin w,
          Matrix.vecMul (startVec P) (segProd (fun i =>
            stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
            0 m) r *
          stepMat P m ((T idx && b) + X idx) r s := by
      rw [segProd_succ, Nat.zero_add, ← Matrix.vecMul_vecMul]
      have hprefix :
          Matrix.vecMul (startVec P) (segProd (fun i =>
            stepMat P i (if hi : i < L then
              (T ⟨i, hi⟩ && Function.update u idx b ⟨i, hi⟩) + X ⟨i, hi⟩ else false)) 0 m) =
          Matrix.vecMul (startVec P) (segProd (fun i =>
            stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
            0 m) := by
        rw [startVec_vecMul_stepMat (x := fun i => (T i && Function.update u idx b i) + X i),
          startVec_vecMul_stepMat (x := fun i => (T i && u i) + X i)]
        ext r
        have harg : prefixState P m (fun i => (T i && Function.update u idx b i) + X i) =
            prefixState P m (fun i => (T i && u i) + X i) :=
          prefixState_agrees_of_lt P m fun j hjm => by
            have hj : j ≠ idx := fun h => by subst h; exact absurd hjm (by simp [idx])
            simp [Function.update, hj]
        rw [harg]
      rw [hprefix, Matrix.vecMul, dotProduct]
      refine sum_congr rfl fun r _ => ?_
      simp [hmL, idx]
    rw [expect_update_split idx (fun u =>
      Matrix.vecMul (startVec P) (segProd (fun i =>
        stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
        0 (m + 1)) s)]
    simp_rw [hupd_step, expect_sum_comm, ← expect_mul]
    have hxbool (a b c : Bool) : (a && b) + c = xor (a && b) c := by
      cases a <;> cases b <;> cases c <;> decide
    have havg (r : Fin w) :
        (1 / 2 : ℝ) * (stepMat P m ((T idx && false) + X idx) r s +
          stepMat P m ((T idx && true) + X idx) r s) =
          restrMat P T X m r s := by
      rw [hxbool, hxbool]
      dsimp only [restrMat, restrShift]
      cases hTm : T idx <;> cases hXm : X idx <;>
        simp [hmL, idx, hTm, hXm, stepMat₀, stepMat₁] <;> ring
    calc (1 / 2 : ℝ) *
          (∑ r : Fin w,
            (𝔼 u : Fin L → Bool,
              Matrix.vecMul (startVec P) (segProd (fun i => stepMat P i (if hi : i < L then
                (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false)) 0 m) r) *
              stepMat P m ((T idx && false) + X idx) r s +
           ∑ r : Fin w,
            (𝔼 u : Fin L → Bool,
              Matrix.vecMul (startVec P) (segProd (fun i => stepMat P i (if hi : i < L then
                (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false)) 0 m) r) *
              stepMat P m ((T idx && true) + X idx) r s)
        = ∑ r : Fin w,
            Matrix.vecMul (startVec P) (segProd (restrMat P T X) 0 m) r *
              restrMat P T X m r s := by
          rw [← sum_add_distrib, Finset.mul_sum]
          refine sum_congr rfl fun r _ => ?_
          rw [ih (Nat.le_of_succ_le hm) r, ← havg r]
          ring
      _ = Matrix.vecMul (startVec P) (segProd (restrMat P T X) 0 (m + 1)) s := by
          rw [segProd_succ, Nat.zero_add, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]

private theorem expect_restr_eval_eq {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) :
    (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (T i && u i) + X i))) =
      startVec P ⬝ᵥ Matrix.mulVec (segProd (restrMat P T X) 0 L) (accVec P) := by
  have hev (u : Fin L → Bool) :
      bitVal ℝ (P.eval (fun i => (T i && u i) + X i)) =
        Matrix.vecMul (startVec P) (segProd (fun i =>
          stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
          0 L) ⬝ᵥ accVec P := by
    rw [eval_eq_startVec_dotProduct P (fun i => (T i && u i) + X i), Matrix.dotProduct_mulVec]
  calc (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (T i && u i) + X i)))
      = 𝔼 u : Fin L → Bool, ∑ s : Fin w,
          Matrix.vecMul (startVec P) (segProd (fun i =>
            stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
            0 L) s * accVec P s := by
          refine expect_congr rfl fun u _ => ?_
          rw [hev u, dotProduct]
    _ = ∑ s : Fin w,
          (𝔼 u : Fin L → Bool, Matrix.vecMul (startVec P) (segProd (fun i =>
            stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
            0 L) s) * accVec P s := by
          rw [expect_sum_comm]
          refine Finset.sum_congr rfl fun s _ => (expect_mul _ _ _).symm
    _ = ∑ s : Fin w,
          Matrix.vecMul (startVec P) (segProd (restrMat P T X) 0 L) s * accVec P s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [expect_restr_vecMul P T X L le_rfl]
    _ = startVec P ⬝ᵥ Matrix.mulVec (segProd (restrMat P T X) 0 L) (accVec P) := by
          rw [← dotProduct, Matrix.dotProduct_mulVec]

private theorem expect_eval_eq_stepMat₀ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) =
      startVec P ⬝ᵥ Matrix.mulVec (segProd (stepMat₀ P) 0 L) (accVec P) := by
  have h := expect_restr_eval_eq P (fun _ => true) (fun _ => false)
  have hfn : (fun u : Fin L → Bool => bitVal ℝ (P.eval fun i => (true && u i) + false)) =
      fun u => bitVal ℝ (P.eval u) := by
    funext u; simp [Bool.add_eq_xor]
  have hmat : segProd (restrMat P (fun _ => true) (fun _ => false)) 0 L =
      segProd (stepMat₀ P) 0 L := by
    congr 1; funext i; simp [restrMat, restrShift]
  rw [hfn, hmat] at h
  exact h

private theorem fourierCoeff_prefixState_succ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {m : ℕ} (hmL : m < L) (U : Finset (Fin L)) (s : Fin w) :
    fourierCoeff (fun y => if prefixState P (m + 1) y = s then (1 : ℝ) else 0) U =
      ∑ r : Fin w,
        (fourierCoeff (fun y => if prefixState P m y = r then (1 : ℝ) else 0) U *
            stepMat₀ P m r s +
          fourierCoeff (fun y => if prefixState P m y = r then (1 : ℝ) else 0)
            (symmDiff {⟨m, hmL⟩} U) * stepMat₁ P m r s) := by
  let idx : Fin L := ⟨m, hmL⟩
  have hstep (y : Fin L → Bool) :
      (if prefixState P (m + 1) y = s then (1 : ℝ) else 0) =
        ∑ r : Fin w, (if prefixState P m y = r then (1 : ℝ) else 0) *
          (stepMat₀ P m r s + chi ℝ {idx} y * stepMat₁ P m r s) := by
    simp only [ReadOnceProgram.prefixState_succ, hmL, ↓reduceDIte]
    have hpick : (if P.step idx (prefixState P m y) (y idx) = s then (1 : ℝ) else 0) =
        ∑ r : Fin w, (if prefixState P m y = r then (1 : ℝ) else 0) *
          stepMat P m (y idx) r s := by
      rw [Finset.sum_eq_single (prefixState P m y) (fun r _ hr => by simp [hr.symm])
        (fun h => absurd (mem_univ _) h)]
      simp [stepMat, hmL, idx]
    rw [hpick]
    refine sum_congr rfl fun r _ => ?_
    rw [stepMat_eq]
    cases hym : y idx <;> simp [chi_singleton, hym, idx]
  simp_rw [fourierCoeff, hstep, Finset.sum_mul, expect_sum_comm, mul_add]
  refine sum_congr rfl fun r _ => ?_
  have h1 : (𝔼 y : Fin L → Bool,
        ((if prefixState P m y = r then (1 : ℝ) else 0) * stepMat₀ P m r s) * chi ℝ U y) =
      (𝔼 y : Fin L → Bool, (if prefixState P m y = r then (1 : ℝ) else 0) * chi ℝ U y) *
        stepMat₀ P m r s := by
    rw [mul_comm, mul_expect]
    exact expect_congr rfl fun y _ => by ring
  have h2 : (𝔼 y : Fin L → Bool,
        ((if prefixState P m y = r then (1 : ℝ) else 0) * (chi ℝ {idx} y * stepMat₁ P m r s)) *
          chi ℝ U y) =
      (𝔼 y : Fin L → Bool,
        (if prefixState P m y = r then (1 : ℝ) else 0) * chi ℝ (symmDiff {idx} U) y) *
        stepMat₁ P m r s := by
    rw [mul_comm, mul_expect]
    exact expect_congr rfl fun y _ => by rw [← chi_mul_chi]; ring
  rw [← h1, ← h2, ← expect_add_distrib]
  exact expect_congr rfl fun y _ => by ring

private theorem prefixState_fourierCoeff_eq {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (hm : m ≤ L) (U : Finset (Fin L)) (s : Fin w) :
    fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U =
      if ∀ i ∈ U, i.val < m then
        Matrix.vecMul (startVec P)
          (choiceProd (stepMat₀ P) (stepMat₁ P) (U.map Fin.valEmbedding) 0 m) s
      else 0 := by
  induction m generalizing U s with
  | zero =>
    have hfn : (fun y : Fin L → Bool => if prefixState P 0 y = s then (1 : ℝ) else 0) =
        fun _ => if P.start = s then 1 else 0 := rfl
    rw [hfn, fourierCoeff_const]
    by_cases hU : U = ∅
    · subst hU
      simp [choiceProd, segProd_zero, startVec, eq_comm]
    · obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hU
      have hmem : ¬ ∀ j ∈ U, j.val < 0 := fun h => by have := h i hi; omega
      rw [ite_eq_right hU, ite_eq_right hmem]
  | succ m ih =>
    have hmL : m < L := Nat.lt_of_succ_le hm
    let idx : Fin L := ⟨m, hmL⟩
    rw [fourierCoeff_prefixState_succ P hmL U s]
    split_ifs with hU_bound
    · have hstep_cp : choiceProd (stepMat₀ P) (stepMat₁ P) (U.map Fin.valEmbedding) 0 (m + 1) =
          choiceProd (stepMat₀ P) (stepMat₁ P) (U.map Fin.valEmbedding) 0 m *
            (if m ∈ U.map Fin.valEmbedding then stepMat₁ P m else stepMat₀ P m) := by
        rw [choiceProd, segProd_succ, Nat.zero_add]
        rfl
      rw [hstep_cp, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
      by_cases hidx : idx ∈ U
      · have hnot_lt_m : ¬ ∀ i ∈ U, i.val < m := fun h => by
          have := h idx hidx
          exact Nat.lt_irrefl m this
        have hsym_lt_m : ∀ i ∈ symmDiff {idx} U, i.val < m := fun i hi => by
          rcases mem_symmDiff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (mem_singleton.1 h1 ▸ hidx) h2
          · have hlt := hU_bound i h1
            have hne : i.val ≠ m := fun he => h2 (mem_singleton.2 (Fin.ext he))
            omega
        have hm_in_map : m ∈ U.map Fin.valEmbedding := mem_map.2 ⟨idx, hidx, rfl⟩
        have hpref_agree :
            choiceProd (stepMat₀ P) (stepMat₁ P) ((symmDiff {idx} U).map Fin.valEmbedding) 0 m =
              choiceProd (stepMat₀ P) (stepMat₁ P) (U.map Fin.valEmbedding) 0 m :=
          choiceProd_agrees (stepMat₀ P) (stepMat₁ P) 0 m fun i _ him => by
            simp only [mem_map, Fin.valEmbedding_apply, mem_symmDiff, mem_singleton]
            refine ⟨fun ⟨j, hj, hji⟩ => ?_, fun ⟨j, hj, hji⟩ => ⟨j, Or.inr ⟨hj, fun he => ?_⟩, hji⟩⟩
            · rcases hj with ⟨rfl, _⟩ | ⟨hj, _⟩
              · subst hji; change m < 0 + m at him; omega
              · exact ⟨j, hj, hji⟩
            · subst he; subst hji; change m < 0 + m at him; omega
        rw [ite_eq_left hm_in_map]
        refine sum_congr rfl fun r _ => ?_
        rw [ih (Nat.le_of_succ_le hm) U r, ih (Nat.le_of_succ_le hm) (symmDiff {idx} U) r,
          ite_eq_right hnot_lt_m, ite_eq_left hsym_lt_m, hpref_agree, zero_mul, zero_add]
      · have hU_lt_m : ∀ i ∈ U, i.val < m := fun i hi => by
          have hlt := hU_bound i hi
          have hne : i.val ≠ m := fun h => hidx ((Fin.ext h : i = idx) ▸ hi)
          omega
        have hsym_not_lt_m : ¬ ∀ i ∈ symmDiff {idx} U, i.val < m := fun h => by
          have := h idx (mem_symmDiff.2 (Or.inl ⟨mem_singleton_self _, hidx⟩))
          exact Nat.lt_irrefl m this
        have hm_not_map : m ∉ U.map Fin.valEmbedding := fun hm => by
          rcases mem_map.1 hm with ⟨j, hjU, hj⟩
          exact hidx ((Fin.ext (by simpa using hj) : j = idx) ▸ hjU)
        rw [ite_eq_right hm_not_map]
        refine sum_congr rfl fun r _ => ?_
        rw [ih (Nat.le_of_succ_le hm) U r, ih (Nat.le_of_succ_le hm) (symmDiff {idx} U) r,
          ite_eq_left hU_lt_m, ite_eq_right hsym_not_lt_m, zero_mul, add_zero]
    · have hnot_lt_m : ¬ ∀ i ∈ U, i.val < m := fun h =>
        hU_bound fun i hi => Nat.lt_succ_of_lt (h i hi)
      have hsym_not_lt_m : ¬ ∀ i ∈ symmDiff {idx} U, i.val < m := fun h => hU_bound fun i hi => by
        by_cases hix : i = idx
        · exact hix ▸ Nat.lt_succ_self m
        · exact Nat.lt_succ_of_lt
            (h i (mem_symmDiff.2 (Or.inr ⟨hi, fun hs => hix (mem_singleton.1 hs)⟩)))
      refine sum_eq_zero fun r _ => ?_
      rw [ih (Nat.le_of_succ_le hm) U r, ih (Nat.le_of_succ_le hm) (symmDiff {idx} U) r]
      simp [hnot_lt_m, hsym_not_lt_m]

private theorem sum_choiceProd_sq_eq_one {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (hm : m ≤ L) :
    ∑ S ∈ (Finset.range m).powerset, ∑ s : Fin w,
      Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s ^ 2 = 1 := by
  let Uf : Finset ℕ → Finset (Fin L) := fun S => (Finset.univ : Finset (Fin L)).filter fun i =>
    i.val ∈ S
  have hmap_eq : ∀ S ∈ (Finset.range m).powerset, (Uf S).map Fin.valEmbedding = S := by
    intro S hS
    ext i
    simp only [Uf, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hi
      have him : i < m := mem_range.1 ((mem_powerset.1 hS) hi)
      exact ⟨⟨i, lt_of_lt_of_le him hm⟩, hi, rfl⟩
  have hbij : ∑ S ∈ (Finset.range m).powerset, ∑ s : Fin w,
        Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s ^ 2 =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun U => ∀ i ∈ U, i.val < m),
        ∑ s : Fin w,
          fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U ^ 2 := by
    refine Finset.sum_bij (fun S _ => Uf S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Uf, mem_filter, mem_univ, true_and]
      intro i hi
      exact mem_range.1 ((mem_powerset.1 hS) hi)
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 := hmap_eq S₁ hS₁
      have h2 := hmap_eq S₂ hS₂
      rw [h, h2] at h1
      exact h1.symm
    · intro U hU
      refine ⟨U.map Fin.valEmbedding, mem_powerset.2 fun i hi => ?_, ?_⟩
      · rcases mem_map.1 hi with ⟨j, hj, rfl⟩
        exact mem_range.2 ((mem_filter.1 hU).2 j hj)
      · ext j
        simp only [Uf, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
        exact ⟨fun ⟨a, ha, h⟩ => Fin.ext h ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩
    · intro S hS
      refine sum_congr rfl fun s _ => ?_
      have hbound : ∀ i ∈ Uf S, i.val < m := fun i hi =>
        mem_range.1 ((mem_powerset.1 hS) (mem_filter.1 hi).2)
      rw [prefixState_fourierCoeff_eq P m hm (Uf S) s, ite_eq_left hbound, hmap_eq S hS]
  rw [hbij]
  have hzero : ∀ U : Finset (Fin L), ¬ (∀ i ∈ U, i.val < m) →
      ∑ s : Fin w, fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U ^ 2 =
        0 := by
    intro U hU
    refine sum_eq_zero fun s _ => ?_
    rw [prefixState_fourierCoeff_eq P m hm U s, ite_eq_right hU]
    norm_num
  calc ∑ U ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun U => ∀ i ∈ U, i.val < m),
        ∑ s : Fin w, fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U ^ 2
      = ∑ U : Finset (Fin L), ∑ s : Fin w,
          fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U ^ 2 := by
        rw [Finset.sum_filter]
        refine sum_congr rfl fun U _ => ?_
        split_ifs with hU
        · rfl
        · exact (hzero U hU).symm
    _ = ∑ s : Fin w, ∑ U : Finset (Fin L),
          fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U ^ 2 :=
        Finset.sum_comm
    _ = ∑ s : Fin w, 𝔼 y : Fin L → Bool,
          (if prefixState P m y = s then (1 : ℝ) else 0) ^ 2 := by
        refine sum_congr rfl fun s _ => (expect_sq_eq_sum_fourierCoeff_sq _).symm
    _ = 𝔼 y : Fin L → Bool, ∑ s : Fin w,
          (if prefixState P m y = s then (1 : ℝ) else 0) ^ 2 := by rw [expect_sum_comm]
    _ = 𝔼 _y : Fin L → Bool, (1 : ℝ) := by
        refine expect_congr rfl fun y _ => ?_
        calc ∑ s : Fin w, (if prefixState P m y = s then (1 : ℝ) else 0) ^ 2
            = ∑ s : Fin w, (if prefixState P m y = s then (1 : ℝ) else 0) :=
              sum_congr rfl fun s _ => by split_ifs <;> norm_num
          _ = 1 := by simp
    _ = 1 := expect_const univ_nonempty _

end MatrixTruncation

/-! ### 4. Single-round Forbes–Kelley restriction error bound -/

section SingleRound

open Cslib.BitString Finset Probability
open scoped BigOperators

private theorem expect_pmf_sq_le {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    (∑ a : α, (p a).toReal * f a) ^ 2 ≤ ∑ a : α, (p a).toReal * f a ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (p a).toReal) (fun a => Real.sqrt (p a).toReal * f a)
  have hleft : ∑ a : α, Real.sqrt (p a).toReal * (Real.sqrt (p a).toReal * f a) =
      ∑ a : α, (p a).toReal * f a := by
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have h1 : ∑ a : α, Real.sqrt (p a).toReal ^ 2 = 1 := by
    calc ∑ a : α, Real.sqrt (p a).toReal ^ 2
        = ∑ a : α, (p a).toReal := sum_congr rfl fun a _ => Real.sq_sqrt ENNReal.toReal_nonneg
      _ = 1 := Probability.PMF.sum_toReal p
  have h2 : ∑ a : α, (Real.sqrt (p a).toReal * f a) ^ 2 = ∑ a : α, (p a).toReal * f a ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hleft, h1, h2, one_mul] at hcs
  exact hcs

private theorem expect_prod_pmf_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) (f : α → β → ℝ) :
    (∑ a : α, (p a).toReal * ∑ b : β, (q b).toReal * f a b) ^ 2 ≤
      ∑ a : α, (p a).toReal * ∑ b : β, (q b).toReal * f a b ^ 2 := by
  let pq : PMF (α × β) := p.bind fun a => q.map (a, ·)
  have hpq (a : α) (b : β) : (pq (a, b)).toReal = (p a).toReal * (q b).toReal := by
    have hbind : pq (a, b) = p a * q b := by
      simp only [pq, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single a]
      · rw [tsum_eq_single b]
        · simp
        · intro b' hb'
          simp [hb'.symm]
      · intro a' ha'
        simp [Prod.mk.injEq, ha'.symm]
    rw [hbind, ENNReal.toReal_mul]
  have h := expect_pmf_sq_le pq (fun x => f x.1 x.2)
  simp only [Fintype.sum_prod_type, hpq, mul_assoc] at h
  simpa [Finset.mul_sum] using h

private theorem card_powerset_filter_le_succ_pow (L r : ℕ) :
    #((Finset.range L).powerset.filter fun S => #S ≤ r) ≤ (L + 1) ^ r := by
  induction r with
  | zero =>
    have hsub : (Finset.range L).powerset.filter (fun S => #S ≤ 0) ⊆ {∅} := by
      intro S hS
      simp only [mem_filter, Nat.le_zero, card_eq_zero] at hS
      simp [hS.2]
    exact (card_le_card hsub).trans (by simp)
  | succ r ih =>
    let Ps := (Finset.range L).powerset.filter fun S => #S ≤ r
    let Qs := (Finset.range L).powerset.filter fun S => #S ≤ r + 1
    let g : Fin (L + 1) × Finset ℕ → Finset ℕ := fun p =>
      if h : p.1.val < L then insert p.1.val p.2 else p.2
    have hsub : Qs ⊆ ((Finset.univ : Finset (Fin (L + 1))) ×ˢ Ps).image g := by
      intro S hS
      have hSr := mem_filter.1 hS
      by_cases hle : #S ≤ r
      · refine mem_image.2 ⟨(Fin.last L, S), mem_product.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · exact mem_filter.2 ⟨hSr.1, hle⟩
        · simp [g]
      · have hne : S.Nonempty := by
          rw [← ne_empty_iff_nonempty]
          intro h0; subst h0; simp at hle
        obtain ⟨i, hi⟩ := hne
        have hiL : i < L := mem_range.1 ((mem_powerset.1 hSr.1) hi)
        refine mem_image.2 ⟨(⟨i, by omega⟩, S.erase i), mem_product.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · refine mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 hSr.1)),
            ?_⟩
          rw [card_erase_of_mem hi]
          omega
        · simp [g, hiL, insert_erase hi]
    calc #Qs ≤ #(((Finset.univ : Finset (Fin (L + 1))) ×ˢ Ps).image g) := card_le_card hsub
      _ ≤ #((Finset.univ : Finset (Fin (L + 1))) ×ˢ Ps) := card_image_le
      _ = (L + 1) * #Ps := by rw [card_product, card_univ, Fintype.card_fin]
      _ ≤ (L + 1) * (L + 1) ^ r := Nat.mul_le_mul_left _ ih
      _ = (L + 1) ^ (r + 1) := by ring

private noncomputable def toFinSet (L : ℕ) (S : Finset ℕ) : Finset (Fin L) :=
  (Finset.univ : Finset (Fin L)).filter fun i => i.val ∈ S

private theorem map_valEmbedding_toFinSet {L : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range L) :
    (toFinSet L S).map Fin.valEmbedding = S := by
  ext i
  simp only [toFinSet, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj,
    fun hi => ⟨⟨i, mem_range.1 (hS hi)⟩, hi, rfl⟩⟩

private theorem card_toFinSet {L : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range L) :
    #(toFinSet L S) = #S := by
  rw [← Finset.card_map Fin.valEmbedding, map_valEmbedding_toFinSet hS]

private theorem toFinSet_injOn (L : ℕ) :
    Set.InjOn (toFinSet L) {S : Finset ℕ | S ⊆ Finset.range L} := by
  intro S hS T hT h
  have h1 := map_valEmbedding_toFinSet hS
  have h2 := map_valEmbedding_toFinSet hT
  rw [h, h2] at h1
  exact h1.symm

private theorem restrShift_prod_eq {L : ℕ} (T X : Fin L → Bool) {S : Finset ℕ}
    (hS : S ⊆ Finset.range L) :
    ∏ i ∈ S, restrShift T X i =
      (∏ i ∈ toFinSet L S, if !T i then (1 : ℝ) else 0) * chi ℝ (toFinSet L S) X := by
  calc ∏ i ∈ S, restrShift T X i
      = ∏ i ∈ (toFinSet L S).map Fin.valEmbedding, restrShift T X i := by
        rw [map_valEmbedding_toFinSet hS]
    _ = ∏ i ∈ toFinSet L S, restrShift T X i.val := Finset.prod_map _ _ _
    _ = (∏ i ∈ toFinSet L S, if !T i then (1 : ℝ) else 0) * chi ℝ (toFinSet L S) X := by
        rw [chi_eq_prod_signVal, ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        simp only [restrShift, Fin.is_lt, ↓reduceDIte, Fin.eta]
        cases T i <;> cases X i <;> simp [signVal]

private theorem expect_prod_bit_eq_inv_two_pow {L k : ℕ} {T : PMF (Fin L → Bool)}
    (hT : IsKWiseIndependent k T) {U : Finset (Fin L)} (hU : #U ≤ k) (b : Bool) :
    ∑ t : Fin L → Bool, (T t).toReal * (∏ i ∈ U, if t i = b then (1 : ℝ) else 0) =
      (2 : ℝ)⁻¹ ^ #U := by
  have hbit (t : Fin L → Bool) (i : Fin L) :
      (if t i = b then (1 : ℝ) else 0) = (2 : ℝ)⁻¹ * (1 + signVal b * chi ℝ {i} t) := by
    rw [chi_singleton]
    cases b <;> cases t i <;> simp [signVal] <;> norm_num
  have hprod (t : Fin L → Bool) :
      (∏ i ∈ U, if t i = b then (1 : ℝ) else 0) =
        (2 : ℝ)⁻¹ ^ #U * ∑ V ∈ U.powerset, signVal b ^ #V * chi ℝ V t := by
    calc ∏ i ∈ U, (if t i = b then (1 : ℝ) else 0)
        = ∏ i ∈ U, ((2 : ℝ)⁻¹ * (1 + signVal b * chi ℝ {i} t)) :=
          prod_congr rfl fun i _ => hbit t i
      _ = (2 : ℝ)⁻¹ ^ #U * ∏ i ∈ U, (1 + signVal b * chi ℝ {i} t) := by
          rw [prod_mul_distrib, prod_const]
      _ = (2 : ℝ)⁻¹ ^ #U * ∑ V ∈ U.powerset, ∏ i ∈ V, (signVal b * chi ℝ {i} t) := by
          rw [Finset.prod_one_add]
      _ = (2 : ℝ)⁻¹ ^ #U * ∑ V ∈ U.powerset, signVal b ^ #V * chi ℝ V t := by
          congr 1
          refine sum_congr rfl fun V _ => ?_
          rw [prod_mul_distrib, prod_const, chi_eq_prod_signVal]
          congr 1
          exact prod_congr rfl fun i _ => chi_singleton i t
  have hbias_sum : ∑ t : Fin L → Bool,
      (T t).toReal * ∑ V ∈ U.powerset, signVal b ^ #V * chi ℝ V t = 1 := by
    calc ∑ t : Fin L → Bool, (T t).toReal * ∑ V ∈ U.powerset, signVal b ^ #V * chi ℝ V t
        = ∑ V ∈ U.powerset, signVal b ^ #V * bias T V := by
          simp_rw [mul_sum]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun V _ => ?_
          rw [bias, Finset.mul_sum]
          exact sum_congr rfl fun t _ => by ring
      _ = signVal b ^ #(∅ : Finset (Fin L)) * bias T ∅ := by
          refine sum_eq_single ∅ ?_ (fun h => absurd (empty_mem_powerset U) h)
          intro V hV hVne
          have hVk : #V ≤ k := (card_le_card (mem_powerset.1 hV)).trans hU
          have hb0 : bias T V = 0 := abs_nonpos_iff.1 (hT V (ne_empty_iff_nonempty.1 hVne) hVk)
          rw [hb0, mul_zero]
      _ = 1 := by simp
  calc ∑ t : Fin L → Bool, (T t).toReal * (∏ i ∈ U, if t i = b then (1 : ℝ) else 0)
      = (2 : ℝ)⁻¹ ^ #U * ∑ t : Fin L → Bool,
          (T t).toReal * ∑ V ∈ U.powerset, signVal b ^ #V * chi ℝ V t := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [hprod]
        ring
    _ = (2 : ℝ)⁻¹ ^ #U := by rw [hbias_sum, mul_one]

private theorem choiceProd_vecMul_sq_le_one {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {S : Finset ℕ} {m : ℕ} (hm : m ≤ L) (hS : S ⊆ Finset.range m) (s : Fin w) :
    Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s ^ 2 ≤ 1 := by
  have h1 := sum_choiceProd_sq_eq_one P m hm
  have hmem : S ∈ (Finset.range m).powerset := mem_powerset.2 hS
  have hinner : Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s ^ 2 ≤
      ∑ s' : Fin w,
        Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s' ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ s)
  have houter : (∑ s' : Fin w,
        Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s' ^ 2) ≤
      ∑ A ∈ (Finset.range m).powerset, ∑ s' : Fin w,
        Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) A 0 m) s' ^ 2 :=
    Finset.single_le_sum (f := fun A => ∑ s' : Fin w,
      Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) A 0 m) s' ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hmem
  exact (hinner.trans houter).trans_eq h1

private theorem choiceProd_vecMul_abs_le_one {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {S : Finset ℕ} {m : ℕ} (hm : m ≤ L) (hS : S ⊆ Finset.range m) (s : Fin w) :
    |Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s| ≤ 1 := by
  have h := choiceProd_vecMul_sq_le_one P hm hS s
  rw [abs_le]
  constructor <;> nlinarith

private theorem lowPart_term_abs_le_w {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {S : Finset ℕ} (hS : S ⊆ Finset.range L) :
    |startVec P ⬝ᵥ Matrix.mulVec (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L) (accVec P)| ≤ w := by
  rw [Matrix.dotProduct_mulVec, dotProduct]
  calc |∑ s : Fin w, Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L) s *
          accVec P s|
      ≤ ∑ s : Fin w,
          |Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L) s| *
            |accVec P s| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ _s : Fin w, (1 : ℝ) * 1 := by
        refine sum_le_sum fun s _ => mul_le_mul (choiceProd_vecMul_abs_le_one P le_rfl hS s)
          ?_ (abs_nonneg _) zero_le_one
        dsimp only [accVec]
        cases P.accept s <;> simp [bitVal]
    _ = w := by simp

private theorem prod_bool_ite_abs_le_one {L : ℕ} (U : Finset (Fin L)) (t : Fin L → Bool) :
    0 ≤ (∏ i ∈ U, if !t i then (1 : ℝ) else 0) ∧
      (∏ i ∈ U, if !t i then (1 : ℝ) else 0) ≤ 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    split_ifs
    · constructor <;> linarith [ih.1, ih.2]
    · constructor <;> norm_num

private theorem abs_sum_pmf_mul_le_one {α : Type*} [Fintype α] (P : PMF α) {f : α → ℝ}
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    |∑ a, (P a).toReal * f a| ≤ 1 := by
  calc |∑ a, (P a).toReal * f a|
      ≤ ∑ a, (P a).toReal * f a :=
        (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun a _ => abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (h0 a)))
    _ ≤ ∑ a, (P a).toReal * 1 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) ENNReal.toReal_nonneg
    _ = 1 := by simp [Probability.PMF.sum_toReal]

private theorem abs_sum_prod_pmf_le {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (Q : PMF β) {f g : α → β → ℝ} (hfg : ∀ a b, |f a b| ≤ g a b) :
    |∑ a, (P a).toReal * ∑ b, (Q b).toReal * f a b| ≤
      ∑ a, (P a).toReal * ∑ b, (Q b).toReal * g a b := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
    ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hfg a b) ENNReal.toReal_nonneg

private theorem lowPart_sub_stepMat₀_dot {L w k : ℕ} (hk : 1 ≤ k)
    (P : ReadOnceProgram L (Fin w) Bool) (t x : Fin L → Bool) :
    startVec P ⬝ᵥ Matrix.mulVec
        (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
          segProd (stepMat₀ P) 0 L) (accVec P) =
      ∑ S ∈ ((Finset.range L).powerset.filter fun S => #S < k).erase ∅,
        (∏ i ∈ S, restrShift t x i) *
          (startVec P ⬝ᵥ
            Matrix.mulVec (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L) (accVec P)) := by
  have hempty : ∅ ∈ (Finset.range L).powerset.filter fun S => #S < k := by
    simp only [mem_filter, mem_powerset, empty_subset, card_empty, true_and]
    exact hk
  have hlow : lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
        segProd (stepMat₀ P) 0 L =
      ∑ S ∈ ((Finset.range L).powerset.filter fun S => #S < k).erase ∅,
        (∏ i ∈ S, restrShift t x i) • choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L := by
    rw [lowPart, ← add_sum_erase _ _ hempty]
    have h0 : choiceProd (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) ∅ 0 L =
        segProd (stepMat₀ P) 0 L := by
      rw [choiceProd_smul_zero _ _ _ (empty_subset _), prod_empty, one_smul]
      simp [choiceProd]
    rw [h0, add_sub_cancel_left]
    refine sum_congr rfl fun S hS => choiceProd_smul_zero _ _ _
      (mem_powerset.1 (mem_filter.1 (mem_of_mem_erase hS)).1)
  rw [hlow, Matrix.sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun S _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem lowPart_error_le {L w k : ℕ} (hk : 1 ≤ k) (P : ReadOnceProgram L (Fin w) Bool)
    {T X : PMF (Fin L → Bool)} {δ : ℝ} (hδ : 0 ≤ δ) (hX : IsSmallBias δ X) :
    |∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (startVec P ⬝ᵥ Matrix.mulVec
          (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
            segProd (stepMat₀ P) 0 L)
          (accVec P))| ≤
      w * (L + 1 : ℝ) ^ k * δ := by
  let P₀ : Finset (Finset ℕ) := ((Finset.range L).powerset.filter fun S => #S < k).erase ∅
  let c : Finset ℕ → ℝ := fun S =>
    startVec P ⬝ᵥ Matrix.mulVec (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 L) (accVec P)
  have hswap :
      (∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (startVec P ⬝ᵥ Matrix.mulVec
          (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
            segProd (stepMat₀ P) 0 L) (accVec P))) =
      ∑ S ∈ P₀, ∑ t : Fin L → Bool, (T t).toReal *
        ∑ x : Fin L → Bool, (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S) := by
    simp_rw [lowPart_sub_stepMat₀_dot hk P, Finset.mul_sum]
    rw [show (∑ t, ∑ x, ∑ S ∈ P₀,
          (T t).toReal * ((X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S))) =
        ∑ t, ∑ S ∈ P₀, ∑ x,
          (T t).toReal * ((X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S)) from
      sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  rw [hswap]
  have hterm : ∀ S ∈ P₀,
      |∑ t : Fin L → Bool, (T t).toReal *
        ∑ x : Fin L → Bool, (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S)| ≤ w * δ := by
    intro S hS
    have hSL : S ⊆ Finset.range L := mem_powerset.1 (mem_filter.1 (mem_of_mem_erase hS)).1
    have hUne : (toFinSet L S).Nonempty := by
      rw [← card_pos, card_toFinSet hSL]
      exact (ne_empty_iff_nonempty.1 (ne_of_mem_erase hS)).card_pos
    have hsum_eq :
        (∑ t : Fin L → Bool, (T t).toReal *
          ∑ x : Fin L → Bool, (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S)) =
        (∑ t : Fin L → Bool, (T t).toReal * ∏ i ∈ toFinSet L S, if !t i then (1 : ℝ) else 0) *
          (bias X (toFinSet L S) * c S) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun t _ => ?_
      have hx : ∑ x : Fin L → Bool, (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S) =
          (∏ i ∈ toFinSet L S, if !t i then (1 : ℝ) else 0) * bias X (toFinSet L S) * c S := by
        have hr (x : Fin L → Bool) :
            (X x).toReal * ((∏ i ∈ S, restrShift t x i) * c S) =
              ((∏ i ∈ toFinSet L S, if !t i then (1 : ℝ) else 0) * c S) *
                ((X x).toReal * chi ℝ (toFinSet L S) x) := by
          rw [restrShift_prod_eq t x hSL]; ring
        simp_rw [hr, ← Finset.mul_sum]
        change _ * bias X (toFinSet L S) = _
        ring
      rw [hx]; ring
    rw [hsum_eq, abs_mul, abs_mul]
    have hT01 := abs_sum_pmf_mul_le_one T
      (fun t => (prod_bool_ite_abs_le_one (toFinSet L S) t).1)
      (fun t => (prod_bool_ite_abs_le_one (toFinSet L S) t).2)
    calc |∑ t, (T t).toReal * ∏ i ∈ toFinSet L S, if !t i then 1 else 0| *
          (|bias X (toFinSet L S)| * |c S|)
        ≤ 1 * (δ * w) := mul_le_mul hT01 (mul_le_mul (hX _ hUne) (lowPart_term_abs_le_w P hSL)
            (abs_nonneg _) hδ) (by positivity) zero_le_one
      _ = w * δ := by ring
  have hcardP : (#P₀ : ℝ) ≤ (L + 1 : ℝ) ^ k := by
    have hsub : P₀ ⊆ (Finset.range L).powerset.filter fun S => #S ≤ k := fun S hS =>
      let hm := mem_filter.1 (mem_of_mem_erase hS)
      mem_filter.2 ⟨hm.1, hm.2.le⟩
    exact_mod_cast (card_le_card hsub).trans (card_powerset_filter_le_succ_pow L k)
  calc |∑ S ∈ P₀, _|
      ≤ ∑ S ∈ P₀, (w * δ) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = (#P₀ : ℝ) * (w * δ) := by simp
    _ ≤ (L + 1 : ℝ) ^ k * (w * δ) := mul_le_mul_of_nonneg_right hcardP (by positivity)
    _ = w * (L + 1 : ℝ) ^ k * δ := by ring

private theorem restrMat_rowL1LeOne {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) (i : ℕ) : rowL1LeOne (restrMat P T X i) := by
  by_cases hi : i < L
  · cases hT : T ⟨i, hi⟩
    · have hX1 : restrShift T X i = 1 ∨ restrShift T X i = -1 := by
        cases hX : X ⟨i, hi⟩ <;> simp [restrShift, hi, hT, hX]
      rcases hX1 with hr | hr
      · have heq : restrMat P T X i = stepMat P i false := by
          rw [restrMat, hr, one_smul, stepMat₀, stepMat₁]
          ext u v
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          ring
        rw [heq]; exact rowL1LeOne_stepMat P i false
      · have heq : restrMat P T X i = stepMat P i true := by
          rw [restrMat, hr, stepMat₀, stepMat₁]
          ext u v
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          ring
        rw [heq]; exact rowL1LeOne_stepMat P i true
    · have hr : restrShift T X i = 0 := by simp [restrShift, hi, hT]
      rw [restrMat, hr, zero_smul, add_zero]
      exact rowL1LeOne_stepMat₀ P i
  · have hr : restrShift T X i = 0 := by simp [restrShift, hi]
    rw [restrMat, hr, zero_smul, add_zero]
    exact rowL1LeOne_stepMat₀ P i

private noncomputable def exactHitTerm {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : PMF (Fin L → Bool)) (j : ℕ) (S S' : Finset ℕ) : ℝ :=
  let c (A : Finset ℕ) (s : Fin w) : ℝ :=
    Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j A) 0 (j + 1)) s
  (∑ t : Fin L → Bool, (T t).toReal *
    ((∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) *
      (∏ i ∈ toFinSet L (insert j S'), if !t i then (1 : ℝ) else 0))) *
  bias X (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) *
  (∑ s : Fin w, c S s * c S' s)

private theorem exactHit_u_sq_expand {L w k j : ℕ} (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) (T X : PMF (Fin L → Bool)) :
    ∑ s : Fin w, ∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (Matrix.vecMul (startVec P)
          (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k) s) ^ 2 =
      ∑ S ∈ (Finset.range j).powerset.filter fun S => #S = k - 1,
        ∑ S' ∈ (Finset.range j).powerset.filter fun S => #S = k - 1,
          exactHitTerm P T X j S S' := by
  let Pj := (Finset.range j).powerset.filter fun S => #S = k - 1
  let c (A : Finset ℕ) (s : Fin w) : ℝ :=
    Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j A) 0 (j + 1)) s
  have hSsubL {S : Finset ℕ} (hS : S ∈ Pj) : insert j S ⊆ Finset.range L := fun i hi => by
    rcases mem_insert.1 hi with h | hiS
    · rw [h]; exact mem_range.2 hj
    · exact mem_range.2 (lt_trans (mem_range.1 ((mem_powerset.1 (mem_filter.1 hS).1) hiS)) hj)
  have hu_sq (t x : Fin L → Bool) (s : Fin w) :
      (Matrix.vecMul (startVec P)
        (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k) s) ^ 2 =
        ∑ S ∈ Pj, ∑ S' ∈ Pj,
          ((∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) *
            (∏ i ∈ toFinSet L (insert j S'), if !t i then (1 : ℝ) else 0)) *
            chi ℝ (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) x *
            (c S s * c S' s) := by
    have hexact : exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k =
        ∑ S ∈ Pj, (∏ i ∈ insert j S, restrShift t x i) •
          choiceProd (stepMat₀ P) (stepMat₁ P) (insert j S) 0 (j + 1) := by
      refine sum_congr rfl fun S hS => choiceProd_smul_zero _ _ _ fun i hi => ?_
      rcases mem_insert.1 hi with h | hiS
      · rw [h]; exact mem_range.2 (Nat.lt_succ_self j)
      · exact mem_range.2 (Nat.lt_succ_of_lt
          (mem_range.1 ((mem_powerset.1 (mem_filter.1 hS).1) hiS)))
    have hu : Matrix.vecMul (startVec P)
        (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k) s =
        ∑ S ∈ Pj, (∏ i ∈ insert j S, restrShift t x i) * c S s := by
      rw [hexact, Matrix.vecMul_sum, Finset.sum_apply]
      exact sum_congr rfl fun S _ => by rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
    rw [hu, sq, sum_mul_sum]
    refine sum_congr rfl fun S hS => sum_congr rfl fun S' hS' => ?_
    rw [restrShift_prod_eq t x (hSsubL hS), restrShift_prod_eq t x (hSsubL hS'), ← chi_mul_chi]
    ring
  simp_rw [hu_sq, Finset.mul_sum]
  calc ∑ s : Fin w, ∑ t, ∑ x, ∑ S ∈ Pj, ∑ S' ∈ Pj,
          (T t).toReal * ((X x).toReal *
            (((∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) *
              (∏ i ∈ toFinSet L (insert j S'), if !t i then (1 : ℝ) else 0)) *
              chi ℝ (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) x *
              (c S s * c S' s)))
      = ∑ S ∈ Pj, ∑ S' ∈ Pj, ∑ s : Fin w, ∑ t, ∑ x,
          (T t).toReal * ((X x).toReal *
            (((∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) *
              (∏ i ∈ toFinSet L (insert j S'), if !t i then (1 : ℝ) else 0)) *
              chi ℝ (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) x *
              (c S s * c S' s))) := by
        simp_rw [Finset.sum_comm (s := (univ : Finset (Fin L → Bool))) (t := Pj)]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ S ∈ Pj, ∑ S' ∈ Pj, exactHitTerm P T X j S S' := by
        refine sum_congr rfl fun S _ => sum_congr rfl fun S' _ => ?_
        let fT (t : Fin L → Bool) : ℝ := (T t).toReal *
          ((∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) *
            (∏ i ∈ toFinSet L (insert j S'), if !t i then (1 : ℝ) else 0))
        let fX (x : Fin L → Bool) : ℝ :=
          (X x).toReal * chi ℝ (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) x
        have hrew (s : Fin w) (t x : Fin L → Bool) :
            (T t).toReal * ((X x).toReal *
              (((∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) *
                (∏ i ∈ toFinSet L (insert j S'), if !t i then (1 : ℝ) else 0)) *
                chi ℝ (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))) x *
                (c S s * c S' s))) =
            (fT t * fX x) * (c S s * c S' s) := by
          dsimp only [fT, fX]; ring
        simp_rw [hrew, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rfl

private theorem exactHit_diag_le {L w k j : ℕ} (hk : 1 ≤ k) (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) {T X : PMF (Fin L → Bool)}
    (hT : IsKWiseIndependent k T) :
    ∑ S ∈ (Finset.range j).powerset.filter fun S => #S = k - 1, exactHitTerm P T X j S S ≤
      (2 : ℝ)⁻¹ ^ k := by
  let Pj := (Finset.range j).powerset.filter fun S => #S = k - 1
  have hjNot {S : Finset ℕ} (hS : S ∈ Pj) : j ∉ S := fun hm =>
    Nat.lt_irrefl j (mem_range.1 ((mem_powerset.1 (mem_filter.1 hS).1) hm))
  have hSsubJ {S : Finset ℕ} (hS : S ∈ Pj) : insert j S ⊆ Finset.range (j + 1) :=
    Finset.insert_subset_iff.2 ⟨mem_range.2 (Nat.lt_succ_self j),
      (mem_powerset.1 (mem_filter.1 hS).1).trans (Finset.range_mono (Nat.le_succ j))⟩
  have htermS : ∀ S ∈ Pj, exactHitTerm P T X j S S =
      (2 : ℝ)⁻¹ ^ k * ∑ s : Fin w,
        Matrix.vecMul (startVec P)
          (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j S) 0 (j + 1)) s ^ 2 := by
    intro S hS
    have hSsubL : insert j S ⊆ Finset.range L :=
      (hSsubJ hS).trans (Finset.range_mono hj)
    have hScard : #(insert j S) = k := by
      rw [card_insert_of_notMem (hjNot hS), (mem_filter.1 hS).2]
      omega
    have hsq (t : Fin L → Bool) :
        (∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) *
          (∏ i ∈ toFinSet L (insert j S), if !t i then (1 : ℝ) else 0) =
          ∏ i ∈ toFinSet L (insert j S), if t i = false then (1 : ℝ) else 0 := by
      rw [← Finset.prod_mul_distrib]
      exact prod_congr rfl fun i _ => by cases t i <;> simp
    dsimp only [exactHitTerm]
    simp_rw [hsq]
    rw [symmDiff_self, Finset.bot_eq_empty, bias_empty, mul_one,
      expect_prod_bit_eq_inv_two_pow hT (by rw [card_toFinSet hSsubL, hScard]) false,
      card_toFinSet hSsubL, hScard]
    congr 1
    exact sum_congr rfl fun s _ => (sq _).symm
  rw [sum_congr rfl htermS, ← Finset.mul_sum]
  have hinj : ∀ S₁ ∈ Pj, ∀ S₂ ∈ Pj, insert j S₁ = insert j S₂ → S₁ = S₂ := fun S₁ h1 S₂ h2 h => by
    have he := congrArg (fun A => Finset.erase A j) h
    simpa [erase_insert (hjNot h1), erase_insert (hjNot h2)] using he
  have hsub : Pj.image (fun S => insert j S) ⊆ (Finset.range (j + 1)).powerset := fun A hA => by
    rcases mem_image.1 hA with ⟨S, hS, rfl⟩
    exact mem_powerset.2 (hSsubJ hS)
  have hsumc : ∑ S ∈ Pj, ∑ s : Fin w,
      Matrix.vecMul (startVec P)
        (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j S) 0 (j + 1)) s ^ 2 ≤ 1 := by
    calc _ = ∑ A ∈ Pj.image (fun S => insert j S), ∑ s : Fin w,
            Matrix.vecMul (startVec P)
              (choiceProd (stepMat₀ P) (stepMat₁ P) A 0 (j + 1)) s ^ 2 :=
          (Finset.sum_image (s := Pj) (g := fun S => insert j S)
            (f := fun A => ∑ s : Fin w,
              Matrix.vecMul (startVec P)
                (choiceProd (stepMat₀ P) (stepMat₁ P) A 0 (j + 1)) s ^ 2) hinj).symm
      _ ≤ ∑ A ∈ (Finset.range (j + 1)).powerset, ∑ s : Fin w,
            Matrix.vecMul (startVec P)
              (choiceProd (stepMat₀ P) (stepMat₁ P) A 0 (j + 1)) s ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
      _ = 1 := sum_choiceProd_sq_eq_one P (j + 1) hj
  exact (mul_le_mul_of_nonneg_left hsumc (by positivity)).trans_eq (mul_one _)

private theorem exactHit_offDiag_le {L w k j : ℕ} (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) {T X : PMF (Fin L → Bool)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hX : IsSmallBias δ X) :
    ∑ S ∈ (Finset.range j).powerset.filter fun S => #S = k - 1,
      ∑ S' ∈ ((Finset.range j).powerset.filter fun S => #S = k - 1).erase S,
        exactHitTerm P T X j S S' ≤
      w * (L + 1 : ℝ) ^ (2 * k) * δ := by
  let Pj := (Finset.range j).powerset.filter fun S => #S = k - 1
  have hSsubJ {S : Finset ℕ} (hS : S ∈ Pj) : insert j S ⊆ Finset.range (j + 1) :=
    Finset.insert_subset_iff.2 ⟨mem_range.2 (Nat.lt_succ_self j),
      (mem_powerset.1 (mem_filter.1 hS).1).trans (Finset.range_mono (Nat.le_succ j))⟩
  have hterm_le : ∀ S ∈ Pj, ∀ S' ∈ Pj.erase S, |exactHitTerm P T X j S S'| ≤ w * δ := by
    intro S hS S' hS'
    have hS'm := mem_of_mem_erase hS'
    have hjNot {A : Finset ℕ} (hA : A ∈ Pj) : j ∉ A := fun hm =>
      Nat.lt_irrefl j (mem_range.1 ((mem_powerset.1 (mem_filter.1 hA).1) hm))
    have hne_ins : insert j S ≠ insert j S' := fun h => by
      have he := congrArg (fun A => Finset.erase A j) h
      rw [erase_insert (hjNot hS), erase_insert (hjNot hS'm)] at he
      exact (ne_of_mem_erase hS').symm he
    have hne_sym : (symmDiff (toFinSet L (insert j S)) (toFinSet L (insert j S'))).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h0
      rw [symmDiff_eq_empty] at h0
      exact hne_ins (toFinSet_injOn L ((hSsubJ hS).trans (Finset.range_mono hj))
        ((hSsubJ hS'm).trans (Finset.range_mono hj)) h0)
    have hT01 := abs_sum_pmf_mul_le_one T
      (fun t => mul_nonneg (prod_bool_ite_abs_le_one (toFinSet L (insert j S)) t).1
        (prod_bool_ite_abs_le_one (toFinSet L (insert j S')) t).1)
      (fun t => (mul_le_mul (prod_bool_ite_abs_le_one (toFinSet L (insert j S)) t).2
        (prod_bool_ite_abs_le_one (toFinSet L (insert j S')) t).2
        (prod_bool_ite_abs_le_one (toFinSet L (insert j S')) t).1 zero_le_one).trans_eq (mul_one 1))
    let vA (A : Finset ℕ) (s : Fin w) : ℝ :=
      Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) (insert j A) 0 (j + 1)) s
    have hcw : |∑ s : Fin w, vA S s * vA S' s| ≤ w := by
      calc _ ≤ ∑ s : Fin w, |vA S s| * |vA S' s| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ _s : Fin w, (1 : ℝ) * 1 := sum_le_sum fun s _ => mul_le_mul
            (choiceProd_vecMul_abs_le_one P hj (hSsubJ hS) s)
            (choiceProd_vecMul_abs_le_one P hj (hSsubJ hS'm) s) (abs_nonneg _) zero_le_one
        _ = w := by simp
    dsimp only [exactHitTerm]
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * δ * w := mul_le_mul (mul_le_mul hT01 (hX _ hne_sym) (abs_nonneg _) zero_le_one)
          hcw (abs_nonneg _) (by positivity)
      _ = w * δ := by ring
  have hcardPj : (#Pj : ℝ) ≤ (L + 1 : ℝ) ^ k := by
    have hsub : Pj ⊆ (Finset.range L).powerset.filter fun S => #S ≤ k := fun S hS =>
      let hm := mem_filter.1 hS
      mem_filter.2 ⟨Finset.powerset_mono.2 (Finset.range_mono hj.le) hm.1,
        by rw [hm.2]; exact Nat.sub_le k 1⟩
    exact_mod_cast (card_le_card hsub).trans (card_powerset_filter_le_succ_pow L k)
  calc ∑ S ∈ Pj, ∑ S' ∈ Pj.erase S, exactHitTerm P T X j S S'
      ≤ ∑ S ∈ Pj, ∑ S' ∈ Pj.erase S, (w * δ) :=
        sum_le_sum fun S hS => sum_le_sum fun S' hS' => (le_abs_self _).trans (hterm_le S hS S' hS')
    _ ≤ ∑ _S ∈ Pj, (#Pj : ℝ) * (w * δ) := sum_le_sum fun S _ => by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) (by positivity)
    _ = (#Pj : ℝ) ^ 2 * (w * δ) := by simp [sq]; ring
    _ ≤ ((L + 1 : ℝ) ^ k) ^ 2 * (w * δ) := by gcongr
    _ = w * (L + 1 : ℝ) ^ (2 * k) * δ := by rw [← pow_mul, mul_comm k 2]; ring

private theorem exactHit_u_sq_sum {L w k j : ℕ} (hk : 1 ≤ k) (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) {T X : PMF (Fin L → Bool)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hT : IsKWiseIndependent k T) (hX : IsSmallBias δ X) :
    ∑ s : Fin w, ∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (Matrix.vecMul (startVec P)
          (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k) s) ^ 2 ≤
      (2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ := by
  let Pj := (Finset.range j).powerset.filter fun S => #S = k - 1
  rw [exactHit_u_sq_expand hj P T X]
  have hsplit : ∑ S ∈ Pj, ∑ S' ∈ Pj, exactHitTerm P T X j S S' =
      (∑ S ∈ Pj, exactHitTerm P T X j S S) +
        ∑ S ∈ Pj, ∑ S' ∈ Pj.erase S, exactHitTerm P T X j S S' := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S hS => (add_sum_erase Pj (exactHitTerm P T X j S) hS).symm
  rw [hsplit]
  exact add_le_add (exactHit_diag_le hk hj P hT) (exactHit_offDiag_le hj P hδ hX)

private theorem exactHit_step_error_le {L w k j : ℕ} (hk : 1 ≤ k) (hj : j < L)
    (P : ReadOnceProgram L (Fin w) Bool) {T X : PMF (Fin L → Bool)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hT : IsKWiseIndependent k T) (hX : IsSmallBias δ X) :
    |∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (startVec P ⬝ᵥ Matrix.mulVec
          (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
            segProd (restrMat P t x) (j + 1) (L - (j + 1)))
          (accVec P))| ≤
      Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ)) := by
  let u (t x : Fin L → Bool) : Fin w → ℝ := Matrix.vecMul (startVec P)
    (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k)
  let v (t x : Fin L → Bool) : Fin w → ℝ :=
    Matrix.mulVec (segProd (restrMat P t x) (j + 1) (L - (j + 1))) (accVec P)
  have hrewrite (t x : Fin L → Bool) :
      startVec P ⬝ᵥ Matrix.mulVec
          (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
            segProd (restrMat P t x) (j + 1) (L - (j + 1))) (accVec P) = u t x ⬝ᵥ v t x := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have huv_sq (t x : Fin L → Bool) : (u t x ⬝ᵥ v t x) ^ 2 ≤ w * ∑ s : Fin w, u t x s ^ 2 := by
    have hv_le (s : Fin w) : |v t x s| ≤ 1 := by
      have hrow := rowL1LeOne_segProd _ (restrMat_rowL1LeOne P t x) (j + 1) (L - (j + 1)) s
      dsimp only [v, Matrix.mulVec, dotProduct]
      calc |∑ s' : Fin w, segProd (restrMat P t x) (j + 1) (L - (j + 1)) s s' * accVec P s'|
          ≤ ∑ s' : Fin w, |segProd (restrMat P t x) (j + 1) (L - (j + 1)) s s'| * |accVec P s'| :=
            (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ s' : Fin w, |segProd (restrMat P t x) (j + 1) (L - (j + 1)) s s'| * 1 :=
            sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
              (by dsimp only [accVec]; cases P.accept s' <;> simp [bitVal]) (abs_nonneg _)
        _ ≤ 1 := by simpa using hrow
    have hvsq : ∑ s : Fin w, v t x s ^ 2 ≤ w := by
      calc ∑ s : Fin w, v t x s ^ 2
          ≤ ∑ _s : Fin w, (1 : ℝ) := sum_le_sum fun s _ => by
            have := abs_le.1 (hv_le s); nlinarith
        _ = w := by simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin w)) (u t x) (v t x)
    calc (u t x ⬝ᵥ v t x) ^ 2
        ≤ (∑ s : Fin w, u t x s ^ 2) * (∑ s : Fin w, v t x s ^ 2) := hcs
      _ ≤ (∑ s : Fin w, u t x s ^ 2) * w :=
          mul_le_mul_of_nonneg_left hvsq (sum_nonneg fun _ _ => sq_nonneg _)
      _ = w * ∑ s : Fin w, u t x s ^ 2 := by ring
  refine Real.le_sqrt_of_sq_le ?_
  simp_rw [hrewrite]
  calc |∑ t, (T t).toReal * ∑ x, (X x).toReal * (u t x ⬝ᵥ v t x)| ^ 2
      ≤ (∑ t, (T t).toReal * ∑ x, (X x).toReal * |u t x ⬝ᵥ v t x|) ^ 2 := by
        gcongr
        exact abs_sum_prod_pmf_le T X fun _ _ => le_rfl
    _ ≤ ∑ t, (T t).toReal * ∑ x, (X x).toReal * |u t x ⬝ᵥ v t x| ^ 2 :=
        expect_prod_pmf_sq_le T X (fun t x => |u t x ⬝ᵥ v t x|)
    _ ≤ ∑ t, (T t).toReal * ∑ x, (X x).toReal * (w * ∑ s : Fin w, u t x s ^ 2) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (by simpa [sq_abs] using huv_sq t x) ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
    _ = w * ∑ s : Fin w, ∑ t, (T t).toReal * ∑ x, (X x).toReal * u t x s ^ 2 := by
        have hrew (t : Fin L → Bool) :
            (T t).toReal * ∑ x, (X x).toReal * (w * ∑ s : Fin w, u t x s ^ 2) =
              ∑ s : Fin w, ∑ x, w * ((T t).toReal * ((X x).toReal * u t x s ^ 2)) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
        simp_rw [hrew]
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ) :=
        mul_le_mul_of_nonneg_left (exactHit_u_sq_sum hk hj P hδ hT hX) (by positivity)

private theorem roundError_le {L w k : ℕ} (hk : 1 ≤ k) (P : ReadOnceProgram L (Fin w) Bool)
    {T X : PMF (Fin L → Bool)} {δ : ℝ} (hδ : 0 ≤ δ) (hT : IsKWiseIndependent k T)
    (hX : IsSmallBias δ X) :
    |(∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t i && u i) + x i)))) -
      (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u))| ≤
      w * (L + 1 : ℝ) ^ k * δ +
        L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ)) := by
  let A (t x : Fin L → Bool) : ℝ := startVec P ⬝ᵥ Matrix.mulVec
    (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L - segProd (stepMat₀ P) 0 L)
    (accVec P)
  let B (j : ℕ) (t x : Fin L → Bool) : ℝ := startVec P ⬝ᵥ Matrix.mulVec
    (exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
      segProd (restrMat P t x) (j + 1) (L - (j + 1))) (accVec P)
  have hdiff (t x : Fin L → Bool) :
      (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t i && u i) + x i))) -
        (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) = A t x + ∑ j ∈ Finset.range L, B j t x := by
    rw [expect_restr_eval_eq, expect_eval_eq_stepMat₀, ← dotProduct_sub, ← Matrix.sub_mulVec]
    have htr := truncProd_eq (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) hk L
    have hsub : segProd (restrMat P t x) 0 L - segProd (stepMat₀ P) 0 L =
        (lowPart (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) k L -
          segProd (stepMat₀ P) 0 L) +
        ∑ j ∈ Finset.range L,
          exactHit (stepMat₀ P) (fun i => restrShift t x i • stepMat₁ P i) j k *
            segProd (restrMat P t x) (j + 1) (L - (j + 1)) := by
      rw [show (fun i => stepMat₀ P i + restrShift t x i • stepMat₁ P i) = restrMat P t x from
        funext fun _ => rfl] at htr
      rw [htr]; abel
    rw [hsub, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  have hconst : (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) =
      ∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) := by
    simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  have hsplit : (∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal *
        (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t i && u i) + x i)))) -
      (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) =
      (∑ t : Fin L → Bool, (T t).toReal * ∑ x : Fin L → Bool, (X x).toReal * A t x) +
      ∑ j ∈ Finset.range L, ∑ t : Fin L → Bool, (T t).toReal *
        ∑ x : Fin L → Bool, (X x).toReal * B j t x := by
    conv_lhs => rw [hconst]
    simp_rw [← sum_sub_distrib, ← mul_sub, ← sum_sub_distrib, ← mul_sub, hdiff,
      mul_add, sum_add_distrib, mul_add, sum_add_distrib]
    congr 1
    have hinner (t : Fin L → Bool) :
        (T t).toReal * ∑ x, (X x).toReal * ∑ j ∈ Finset.range L, B j t x =
          ∑ j ∈ Finset.range L, (T t).toReal * ∑ x, (X x).toReal * B j t x := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add (lowPart_error_le hk P hδ hX) ?_)
  calc |∑ j ∈ Finset.range L, ∑ t, (T t).toReal * ∑ x, (X x).toReal * B j t x|
      ≤ ∑ j ∈ Finset.range L, |∑ t, (T t).toReal * ∑ x, (X x).toReal * B j t x| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range L, Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ)) :=
        sum_le_sum fun j hj => exactHit_step_error_le hk (mem_range.1 hj) P hδ hT hX
    _ = L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ)) := by simp

end SingleRound

/-! ### 5. Multi-round Forbes–Kelley generator and order-invariant theorem -/

section MultiRound

open Cslib.BitString Finset Probability
open scoped BigOperators

/-- Single Forbes–Kelley restriction step: coordinatewise `(t ∧ u) ⊕ x`. -/
@[expose] def fkStep {L : ℕ} (t x u : Fin L → Bool) : Fin L → Bool :=
  fun i => (t i && u i) + x i

/-- Iterated `t`-round Forbes–Kelley restriction composition applied to base string `g0`. -/
@[expose] def fkCompose {L : ℕ} :
    ∀ t : ℕ, (Fin t → Fin L → Bool) → (Fin t → Fin L → Bool) → (Fin L → Bool) → (Fin L → Bool)
  | 0, _, _, g0 => g0
  | r + 1, T, X, g0 => fkStep (T (Fin.last r)) (X (Fin.last r))
      (fkCompose r (Fin.init T) (Fin.init X) g0)

/-- Multi-round Forbes–Kelley distribution obtained by applying `t` independent restriction
rounds `(T_r ∧ ·) ⊕ X_r` to a base distribution `G0`. -/
noncomputable def fkDist {L : ℕ} :
    ∀ t : ℕ, (Fin t → PMF (Fin L → Bool)) → (Fin t → PMF (Fin L → Bool)) →
      PMF (Fin L → Bool) → PMF (Fin L → Bool)
  | 0, _, _, G0 => G0
  | r + 1, T, X, G0 =>
      (T (Fin.last r)).bind fun tr =>
        (X (Fin.last r)).bind fun xr =>
          (fkDist r (Fin.init T) (Fin.init X) G0).map (fkStep tr xr)

@[simp] theorem fkDist_zero {L : ℕ} (T X : Fin 0 → PMF (Fin L → Bool))
    (G0 : PMF (Fin L → Bool)) : fkDist 0 T X G0 = G0 := by rfl

theorem fkDist_succ {L r : ℕ} (T X : Fin (r + 1) → PMF (Fin L → Bool))
    (G0 : PMF (Fin L → Bool)) :
    fkDist (r + 1) T X G0 =
      (T (Fin.last r)).bind fun tr =>
        (X (Fin.last r)).bind fun xr =>
          (fkDist r (Fin.init T) (Fin.init X) G0).map (fkStep tr xr) := by rfl

private theorem fkCompose_eq_piecewise {L : ℕ} (t : ℕ) (T X : Fin t → Fin L → Bool) :
    ∃ (maskShift fixedVal : Fin L → Bool),
      ∀ g0 : Fin L → Bool,
        fkCompose t T X g0 =
          ((Finset.univ : Finset (Fin L)).filter fun i => ∀ r, T r i = true).piecewise
            (fun i => g0 i + maskShift i) fixedVal := by
  induction t with
  | zero =>
    refine ⟨fun _ => false, fun _ => false, fun g0 => ?_⟩
    ext i
    simp [fkCompose, Finset.piecewise, Bool.add_eq_xor]
  | succ r ih =>
    obtain ⟨m0, f0, hm⟩ := ih (Fin.init T) (Fin.init X)
    refine ⟨fun i => m0 i + X (Fin.last r) i, fkStep (T (Fin.last r)) (X (Fin.last r)) f0,
      fun g0 => ?_⟩
    ext i
    rw [fkCompose, hm g0]
    simp only [Finset.piecewise, mem_filter, mem_univ, true_and, fkStep]
    by_cases hall : ∀ s : Fin (r + 1), T s i = true
    · have htr : T (Fin.last r) i = true := hall (Fin.last r)
      have hinit : ∀ s : Fin r, Fin.init T s i = true := fun s => hall s.castSucc
      simp [hall, hinit, add_assoc]
    · simp only [hall, ↓reduceIte]
      by_cases htr : T (Fin.last r) i = true
      · have hinit : ¬ ∀ s : Fin r, Fin.init T s i = true := fun h => by
          apply hall
          intro s
          refine Fin.lastCases htr (fun j => ?_) s
          simpa [Fin.init] using h j
        simp [htr, hinit]
      · have htrf : T (Fin.last r) i = false := Bool.eq_false_iff.2 htr
        simp [htrf]

private noncomputable def piPMF {α : Type*} :
    ∀ t : ℕ, (Fin t → PMF α) → PMF (Fin t → α)
  | 0, _ => PMF.pure finZeroElim
  | r + 1, μ => (piPMF r (Fin.init μ)).bind fun x =>
      (μ (Fin.last r)).map fun y => Fin.snoc x y

private theorem fkDist_eq_piPMF {L : ℕ} (t : ℕ) (T X : Fin t → PMF (Fin L → Bool))
    (G0 : PMF (Fin L → Bool)) :
    fkDist t T X G0 =
      (piPMF t T).bind fun ts =>
        (piPMF t X).bind fun xs =>
          G0.map (fkCompose t ts xs) := by
  induction t generalizing G0 with
  | zero =>
    rw [fkDist, piPMF, piPMF, PMF.pure_bind, PMF.pure_bind]
    exact (PMF.map_id G0).symm
  | succ r ih =>
    rw [fkDist, ih (Fin.init T) (Fin.init X) G0]
    simp only [piPMF, pmf_norm]
    pmf_swap
    simp [fkCompose, Fin.init_snoc, Fin.snoc_last]

private theorem mem_lowDegree_eval_piecewise_shift {L w k : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {J : Finset (Fin L)} (hJk : #J < k) (maskShift fixedVal : Fin L → Bool) :
    (fun g0 : Fin L → Bool =>
      bitVal ℝ (P.eval (J.piecewise (fun i => g0 i + maskShift i) fixedVal))) ∈
      lowDegree ℝ (Fin L) k := by
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
  intro S hSk
  let f : (Fin L → Bool) → ℝ := fun g0 =>
    bitVal ℝ (P.eval (J.piecewise g0 fixedVal))
  have htrans : (fun g0 : Fin L → Bool =>
      bitVal ℝ (P.eval (J.piecewise (fun i => g0 i + maskShift i) fixedVal))) =
      fun g0 => f (g0 + maskShift) := rfl
  have hf_eq : fourierCoeff f S =
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin L) => U ∩ J = S),
        fourierCoeff (fun x => bitVal ℝ (P.eval x)) U * chi ℝ (U \ J) fixedVal :=
    fourierCoeff_piecewise (fun x => bitVal ℝ (P.eval x)) J fixedVal S
  rw [htrans, fourierCoeff_comp_add, hf_eq]
  have hEmpty : (Finset.univ.filter fun U : Finset (Fin L) => U ∩ J = S) = ∅ := by
    rw [filter_eq_empty_iff]
    intro U _ hUJ
    have hSJ : S ⊆ J := by
      rw [← hUJ]
      exact inter_subset_right
    have := card_le_card hSJ
    omega
  simp [hEmpty]

private noncomputable def goodMask {L t : ℕ} (T : Fin t → Fin L → Bool) : Finset (Fin L) :=
  (Finset.univ : Finset (Fin L)).filter fun i => ∀ r, T r i = true

private theorem expect_piPMF_prod_true {L k : ℕ} (S : Finset (Fin L)) (hS : #S = k) :
    ∀ t : ℕ, ∀ T : Fin t → PMF (Fin L → Bool), (∀ r, IsKWiseIndependent k (T r)) →
      ∑ ts : Fin t → Fin L → Bool, ((piPMF t T) ts).toReal *
          ∏ i ∈ S, ∏ r : Fin t, (if ts r i = true then (1 : ℝ) else 0) =
        ((2 : ℝ)⁻¹ ^ k) ^ t
  | 0, T, _ => by
      have h0 : piPMF 0 T = PMF.pure default := by
        rw [piPMF]
        exact congrArg PMF.pure (Subsingleton.elim _ _)
      rw [h0, Fintype.sum_eq_single (default : Fin 0 → Fin L → Bool)]
      · simp [PMF.pure_apply]
      · intro ts hts
        exact absurd (Subsingleton.elim ts default) hts
  | r + 1, T, hT => by
    rw [piPMF, Probability.PMF.sum_bind_mul]
    have hinner (ts : Fin r → Fin L → Bool) :
        ∑ xs : Fin (r + 1) → Fin L → Bool,
            (((T (Fin.last r)).map (Fin.snoc (α := fun _ => Fin L → Bool) ts)) xs).toReal *
            ∏ i ∈ S, ∏ q : Fin (r + 1), (if xs q i = true then (1 : ℝ) else 0) =
          (∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) * (2 : ℝ)⁻¹ ^ k := by
      rw [Probability.PMF.sum_map_mul]
      have hfact (tr : Fin L → Bool) :
          ∏ i ∈ S, ∏ q : Fin (r + 1),
              (if Fin.snoc (α := fun _ => Fin L → Bool) ts tr q i = true then (1 : ℝ) else 0) =
            (∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) *
              (∏ i ∈ S, if tr i = true then (1 : ℝ) else 0) := by
        rw [← Finset.prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [hfact]
      calc ∑ tr : Fin L → Bool, ((T (Fin.last r)) tr).toReal *
            ((∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) *
              ∏ i ∈ S, if tr i = true then (1 : ℝ) else 0)
          = (∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) *
              ∑ tr : Fin L → Bool, ((T (Fin.last r)) tr).toReal *
                ∏ i ∈ S, if tr i = true then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            exact sum_congr rfl fun tr _ => by ring
        _ = _ := by
            rw [expect_prod_bit_eq_inv_two_pow (hT (Fin.last r)) hS.le true, hS]
    calc ∑ ts : Fin r → Fin L → Bool, ((piPMF r (Fin.init T)) ts).toReal *
          ∑ xs : Fin (r + 1) → Fin L → Bool,
            (((T (Fin.last r)).map (Fin.snoc ts)) xs).toReal *
              ∏ i ∈ S, ∏ q : Fin (r + 1), (if xs q i = true then (1 : ℝ) else 0)
        = ∑ ts : Fin r → Fin L → Bool, ((piPMF r (Fin.init T)) ts).toReal *
            ((∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) * (2 : ℝ)⁻¹ ^ k) :=
          sum_congr rfl fun ts _ => congrArg _ (hinner ts)
      _ = (∑ ts : Fin r → Fin L → Bool, ((piPMF r (Fin.init T)) ts).toReal *
            ∏ i ∈ S, ∏ q : Fin r, (if ts q i = true then (1 : ℝ) else 0)) * (2 : ℝ)⁻¹ ^ k := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
      _ = ((2 : ℝ)⁻¹ ^ k) ^ (r + 1) := by
          rw [expect_piPMF_prod_true S hS r (Fin.init T) (fun q => hT q.castSucc), pow_succ]

private theorem prob_badMask_le {L k t : ℕ} (ht : 2 * (L + 1) ≤ 2 ^ t)
    (T : Fin t → PMF (Fin L → Bool)) (hT : ∀ r, IsKWiseIndependent k (T r)) :
    ∑ ts : Fin t → Fin L → Bool,
        ((piPMF t T) ts).toReal * (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) ≤
      (2 : ℝ)⁻¹ ^ k := by
  let termFn : (Fin t → Fin L → Bool) → Finset (Fin L) → ℝ := fun ts S =>
    ∏ i ∈ S, ∏ r : Fin t, (if ts r i = true then (1 : ℝ) else 0)
  let ind : (Fin t → Fin L → Bool) → ℝ := fun ts =>
    ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k, termFn ts S
  have hpoint (ts : Fin t → Fin L → Bool) :
      (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) ≤ ind ts := by
    by_cases hk : k ≤ #(goodMask ts)
    · rw [ite_eq_left hk]
      obtain ⟨S, hSG, hScard⟩ := exists_subset_card_eq hk
      have hSmem : S ∈ (Finset.univ : Finset (Fin L)).powersetCard k :=
        mem_powersetCard.2 ⟨subset_univ _, hScard⟩
      have hterm1 : termFn ts S = 1 := by
        refine prod_eq_one fun i hi => prod_eq_one fun r _ => ?_
        have hiG := (mem_filter.1 (hSG hi)).2 r
        simp [hiG]
      calc (1 : ℝ) = termFn ts S := hterm1.symm
        _ ≤ ind ts := by
            dsimp only [ind]
            exact Finset.single_le_sum (f := termFn ts) (fun _ _ => by
              dsimp only [termFn]
              exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by split_ifs <;> norm_num)
              hSmem
    · rw [ite_eq_right hk]
      dsimp only [ind, termFn]
      exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => by
        split_ifs <;> norm_num
  have hcardS : (#((Finset.univ : Finset (Fin L)).powersetCard k) : ℝ) ≤ (L + 1 : ℝ) ^ k := by
    let emb : Finset (Fin L) ↪ Finset ℕ :=
      ⟨fun S => S.map Fin.valEmbedding, fun S₁ S₂ h => by
        ext i
        have hm := Finset.ext_iff.1 h i.val
        simpa only [Finset.mem_map, Fin.valEmbedding_apply, Fin.val_inj, exists_eq_right] using hm⟩
    have hsub : ((Finset.univ : Finset (Fin L)).powersetCard k).map emb ⊆
        (Finset.range L).powerset.filter fun A => #A ≤ k := by
      intro A hA
      rcases mem_map.1 hA with ⟨S, hS, rfl⟩
      refine mem_filter.2 ⟨mem_powerset.2 fun n hn => ?_, ?_⟩
      · rcases mem_map.1 hn with ⟨i, _, rfl⟩
        exact mem_range.2 i.isLt
      · change #(S.map Fin.valEmbedding) ≤ k
        rw [Finset.card_map]
        exact (mem_powersetCard.1 hS).2.le
    calc (#((Finset.univ : Finset (Fin L)).powersetCard k) : ℝ)
        = (#(((Finset.univ : Finset (Fin L)).powersetCard k).map emb) : ℝ) := by
          rw [Finset.card_map]
      _ ≤ (#((Finset.range L).powerset.filter fun A => #A ≤ k) : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ (L + 1 : ℝ) ^ k := by
          exact_mod_cast card_powerset_filter_le_succ_pow L k
  have hpow_le : (L + 1 : ℝ) * ((2 : ℝ)⁻¹ ^ t) ≤ (2 : ℝ)⁻¹ := by
    have hpow2 : (2 * ((L : ℝ) + 1)) ≤ (2 : ℝ) ^ t := by exact_mod_cast ht
    have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [inv_pow, mul_inv_le_iff₀ h2t]
    calc (L + 1 : ℝ) = (2 : ℝ)⁻¹ * (2 * ((L : ℝ) + 1)) := by ring
      _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_left hpow2 (by positivity)
  calc ∑ ts : Fin t → Fin L → Bool,
        ((piPMF t T) ts).toReal * (if k ≤ #(goodMask ts) then (1 : ℝ) else 0)
      ≤ ∑ ts : Fin t → Fin L → Bool, ((piPMF t T) ts).toReal * ind ts :=
        sum_le_sum fun ts _ => mul_le_mul_of_nonneg_left (hpoint ts) ENNReal.toReal_nonneg
    _ = ∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard k,
          ∑ ts : Fin t → Fin L → Bool, ((piPMF t T) ts).toReal * termFn ts S := by
        simp_rw [ind, Finset.mul_sum]
        exact Finset.sum_comm
    _ = (#((Finset.univ : Finset (Fin L)).powersetCard k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ t := by
        rw [sum_congr rfl fun S hS => expect_piPMF_prod_true S (mem_powersetCard.1 hS).2 t T hT]
        simp
    _ ≤ (L + 1 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ t :=
        mul_le_mul_of_nonneg_right hcardS (by positivity)
    _ = ((L + 1 : ℝ) * ((2 : ℝ)⁻¹ ^ t)) ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k t]
    _ ≤ (2 : ℝ)⁻¹ ^ k := pow_le_pow_left₀ (by positivity) hpow_le k

private theorem fkDist_uniform_fools {L w k : ℕ} (hk : 1 ≤ k)
    (t : ℕ) (T X : Fin t → PMF (Fin L → Bool)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ r, IsKWiseIndependent k (T r)) (hX : ∀ r, IsSmallBias δ (X r))
    (P : ReadOnceProgram L (Fin w) Bool) :
    Fools (fkDist t T X (PMF.uniformOfFintype (Fin L → Bool)))
      (t * (w * (L + 1 : ℝ) ^ k * δ +
        L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))))
      (fun x => bitVal ℝ (P.eval x)) := by
  let err : ℝ := w * (L + 1 : ℝ) ^ k * δ +
    L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))
  induction t generalizing P with
  | zero =>
    simpa [fkDist, err] using fools_uniformOfFintype (fun x => bitVal ℝ (P.eval x))
  | succ r ih =>
    let Dr := fkDist r (Fin.init T) (Fin.init X) (PMF.uniformOfFintype (Fin L → Bool))
    have hsplit : ∑ y : Fin L → Bool,
          ((fkDist (r + 1) T X (PMF.uniformOfFintype (Fin L → Bool))) y).toReal *
            bitVal ℝ (P.eval y) -
          𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u) =
        (∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
          ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
            (∑ y : Fin L → Bool, (Dr y).toReal *
              bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval y) -
              𝔼 u : Fin L → Bool,
                bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval u))) +
        (∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
          ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
            (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t' i && u i) + x' i))) -
          𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) := by
      have hexp : ∑ y : Fin L → Bool,
            ((fkDist (r + 1) T X (PMF.uniformOfFintype (Fin L → Bool))) y).toReal *
              bitVal ℝ (P.eval y) =
          ∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
            ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
              ∑ y : Fin L → Bool, (Dr y).toReal *
                bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval y) := by
        rw [fkDist, Probability.PMF.sum_bind_mul]
        refine sum_congr rfl fun t' _ => congrArg _ ?_
        rw [Probability.PMF.sum_bind_mul]
        refine sum_congr rfl fun x' _ => congrArg _ ?_
        rw [Probability.PMF.sum_map_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [ReadOnceProgram.eval_mask]
        rfl
      have hmask_unif (t' x' : Fin L → Bool) :
          𝔼 u : Fin L → Bool, bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval u) =
            𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t' i && u i) + x' i)) := rfl
      rw [hexp]
      simp_rw [hmask_unif]
      calc (∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
            ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
              ∑ y : Fin L → Bool, (Dr y).toReal *
                bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval y)) -
          𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)
          = ((∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
                ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
                  ∑ y : Fin L → Bool, (Dr y).toReal *
                    bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval y)) -
              (∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
                ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
                  𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t' i && u i) + x' i)))) +
            ((∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
                ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
                  𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t' i && u i) + x' i))) -
              𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) := by ring
        _ = _ := by
            simp_rw [← Finset.sum_sub_distrib]
            simp_rw [← mul_sub]
            simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    have hfirst : |∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
          ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
            (∑ y : Fin L → Bool, (Dr y).toReal *
              bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval y) -
              𝔼 u : Fin L → Bool,
                bitVal ℝ ((P.mask (fun i u => (t' i && u) + x' i)).eval u))| ≤
        r * err := by
      calc _ ≤ ∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
              ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal * (r * err) :=
            abs_sum_prod_pmf_le (T (Fin.last r)) (X (Fin.last r)) fun t' x' =>
              ih (Fin.init T) (Fin.init X) (fun q => hT q.castSucc) (fun q => hX q.castSucc)
                (P.mask fun i u => (t' i && u) + x' i)
        _ = r * err := by
            simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    have hsecond : |∑ t' : Fin L → Bool, ((T (Fin.last r)) t').toReal *
          ∑ x' : Fin L → Bool, ((X (Fin.last r)) x').toReal *
            (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (t' i && u i) + x' i))) -
          𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)| ≤ err :=
      roundError_le hk P hδ (hT (Fin.last r)) (hX (Fin.last r))
    rw [Fools, hsplit]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (r : ℝ) * err + err := add_le_add hfirst hsecond
      _ = ((r + 1 : ℕ) : ℝ) * err := by push_cast; ring

private theorem fkDist_fools_eval {L w k t : ℕ} (hk : 1 ≤ k) (ht : 2 * (L + 1) ≤ 2 ^ t)
    (T X : Fin t → PMF (Fin L → Bool)) (G0 : PMF (Fin L → Bool))
    {δ : ℝ} (hδ : 0 ≤ δ) (hT : ∀ r, IsKWiseIndependent k (T r)) (hX : ∀ r, IsSmallBias δ (X r))
    (hG0 : IsKWiseIndependent k G0) (P : ReadOnceProgram L (Fin w) Bool) :
    Fools (fkDist t T X G0)
      (t * (w * (L + 1 : ℝ) ^ k * δ +
          L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))) +
        (2 : ℝ)⁻¹ ^ k)
      (fun x => bitVal ℝ (P.eval x)) := by
  have hunif := fkDist_uniform_fools hk t T X hδ hT hX P
  have hcomp :
      |∑ y : Fin L → Bool, ((fkDist t T X G0) y).toReal * bitVal ℝ (P.eval y) -
        ∑ y : Fin L → Bool,
          ((fkDist t T X (PMF.uniformOfFintype (Fin L → Bool))) y).toReal *
            bitVal ℝ (P.eval y)| ≤ (2 : ℝ)⁻¹ ^ k := by
    rw [fkDist_eq_piPMF t T X G0, fkDist_eq_piPMF t T X (PMF.uniformOfFintype (Fin L → Bool))]
    simp_rw [Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul, sum_uniformOfFintype_mul]
    have hsub :
        (∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
          ∑ g0, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0))) -
        (∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
          𝔼 g0, bitVal ℝ (P.eval (fkCompose t ts xs g0))) =
        ∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
          (∑ g0, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) -
            𝔼 g0, bitVal ℝ (P.eval (fkCompose t ts xs g0))) := by
      simp_rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub]
    have hinner_zero (ts : Fin t → Fin L → Bool) (hgood : #(goodMask ts) < k)
        (xs : Fin t → Fin L → Bool) :
        ∑ g0 : Fin L → Bool, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) -
          𝔼 g0 : Fin L → Bool, bitVal ℝ (P.eval (fkCompose t ts xs g0)) = 0 := by
      obtain ⟨mS, fV, hpw⟩ := fkCompose_eq_piecewise t ts xs
      have hcomp_apply (g0 : Fin L → Bool) :
          bitVal ℝ (P.eval (fkCompose t ts xs g0)) =
            bitVal ℝ (P.eval ((goodMask ts).piecewise (fun i => g0 i + mS i) fV)) := by
        rw [hpw g0]; rfl
      simp_rw [hcomp_apply]
      rw [hG0.sum_mul_eq_expect_of_mem_lowDegree
        (mem_lowDegree_eval_piecewise_shift P hgood mS fV), sub_self]
    have hbound (ts : Fin t → Fin L → Bool) (xs : Fin t → Fin L → Bool) :
        |∑ g0 : Fin L → Bool, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) -
          𝔼 g0 : Fin L → Bool, bitVal ℝ (P.eval (fkCompose t ts xs g0))| ≤
          if k ≤ #(goodMask ts) then 1 else 0 := by
      by_cases hbad : k ≤ #(goodMask ts)
      · rw [ite_eq_left hbad]
        have h1 : 0 ≤ ∑ g0 : Fin L → Bool,
            (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) :=
          sum_nonneg fun g0 _ => mul_nonneg ENNReal.toReal_nonneg (by
            cases P.eval (fkCompose t ts xs g0) <;> simp [bitVal])
        have h1' : ∑ g0 : Fin L → Bool,
            (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) ≤ 1 := by
          calc _ ≤ ∑ g0 : Fin L → Bool, (G0 g0).toReal * 1 :=
                sum_le_sum fun g0 _ => mul_le_mul_of_nonneg_left (by
                  cases P.eval (fkCompose t ts xs g0) <;> simp [bitVal]) ENNReal.toReal_nonneg
            _ = 1 := by simp [Probability.PMF.sum_toReal]
        have h2 : 0 ≤ 𝔼 g0 : Fin L → Bool, bitVal ℝ (P.eval (fkCompose t ts xs g0)) :=
          expect_nonneg fun g0 _ => by cases P.eval (fkCompose t ts xs g0) <;> simp [bitVal]
        have h2' : 𝔼 g0 : Fin L → Bool, bitVal ℝ (P.eval (fkCompose t ts xs g0)) ≤ 1 := by
          calc 𝔼 g0 : Fin L → Bool, bitVal ℝ (P.eval (fkCompose t ts xs g0))
              ≤ 𝔼 _g0 : Fin L → Bool, (1 : ℝ) :=
                expect_le_expect fun g0 _ => by
                  cases P.eval (fkCompose t ts xs g0) <;> simp [bitVal]
            _ = 1 := expect_const univ_nonempty _
        rw [abs_le]
        constructor <;> linarith
      · rw [ite_eq_right hbad, hinner_zero ts (Nat.lt_of_not_le hbad) xs, abs_zero]
    calc |∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
          (∑ g0, (G0 g0).toReal * bitVal ℝ (P.eval (fkCompose t ts xs g0)) -
            𝔼 g0, bitVal ℝ (P.eval (fkCompose t ts xs g0)))|
        ≤ ∑ ts, ((piPMF t T) ts).toReal * ∑ xs, ((piPMF t X) xs).toReal *
            (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) :=
          abs_sum_prod_pmf_le (piPMF t T) (piPMF t X) hbound
      _ = ∑ ts, ((piPMF t T) ts).toReal * (if k ≤ #(goodMask ts) then (1 : ℝ) else 0) := by
          simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
      _ ≤ (2 : ℝ)⁻¹ ^ k := prob_badMask_le ht T hT
  rw [Fools]
  have htri : |∑ y, ((fkDist t T X G0) y).toReal * bitVal ℝ (P.eval y) -
      𝔼 u, bitVal ℝ (P.eval u)| ≤
      |∑ y, ((fkDist t T X G0) y).toReal * bitVal ℝ (P.eval y) -
        ∑ y, ((fkDist t T X (PMF.uniformOfFintype (Fin L → Bool))) y).toReal *
          bitVal ℝ (P.eval y)| +
      |∑ y, ((fkDist t T X (PMF.uniformOfFintype (Fin L → Bool))) y).toReal *
          bitVal ℝ (P.eval y) - 𝔼 u, bitVal ℝ (P.eval u)| :=
    abs_sub_le _ _ _
  exact htri.trans (by rw [add_comm _ ((2 : ℝ)⁻¹ ^ k)]; exact add_le_add hcomp hunif)

/-- Concrete `k`-wise independent bit-string generator backed by `polynomialHash` over a finite
field `F` with additive bit-string encoding `bits : F ≃+ BitString b` (`0 < b`): unpacks `k`
field coefficients from `BitString (k * b)`, evaluates the degree-`< k` polynomial at the
binary-encoded coordinate `i : Fin L` (mapped via `bits.symm`), and projects to bit `0`. -/
@[expose] def polyKWiseGen {F : Type*} [Field F] {b : ℕ} (hb : 0 < b)
    (bits : F ≃+ BitString b) (k L : ℕ) (s : BitString (k * b)) : BitString L :=
  fun i =>
    bits (polynomialHash
      (fun j : Fin k => bits.symm fun r : Fin b =>
        s ⟨j.val * b + r.val, by nlinarith [j.isLt, r.isLt]⟩)
      (bits.symm fun r : Fin b => i.val.testBit r.val)) ⟨0, hb⟩

private def blockSeedEquiv (k b : ℕ) : BitString (k * b) ≃ (Fin k → BitString b) where
  toFun s j r := s ⟨j.val * b + r.val, by nlinarith [j.isLt, r.isLt]⟩
  invFun p idx :=
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
      subst hb0
      exact Nat.not_lt_zero idx.val (by simpa using idx.isLt)
    have hj : idx.val / b < k := by
      have hk : idx.val < b * k := Nat.mul_comm k b ▸ idx.isLt
      exact Nat.div_lt_of_lt_mul hk
    p ⟨idx.val / b, hj⟩ ⟨idx.val % b, Nat.mod_lt _ hb⟩
  left_inv s := by
    funext idx
    have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
      subst hb0
      exact Nat.not_lt_zero idx.val (by simpa using idx.isLt)
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    have hdm : b * (idx.val / b) + idx.val % b = idx.val := Nat.div_add_mod idx.val b
    nlinarith
  right_inv p := by
    funext j r
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have hdiv : (j.val * b + r.val) / b = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    have hmod : (j.val * b + r.val) % b = r.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    dsimp only
    simp [hdiv, hmod]

/-- `polyKWiseGen` produces a `k`-wise independent distribution on `BitString L` whenever
`L ≤ 2 ^ b`. -/
theorem isKWiseIndependent_polyKWiseGen {F : Type*} [Field F] {b : ℕ}
    (hb : 0 < b) (bits : F ≃+ BitString b) (k : ℕ) {L : ℕ} (hL : L ≤ 2 ^ b) :
    IsKWiseIndependent k ((PMF.uniformOfFintype _).map (polyKWiseGen hb bits k L)) := by
  let : Fintype F := Fintype.ofEquiv (BitString b) bits.toEquiv.symm
  classical
  have hpoly : IsKWiseIndependentHash k (polynomialHash : (Fin k → F) → F → F) :=
    isKWiseIndependentHash_polynomialHash k
  let eSeed : BitString (k * b) ≃ (Fin k → F) :=
    (blockSeedEquiv k b).trans (Equiv.piCongrRight fun _ => bits.toEquiv.symm)
  have hseed := hpoly.comp_seedEquiv eSeed
  have hemb : Function.Injective
      (fun i : Fin L => bits.symm fun r : Fin b => i.val.testBit r.val) := by
    intro i₁ i₂ h
    have hbits : (fun r : Fin b => i₁.val.testBit r.val) =
        (fun r : Fin b => i₂.val.testBit r.val) := bits.symm.injective h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < b
    · exact congrFun hbits ⟨r, hr⟩
    · have h1 : i₁.val < 2 ^ r := lt_of_lt_of_le (lt_of_lt_of_le i₁.isLt hL)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : i₂.val < 2 ^ r := lt_of_lt_of_le (lt_of_lt_of_le i₂.isLt hL)
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hkey := hseed.comp hemb
  let proj : F →+ Bool :=
    (Pi.evalAddMonoidHom (fun _ : Fin b => Bool) ⟨0, hb⟩).comp bits.toAddMonoidHom
  have hproj_surj : Function.Surjective proj := by
    intro y
    refine ⟨bits.symm (fun _ => y), ?_⟩
    simp [proj]
  exact (hkey.comp_surjective_addMonoidHom proj hproj_surj).isKWiseIndependent_map

private def snocInitEquiv {α : Type*} (r : ℕ) : (Fin (r + 1) → α) ≃ (Fin r → α) × α where
  toFun f := (Fin.init f, f (Fin.last r))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := by ext <;> simp

private theorem piPMF_eq_uniformOfFintype_map {α β : Type*} [Fintype α] [Nonempty α]
    (t : ℕ) (g : α → β) :
    (PMF.uniformOfFintype (Fin t → α)).map (fun s r => g (s r)) =
      piPMF t (fun _ => (PMF.uniformOfFintype α).map g) := by
  induction t with
  | zero =>
    rw [piPMF]
    ext y
    have hy : y = finZeroElim := Subsingleton.elim _ _
    subst hy
    rw [PMF.pure_apply, ite_eq_left rfl, PMF.map_apply]
    have hx0 : ∃ x₀ : Fin 0 → α, True := ⟨fun i => i.elim0, trivial⟩
    obtain ⟨x₀, -⟩ := hx0
    rw [tsum_eq_single x₀]
    · have hfun : finZeroElim = (fun r : Fin 0 => g (x₀ r)) := Subsingleton.elim _ _
      simp [hfun, Probability.PMF.uniformOfFintype_apply]
    · intro x hx
      exact absurd (Subsingleton.elim x x₀) hx
  | succ r ih =>
    have hinit : Fin.init (fun _ : Fin (r + 1) => (PMF.uniformOfFintype α).map g) =
        fun _ => (PMF.uniformOfFintype α).map g := rfl
    rw [piPMF, hinit, ← ih]
    have h1 : (PMF.uniformOfFintype (Fin (r + 1) → α)).map (fun s q => g (s q)) =
        (PMF.uniformOfFintype ((Fin r → α) × α)).map
          (fun p q => g (Fin.snoc (α := fun _ => α) p.1 p.2 q)) := by
      rw [← Probability.PMF.uniformOfFintype_map_equiv (snocInitEquiv r).symm, PMF.map_comp]
      rfl
    have h2 : (PMF.uniformOfFintype ((Fin r → α) × α)).map
          (fun p q => g (Fin.snoc (α := fun _ => α) p.1 p.2 q)) =
        (PMF.uniformOfFintype (Fin r → α)).bind fun x =>
          (PMF.uniformOfFintype α).map fun y q => g (Fin.snoc (α := fun _ => α) x y q) :=
      (Probability.PMF.uniformOfFintype_bind_map
        (fun (x : Fin r → α) (y : α) => fun q => g (Fin.snoc (α := fun _ => α) x y q))).symm
    rw [h1, h2, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ts => ?_)
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]
    refine congrArg (fun k => PMF.map k (PMF.uniformOfFintype α)) ?_
    funext y
    ext q
    induction q using Fin.lastCases with
    | last => simp [Fin.snoc_last]
    | cast j => simp [Fin.snoc_castSucc]

private theorem IsKWiseIndependent.map_perm {L k : ℕ} {T : PMF (Fin L → Bool)}
    (hT : IsKWiseIndependent k T) (π : Equiv.Perm (Fin L)) :
    IsKWiseIndependent k (T.map (fun x i => x (π i))) := fun S hSne hSk => by
  rw [bias_map_perm]
  exact hT _ hSne.map (by rwa [Finset.card_map])

private theorem map_fkDist_perm {L t : ℕ} (π : Equiv.Perm (Fin L))
    (T X : Fin t → PMF (Fin L → Bool)) (G0 : PMF (Fin L → Bool)) :
    (fkDist t T X G0).map (fun y i => y (π i)) =
      fkDist t (fun r => (T r).map (fun x i => x (π i)))
        (fun r => (X r).map (fun x i => x (π i))) (G0.map (fun x i => x (π i))) := by
  induction t generalizing G0 with
  | zero => rfl
  | succ r ih =>
    simp only [fkDist, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun tr =>
      congrArg (PMF.bind _) (funext fun xr => ?_))
    have hinitT : (Fin.init fun q => (T q).map (fun x i => x (π i))) =
        fun q => (Fin.init T q).map (fun x i => x (π i)) := rfl
    have hinitX : (Fin.init fun q => (X q).map (fun x i => x (π i))) =
        fun q => (Fin.init X q).map (fun x i => x (π i)) := rfl
    rw [PMF.map_comp, hinitT, hinitX, ← ih (Fin.init T) (Fin.init X) G0]
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp]
    refine congrArg (fun k => PMF.map k _) (funext fun y => ?_)
    rfl

private noncomputable def toFinWidth {L w : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ w) (P : ReadOnceProgram L State Bool) :
    ReadOnceProgram L (Fin w) Bool :=
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let toF : State → Fin w := fun s => Fin.castLE hState (e s)
  let ofF : Fin w → State := fun k =>
    if hk : k.val < Fintype.card State then e.symm ⟨k.val, hk⟩ else P.start
  { start := toF P.start
    step := fun i k b => toF (P.step i (ofF k) b)
    accept := fun k => P.accept (ofF k) }

private theorem fin_foldl_semiconj {α β : Type*} (toβ : α → β)
    (n : ℕ) (f : β → Fin n → β) (g : α → Fin n → α) (a : α)
    (h : ∀ x i, f (toβ x) i = toβ (g x i)) :
    Fin.foldl n f (toβ a) = toβ (Fin.foldl n g a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [Fin.foldl_succ]
    rw [h]
    exact ih (fun b i => f b i.succ) (fun x i => g x i.succ) (g a 0) (fun x i => h x i.succ)

private theorem eval_toFinWidth {L w : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ w) (P : ReadOnceProgram L State Bool) (x : Fin L → Bool) :
    (toFinWidth hState P).eval x = P.eval x := by
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let toF : State → Fin w := fun s => Fin.castLE hState (e s)
  let ofF : Fin w → State := fun k =>
    if hk : k.val < Fintype.card State then e.symm ⟨k.val, hk⟩ else P.start
  have hleft (s : State) : ofF (toF s) = s := by
    simp [toF, ofF, Fin.is_lt]
  have hfin : (toFinWidth hState P).finalState x = toF (P.finalState x) := by
    rw [ReadOnceProgram.finalState, ReadOnceProgram.finalState]
    exact fin_foldl_semiconj toF L _ _ P.start fun s i => by
      change toF (P.step i (ofF (toF s)) (x i)) = _
      rw [hleft s]
  rw [ReadOnceProgram.eval, hfin]
  change P.accept (ofF (toF (P.finalState x))) = P.accept (P.finalState x)
  rw [hleft]

/-- **Forbes–Kelley distribution-level order-invariant fooling theorem** (cf. [ForbesKelley2018]):
for `k ≥ 1`, `2 * (L + 1) ≤ 2 ^ t`, `t` independent `k`-wise independent mask
distributions `T`, `t` independent `δ`-biased shift distributions `X` (`0 ≤ δ`), and a `k`-wise
independent base distribution `G0`, `fkDist t T X G0` fools every width-`≤ w` read-once branching
program `P` under every coordinate permutation `π` within
`t * (w * (L + 1) ^ k * δ + L * √(w * (2⁻¹ ^ k + w * (L + 1) ^ (2 * k) * δ))) + 2⁻¹ ^ k`. -/
theorem fkDist_fools_evalPerm {L w k t : ℕ} (hk : 1 ≤ k) (ht : 2 * (L + 1) ≤ 2 ^ t)
    (T X : Fin t → PMF (Fin L → Bool)) (G0 : PMF (Fin L → Bool))
    {δ : ℝ} (hδ : 0 ≤ δ) (hT : ∀ r, IsKWiseIndependent k (T r))
    (hX : ∀ r, IsSmallBias δ (X r)) (hG0 : IsKWiseIndependent k G0)
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ w)
    (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)) :
    Fools (fkDist t T X G0)
      (t * (w * (L + 1 : ℝ) ^ k * δ +
          L * Real.sqrt (w * ((2 : ℝ)⁻¹ ^ k + w * (L + 1 : ℝ) ^ (2 * k) * δ))) +
        (2 : ℝ)⁻¹ ^ k)
      (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let Q : ReadOnceProgram L (Fin w) Bool := toFinWidth hState P
  have hQeval (x : Fin L → Bool) : Q.eval x = P.eval x := eval_toFinWidth hState P x
  let Tπ : Fin t → PMF (Fin L → Bool) := fun r => (T r).map (fun x i => x (π i))
  let Xπ : Fin t → PMF (Fin L → Bool) := fun r => (X r).map (fun x i => x (π i))
  let G0π : PMF (Fin L → Bool) := G0.map (fun x i => x (π i))
  have hfoolsQ := fkDist_fools_eval hk ht Tπ Xπ G0π hδ
    (fun r => IsKWiseIndependent.map_perm (hT r) π)
    (fun r => IsSmallBias.map_perm (hX r) π)
    (IsKWiseIndependent.map_perm hG0 π) Q
  rw [Fools] at hfoolsQ ⊢
  have hlhs : ∑ x : Fin L → Bool, ((fkDist t T X G0) x).toReal * bitVal ℝ (P.evalPerm π x) =
      ∑ y : Fin L → Bool, ((fkDist t Tπ Xπ G0π) y).toReal * bitVal ℝ (Q.eval y) := by
    rw [← map_fkDist_perm π T X G0, Probability.PMF.sum_map_mul]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    rw [hQeval, ReadOnceProgram.evalPerm]
  have havg : 𝔼 x : Fin L → Bool, bitVal ℝ (P.evalPerm π x) =
      𝔼 y : Fin L → Bool, bitVal ℝ (Q.eval y) := by
    rw [← Fintype.expect_equiv (Equiv.arrowCongr π.symm (Equiv.refl Bool))
      (fun x => bitVal ℝ (P.evalPerm π x)) (fun y => bitVal ℝ (Q.eval y))]
    intro x
    rw [ReadOnceProgram.evalPerm, hQeval]
    rfl
  rw [hlhs, havg]
  exact hfoolsQ

/-- Number of restriction rounds `t = ⌈log₂(2(L + 1))⌉` in the Forbes–Kelley construction. -/
@[expose] def fkRounds (L : ℕ) : ℕ :=
  Nat.clog 2 (2 * (L + 1))

/-- Binary field degree `b = max 1 ⌈log₂(max 2 L)⌉` used for `k`-wise independent coordinate
sampling in `fkGen`. -/
@[expose] def fkFieldDeg (L : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (max 2 L))

/-- Half-independence parameter `r` (`k = 2 * r`) for the Forbes–Kelley construction. -/
@[expose] def fkHalfIndep (L w invEps : ℕ) : ℕ :=
  Nat.clog 2 (4 * fkRounds L * (L + 1) * (w + 1) * max 1 invEps) + 1

/-- Binary field degree `m` used for the `Powering.powering` small-bias shift generator in
`fkGen`. -/
@[expose] def fkBiasDeg (L w invEps : ℕ) : ℕ :=
  (2 * (2 * fkHalfIndep L w invEps) + 3) * Nat.clog 2 (L + 1) +
    2 * Nat.clog 2 (4 * fkRounds L * (w + 1) * max 1 invEps) + 2

/-- Seed length parameter of the Forbes–Kelley generator `fkGen` for length `L`, width `w`, and
inverse-error parameter `invEps`. -/
@[expose] def fkSeedLen (L w invEps : ℕ) : ℕ :=
  2 * fkHalfIndep L w invEps * fkFieldDeg L +
    fkRounds L * (2 * fkHalfIndep L w invEps * fkFieldDeg L + 2 * fkBiasDeg L w invEps)

private theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  refine Nat.clog_le_iff_le_pow (by decide) |>.2 ?_
  calc a * b ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
        Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := (pow_add 2 _ _).symm

private theorem clog_two_mul_add_one_le (L : ℕ) : Nat.clog 2 (2 * (L + 1)) ≤ L + 2 := by
  refine Nat.clog_le_iff_le_pow (by decide) |>.2 ?_
  induction L with
  | zero => norm_num
  | succ L ih =>
    have hpow : 1 ≤ 2 ^ (L + 2) := Nat.one_le_pow _ _ (by decide)
    calc 2 * (L + 1 + 1) = 2 * (L + 1) + 2 := by ring
      _ ≤ 2 ^ (L + 2) + 2 := Nat.add_le_add_right ih 2
      _ ≤ 2 ^ (L + 2) + 2 ^ (L + 2) := by omega
      _ = 2 ^ (L + 1 + 2) := by rw [pow_succ]; ring

/-- Polylogarithmic upper bound `O(log(L + w + 1/ε) · log² L)` on `fkSeedLen`. -/
theorem fkSeedLen_le (L w invEps : ℕ) :
    fkSeedLen L w invEps ≤
      128 * Nat.clog 2 (L + w + invEps + 4) * (Nat.clog 2 (L + 2) + 1) ^ 2 := by
  dsimp only [fkSeedLen, fkRounds, fkFieldDeg, fkHalfIndep, fkBiasDeg]
  set E := max 1 invEps
  set t := Nat.clog 2 (2 * (L + 1))
  set b := max 1 (Nat.clog 2 (max 2 L))
  set r := Nat.clog 2 (4 * t * (L + 1) * (w + 1) * E) + 1
  set k := 2 * r
  set m := (2 * k + 3) * Nat.clog 2 (L + 1) + 2 * Nat.clog 2 (4 * t * (w + 1) * E) + 2
  set Λ := Nat.clog 2 (L + w + invEps + 4)
  set A := Nat.clog 2 (L + 2) + 1
  have hΛ2 : 2 ≤ Λ := by
    have h4 : 4 ≤ L + w + invEps + 4 := by omega
    calc 2 = Nat.clog 2 4 := by decide
      _ ≤ Λ := Nat.clog_mono_right 2 h4
  have hA1 : 1 ≤ A := by omega
  have htA : t ≤ A := by
    have hc2 : Nat.clog 2 2 = 1 := by decide
    calc t ≤ Nat.clog 2 (2 * (L + 2)) := Nat.clog_mono_right 2 (by omega)
      _ ≤ Nat.clog 2 2 + Nat.clog 2 (L + 2) := clog_mul_le 2 (L + 2)
      _ = A := by simp [A, hc2, add_comm]
  have hbA : b ≤ A := by
    have hclog : Nat.clog 2 (max 2 L) ≤ Nat.clog 2 (L + 2) :=
      Nat.clog_mono_right 2 (max_le (by omega) (by omega))
    exact max_le hA1 (hclog.trans (Nat.le_succ _))
  have hclogS : ∀ x, x ≤ L + w + invEps + 4 → Nat.clog 2 x ≤ Λ := fun x hx =>
    Nat.clog_mono_right 2 hx
  have hct : Nat.clog 2 t ≤ Λ := hclogS t (le_trans (clog_two_mul_add_one_le L) (by omega))
  have hcL : Nat.clog 2 (L + 1) ≤ Λ := hclogS (L + 1) (by omega)
  have hcw : Nat.clog 2 (w + 1) ≤ Λ := hclogS (w + 1) (by omega)
  have hcE : Nat.clog 2 E ≤ Λ := hclogS E (by omega)
  have hc_prod : Nat.clog 2 (4 * t * (L + 1) * (w + 1) * E) ≤ 5 * Λ := by
    calc Nat.clog 2 (4 * t * (L + 1) * (w + 1) * E)
        ≤ Nat.clog 2 (4 * t * (L + 1) * (w + 1)) + Nat.clog 2 E := clog_mul_le _ _
      _ ≤ Nat.clog 2 (4 * t * (L + 1)) + Nat.clog 2 (w + 1) + Nat.clog 2 E := by
          gcongr; exact clog_mul_le _ _
      _ ≤ Nat.clog 2 (4 * t) + Nat.clog 2 (L + 1) + Nat.clog 2 (w + 1) + Nat.clog 2 E := by
          gcongr; exact clog_mul_le _ _
      _ ≤ Nat.clog 2 4 + Nat.clog 2 t + Nat.clog 2 (L + 1) + Nat.clog 2 (w + 1) +
            Nat.clog 2 E := by gcongr; exact clog_mul_le 4 t
      _ ≤ Λ + Λ + Λ + Λ + Λ := by
          have hc4 : Nat.clog 2 4 = 2 := by decide
          omega
      _ = 5 * Λ := by ring
  have hk_le : k ≤ 11 * Λ := by omega
  have hcLA : Nat.clog 2 (L + 1) ≤ A :=
    (Nat.clog_mono_right 2 (by omega : L + 1 ≤ L + 2)).trans (Nat.le_succ _)
  have hm_le : m ≤ 24 * Λ * A + 11 * Λ := by
    have h1 : (2 * k + 3) * Nat.clog 2 (L + 1) ≤ (22 * Λ + 3) * A :=
      Nat.mul_le_mul (by omega) hcLA
    have h2 : 22 * Λ + 3 ≤ 24 * Λ := by omega
    have h3 : (22 * Λ + 3) * A ≤ (24 * Λ) * A := Nat.mul_le_mul_right A h2
    have h13 : (2 * k + 3) * Nat.clog 2 (L + 1) ≤ 24 * Λ * A := h1.trans h3
    have h4 : 2 * Nat.clog 2 (4 * t * (L + 1) * (w + 1) * E) + 2 ≤ 11 * Λ := by omega
    have h4' : 2 * Nat.clog 2 (4 * t * (w + 1) * E) + 2 ≤ 11 * Λ := by
      have hm1 : 4 * t * (w + 1) * E ≤ 4 * t * (L + 1) * (w + 1) * E := by
        have h1L : 1 ≤ L + 1 := Nat.succ_pos L
        calc 4 * t * (w + 1) * E = (4 * t) * (1 * (w + 1)) * E := by ring
          _ ≤ (4 * t) * ((L + 1) * (w + 1)) * E := by gcongr
          _ = 4 * t * (L + 1) * (w + 1) * E := by ring
      have hc := Nat.clog_mono_right 2 hm1
      omega
    calc m = (2 * k + 3) * Nat.clog 2 (L + 1) +
          (2 * Nat.clog 2 (4 * t * (w + 1) * E) + 2) := by
            dsimp only [m]; ring
      _ ≤ 24 * Λ * A + 11 * Λ := Nat.add_le_add h13 h4'
  have hkb : k * b ≤ 11 * Λ * A := Nat.mul_le_mul hk_le hbA
  have hstep : k * b + 2 * m ≤ 81 * Λ * A := by nlinarith
  have hprod : t * (k * b + 2 * m) ≤ A * (81 * Λ * A) := Nat.mul_le_mul htA hstep
  nlinarith

private theorem fk_error_sqrt_le {L w t k E : ℕ} {δ : ℝ}
    (ht1 : 1 ≤ t) (hE1 : 1 ≤ E) (hδ0 : 0 ≤ δ)
    (h2k_inv : (2 : ℝ)⁻¹ ^ k ≤
      1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2))
    (hδ_le : δ ≤ ((L : ℝ) + 1) /
      (4 * ((L : ℝ) + 1) ^ (2 * k + 3) * (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2)) :
    (L : ℝ) * Real.sqrt ((w : ℝ) * ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ)) ≤
      1 / (4 * (t : ℝ) * (E : ℝ)) := by
  have hER : (0 : ℝ) < (E : ℝ) := by cast_linarith
  have htR : (0 : ℝ) < (t : ℝ) := by cast_linarith
  have h2k_mul : (w : ℝ) * (2 : ℝ)⁻¹ ^ k ≤
      1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2) := by
    have hwsq : (w : ℝ) ≤ ((w : ℝ) + 1) ^ 2 := by cast_nlinarith
    calc (w : ℝ) * (2 : ℝ)⁻¹ ^ k
        ≤ ((w : ℝ) + 1) ^ 2 *
            (1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2)) := by gcongr
      _ = 1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2) := by
          have : (w : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hoff_mul : (w : ℝ) * ((w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ) ≤
      1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2) := by
    have hw_le : (w : ℝ) ≤ (w : ℝ) + 1 := by linarith
    calc (w : ℝ) * ((w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ)
        ≤ ((w : ℝ) + 1) * (((w : ℝ) + 1) * ((L : ℝ) + 1) ^ (2 * k) *
            (((L : ℝ) + 1) / (4 * ((L : ℝ) + 1) ^ (2 * k + 3) *
              (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2))) := by gcongr
      _ = (((w : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * k + 1)) /
            (4 * (((L : ℝ) + 1) ^ (2 * k + 1) * ((L : ℝ) + 1) ^ 2) *
              (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2) := by
          rw [← pow_add, show 2 * k + 1 + 2 = 2 * k + 3 by ring, pow_succ]; ring
      _ = 1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2) := by
          have h1 : (L : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (w : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hinside : (w : ℝ) * ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ) ≤
      (1 / (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ))) ^ 2 := by
    have hD : (0 : ℝ) < (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2 := by positivity
    calc (w : ℝ) * ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ)
        = (w : ℝ) * (2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ) := by ring
      _ ≤ 1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2) +
            1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2) := add_le_add h2k_mul hoff_mul
      _ = 1 / (2 * (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ^ 2) := by
          have : (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) ≠ 0 := by positivity
          field_simp; ring
      _ ≤ (1 / (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ))) ^ 2 := by
          rw [div_pow, one_pow]; gcongr; nlinarith
  have hsqrt : Real.sqrt ((w : ℝ) * ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ)) ≤
      1 / (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ)) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hinside⟩
  calc (L : ℝ) * Real.sqrt ((w : ℝ) * ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ))
      ≤ ((L : ℝ) + 1) * (1 / (4 * (t : ℝ) * ((L : ℝ) + 1) * (E : ℝ))) := by gcongr; linarith
    _ = 1 / (4 * (t : ℝ) * (E : ℝ)) := by
        have : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp

private theorem fk_error_bound (L w t r m E : ℕ) (ht1 : 1 ≤ t) (hE1 : 1 ≤ E)
    (h2r_nat : 2 * (4 * t * (L + 1) * (w + 1) * E) ≤ 2 ^ r)
    (h2m_nat : 4 * (L + 1) ^ (2 * (2 * r) + 3) * (4 * t * (w + 1) * E) ^ 2 ≤ 2 ^ m) :
    let k := 2 * r
    let δ : ℝ := ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
    (t : ℝ) * ((w : ℝ) * ((L : ℝ) + 1) ^ k * δ +
        (L : ℝ) * Real.sqrt ((w : ℝ) *
          ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ))) +
      (2 : ℝ)⁻¹ ^ k ≤ 1 / (E : ℝ) := by
  intro k δ
  dsimp only [k, δ]
  have hER : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE1
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have h2r : 2 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ)) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast h2r_nat
  have h2m : 4 * ((L : ℝ) + 1) ^ (2 * k + 3) * (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ m := by exact_mod_cast h2m_nat
  have h2k_inv : (2 : ℝ)⁻¹ ^ k ≤
      1 / (4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2) := by
    have hk_eq : (2 : ℝ)⁻¹ ^ k = 1 / ((2 : ℝ) ^ r) ^ 2 := by
      dsimp only [k]; rw [inv_pow, one_div, mul_comm 2 r, pow_mul]
    rw [hk_eq]
    gcongr
    calc 4 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2
        = (2 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ))) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ r) ^ 2 := by gcongr
  have hδ_le : δ ≤ ((L : ℝ) + 1) /
      (4 * ((L : ℝ) + 1) ^ (2 * k + 3) * (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2) := by
    have hLm1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
      exact_mod_cast (show L - 1 ≤ L + 1 by omega)
    calc δ ≤ ((L : ℝ) + 1) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hLm1 (by positivity)
      _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_left h2m (by positivity)
  have hlow_err : (w : ℝ) * ((L : ℝ) + 1) ^ k * δ ≤ 1 / (4 * (t : ℝ) * (E : ℝ)) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 L
    have hpow_le : ((L : ℝ) + 1) ^ (k + 1) ≤ ((L : ℝ) + 1) ^ (2 * k + 3) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hw_le : (w : ℝ) ≤ (w : ℝ) + 1 := by linarith
    have h4twE : (1 : ℝ) ≤ 4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht1) (Nat.succ_pos w)) hE1
    calc (w : ℝ) * ((L : ℝ) + 1) ^ k * δ
        ≤ ((w : ℝ) + 1) * ((L : ℝ) + 1) ^ k *
            (((L : ℝ) + 1) / (4 * ((L : ℝ) + 1) ^ (2 * k + 3) *
              (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2)) := by gcongr
      _ = (((w : ℝ) + 1) * ((L : ℝ) + 1) ^ (k + 1)) /
            (4 * ((L : ℝ) + 1) ^ (2 * k + 3) *
              (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2) := by rw [pow_succ]; ring
      _ ≤ (((w : ℝ) + 1) * ((L : ℝ) + 1) ^ (2 * k + 3)) /
            (4 * ((L : ℝ) + 1) ^ (2 * k + 3) *
              (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) ^ 2) := by gcongr
      _ = 1 / (4 * (4 * (t : ℝ) * ((w : ℝ) + 1) * (E : ℝ)) * (4 * (t : ℝ) * (E : ℝ))) := by
          have h1 : (L : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (w : ℝ) + 1 ≠ 0 := by positivity
          field_simp
      _ ≤ 1 / (4 * 1 * (4 * (t : ℝ) * (E : ℝ))) := by gcongr
      _ ≤ 1 / (4 * (t : ℝ) * (E : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_nonneg htR.le hER.le])
  have hsqrt_err := fk_error_sqrt_le ht1 hE1 (by positivity) h2k_inv hδ_le
  have hround_err : (t : ℝ) * ((w : ℝ) * ((L : ℝ) + 1) ^ k * δ +
      (L : ℝ) * Real.sqrt ((w : ℝ) * ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ))) ≤
      1 / (2 * (E : ℝ)) := by
    have h1 : (w : ℝ) * ((L : ℝ) + 1) ^ k * δ +
        (L : ℝ) * Real.sqrt ((w : ℝ) * ((2 : ℝ)⁻¹ ^ k + (w : ℝ) * ((L : ℝ) + 1) ^ (2 * k) * δ)) ≤
        1 / (2 * (t : ℝ) * (E : ℝ)) := by
      calc _ ≤ 1 / (4 * (t : ℝ) * (E : ℝ)) + 1 / (4 * (t : ℝ) * (E : ℝ)) :=
            add_le_add hlow_err hsqrt_err
        _ = 1 / (2 * (t : ℝ) * (E : ℝ)) := by ring
    calc (t : ℝ) * _ ≤ (t : ℝ) * (1 / (2 * (t : ℝ) * (E : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / (2 * (E : ℝ)) := by have := htR.ne'; field_simp
  have htop_inv : (2 : ℝ)⁻¹ ^ k ≤ 1 / (2 * (E : ℝ)) := by
    have h1 : 1 ≤ 4 * t * (L + 1) * (w + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht1) (Nat.succ_pos L)) (Nat.succ_pos w)
    have hk_ge : 2 * (E : ℝ) ≤ (2 : ℝ) ^ k := by
      calc 2 * (E : ℝ) ≤ 2 * (4 * (t : ℝ) * ((L : ℝ) + 1) * ((w : ℝ) + 1) * (E : ℝ)) := by
            cast_nlinarith [h1]
        _ ≤ (2 : ℝ) ^ r := h2r
        _ ≤ ((2 : ℝ) ^ r) ^ 2 := by cast_nlinarith [Nat.one_le_pow r 2 (by decide)]
        _ = (2 : ℝ) ^ k := by dsimp only [k]; rw [← pow_mul, mul_comm r 2]
    rw [inv_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) hk_ge
  calc _ ≤ 1 / (2 * (E : ℝ)) + 1 / (2 * (E : ℝ)) := add_le_add hround_err htop_inv
    _ = 1 / (E : ℝ) := by ring

private theorem pmf_map_prod₃ {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty B] [Nonempty C] (f : A × (B × C) → D) :
    (PMF.uniformOfFintype (A × (B × C))).map f =
      (PMF.uniformOfFintype B).bind fun b =>
        (PMF.uniformOfFintype C).bind fun c =>
          (PMF.uniformOfFintype A).map fun a => f (a, (b, c)) := by
  rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.prodComm (B × C) A), PMF.map_comp]
  change (PMF.uniformOfFintype ((B × C) × A)).map (fun p => f (p.2, p.1)) = _
  rw [← Probability.PMF.uniformOfFintype_bind_map (fun (bc : B × C) (a : A) => f (a, bc))]
  have hBC : PMF.uniformOfFintype (B × C) =
      (PMF.uniformOfFintype B).bind fun b =>
        (PMF.uniformOfFintype C).map fun c => (b, c) := by
    rw [Probability.PMF.uniformOfFintype_bind_map (Prod.mk : B → C → B × C)]
    exact (PMF.map_id _).symm
  rw [hBC, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [PMF.bind_map]
  rfl

/-- Seeded Forbes–Kelley restriction composition of any base/mask generator `gK` and shift
generator `gX` over `t` rounds, unpacking `sK` base bits followed by `t` round blocks of
`sK + sX` bits. -/
@[expose] def fkGenOf {L t sK sX : ℕ}
    (gK : BitString sK → BitString L) (gX : BitString sX → BitString L)
    (u : BitString (sK + t * (sK + sX))) : BitString L :=
  fkCompose t
    (fun q => gK fun i =>
      u ⟨sK + q.val * (sK + sX) + i.val, by nlinarith [q.isLt, i.isLt]⟩)
    (fun q => gX fun i =>
      u ⟨sK + q.val * (sK + sX) + sK + i.val, by nlinarith [q.isLt, i.isLt]⟩)
    (gK fun i => u ⟨i.val, by omega⟩)

private def fkSeedEquiv (t sK sX : ℕ) :
    BitString (sK + t * (sK + sX)) ≃
      (BitString sK × ((Fin t → BitString sK) × (Fin t → BitString sX))) where
  toFun u :=
    (fun i => u ⟨i.val, by omega⟩,
     (fun q i => u ⟨sK + q.val * (sK + sX) + i.val, by nlinarith [q.isLt, i.isLt]⟩,
      fun q i => u ⟨sK + q.val * (sK + sX) + sK + i.val, by nlinarith [q.isLt, i.isLt]⟩))
  invFun p idx :=
    if h0 : idx.val < sK then p.1 ⟨idx.val, h0⟩
    else
      let d := idx.val - sK
      have hpos : 0 < sK + sX := Nat.pos_of_ne_zero fun hz => by
        have hlt : idx.val < sK := by simpa [hz] using idx.isLt
        exact h0 hlt
      have hq : d / (sK + sX) < t := by
        have hd : d < (sK + sX) * t := by
          have hlt : d < t * (sK + sX) := by dsimp only [d]; omega
          rwa [mul_comm] at hlt
        exact Nat.div_lt_of_lt_mul hd
      let r := d % (sK + sX)
      have hr : r < sK + sX := Nat.mod_lt _ hpos
      if hrK : r < sK then p.2.1 ⟨d / (sK + sX), hq⟩ ⟨r, hrK⟩
      else p.2.2 ⟨d / (sK + sX), hq⟩ ⟨r - sK, by omega⟩
  left_inv u := by
    funext idx
    dsimp only
    split_ifs with h0 hrK
    · rfl
    · have hdm : ((idx.val - sK) / (sK + sX)) * (sK + sX) + (idx.val - sK) % (sK + sX) =
          idx.val - sK := by
        rw [mul_comm]; exact Nat.div_add_mod (idx.val - sK) (sK + sX)
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have hdm : ((idx.val - sK) / (sK + sX)) * (sK + sX) + (idx.val - sK) % (sK + sX) =
          idx.val - sK := by
        rw [mul_comm]; exact Nat.div_add_mod (idx.val - sK) (sK + sX)
      congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨p0, pT, pX⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun q => funext fun i => ?_)
      (funext fun q => funext fun i => ?_))
    · dsimp only
      simp [i.isLt]
    · dsimp only
      have hnot : ¬ sK + q.val * (sK + sX) + i.val < sK := by omega
      have hpos : 0 < sK + sX := by omega
      have hsub : sK + q.val * (sK + sX) + i.val - sK = q.val * (sK + sX) + i.val := by omega
      have hilt : i.val < sK + sX := by omega
      have hdiv : (sK + q.val * (sK + sX) + i.val - sK) / (sK + sX) = q.val := by
        rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hilt, Nat.zero_add]
      have hmod : (sK + q.val * (sK + sX) + i.val - sK) % (sK + sX) = i.val := by
        rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hilt]
      simp [hnot, hdiv, hmod, i.isLt]
    · dsimp only
      have hnot : ¬ sK + q.val * (sK + sX) + sK + i.val < sK := by omega
      have hpos : 0 < sK + sX := by omega
      have hsub : sK + q.val * (sK + sX) + sK + i.val - sK =
          q.val * (sK + sX) + (sK + i.val) := by omega
      have hilt : sK + i.val < sK + sX := by omega
      have hdiv : (sK + q.val * (sK + sX) + sK + i.val - sK) / (sK + sX) = q.val := by
        rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hilt, Nat.zero_add]
      have hmod : (sK + q.val * (sK + sX) + sK + i.val - sK) % (sK + sX) = sK + i.val := by
        rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hilt]
      have hnotK : ¬ sK + i.val < sK := by omega
      simp [hnot, hdiv, hmod, hnotK]

/-- Pushing the uniform seed distribution through `fkGenOf gK gX` yields `fkDist` with i.i.d.
mask/base pushforwards of `gK` and shift pushforwards of `gX`. -/
theorem map_fkGenOf_eq_fkDist {L t sK sX : ℕ}
    (gK : BitString sK → BitString L) (gX : BitString sX → BitString L) :
    (PMF.uniformOfFintype (BitString (sK + t * (sK + sX)))).map (fkGenOf (t := t) gK gX) =
      fkDist t
        (fun _ => (PMF.uniformOfFintype (BitString sK)).map gK)
        (fun _ => (PMF.uniformOfFintype (BitString sX)).map gX)
        ((PMF.uniformOfFintype (BitString sK)).map gK) := by
  have hcomp : fkGenOf (t := t) gK gX =
      (fun p : BitString sK × ((Fin t → BitString sK) × (Fin t → BitString sX)) =>
        fkCompose t (fun q => gK (p.2.1 q)) (fun q => gX (p.2.2 q)) (gK p.1)) ∘
        fkSeedEquiv t sK sX := rfl
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv (fkSeedEquiv t sK sX),
    pmf_map_prod₃, fkDist_eq_piPMF, ← piPMF_eq_uniformOfFintype_map t gK,
    ← piPMF_eq_uniformOfFintype_map t gX, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sT => ?_)
  dsimp only [Function.comp_apply]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun sX => ?_)
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp]
  rfl

private def halfSplitEquiv (m : ℕ) : BitString (2 * m) ≃ BitString m × BitString m where
  toFun s := (fun i => s ⟨i.val, by omega⟩, fun i => s ⟨m + i.val, by omega⟩)
  invFun p idx :=
    if h : idx.val < m then p.1 ⟨idx.val, h⟩
    else p.2 ⟨idx.val - m, by omega⟩
  left_inv s := by
    funext idx
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    ext i
    · dsimp only
      simp [i.isLt]
    · dsimp only
      have hnot : ¬ m + i.val < m := by omega
      simp [hnot]

private theorem isSmallBias_powering_halfSplit {F : Type*} [Field F] {m : ℕ}
    (bits : F ≃+ BitString m) (L : ℕ) :
    IsSmallBias (((L - 1 : ℕ) : ℝ) / 2 ^ m)
      ((PMF.uniformOfFintype (BitString (2 * m))).map fun s =>
        powering bits L
          (bits.symm fun i : Fin m => s ⟨i.val, by omega⟩,
           bits.symm fun i : Fin m => s ⟨m + i.val, by omega⟩)) := by
  let : Fintype F := Fintype.ofEquiv (BitString m) bits.toEquiv.symm
  have hcard : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_congr bits.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let e : BitString (2 * m) ≃ F × F :=
    (halfSplitEquiv m).trans (Equiv.prodCongr bits.toEquiv.symm bits.toEquiv.symm)
  have hmap : (PMF.uniformOfFintype (BitString (2 * m))).map
      (fun s => powering bits L
        (bits.symm fun i : Fin m => s ⟨i.val, by omega⟩,
         bits.symm fun i : Fin m => s ⟨m + i.val, by omega⟩)) =
      (PMF.uniformOfFintype (F × F)).map (powering bits L) := by
    change (PMF.uniformOfFintype (BitString (2 * m))).map (powering bits L ∘ e) = _
    rw [← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv e]
  rw [hmap]
  simpa [hcard] using isSmallBias_powering bits (n := L)

/-- `fkFieldDeg L` is strictly positive for all `L`. -/
theorem fkFieldDeg_pos (L : ℕ) : 0 < fkFieldDeg L :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- **Algebraic Forbes–Kelley generator**: instantiates `fkGenOf` with `polyKWiseGen` over a
finite field `FK` (`bitsK : FK ≃+ BitString (fkFieldDeg L)`) and `Powering.powering` over a
finite field `FX` (`bitsX : FX ≃+ BitString (fkBiasDeg L w invEps)`), mapping
`fkSeedLen L w invEps` uniform seed bits to `BitString L`.

Matching `Powering.powering`, this is the concrete algebraic sample-space construction
parametrized by additive field encodings `bitsK` and `bitsX`; uniform machine-level
polynomial-time computability requires explicit finite-field arithmetic and is not certified
here. -/
@[expose] def fkGen {FK FX : Type*} [Field FK] [Field FX] (L w invEps : ℕ)
    (bitsK : FK ≃+ BitString (fkFieldDeg L))
    (bitsX : FX ≃+ BitString (fkBiasDeg L w invEps)) :
    BitString (fkSeedLen L w invEps) → BitString L :=
  fkGenOf (t := fkRounds L)
    (polyKWiseGen (fkFieldDeg_pos L) bitsK (2 * fkHalfIndep L w invEps) L)
    (fun s => powering bitsX L
      (bitsX.symm fun i => s ⟨i.val, by omega⟩,
       bitsX.symm fun i => s ⟨fkBiasDeg L w invEps + i.val, by omega⟩))

private theorem two_mul_le_two_pow_clog_succ (a : ℕ) : 2 * a ≤ 2 ^ (Nat.clog 2 a + 1) := by
  rw [pow_succ, mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) a)

private theorem pow_mul_clog_bound (a b n m cA cB : ℕ)
    (hcA : a ≤ 2 ^ cA) (hcB : b ≤ 2 ^ cB) (hm : m = n * cA + 2 * cB + 2) :
    4 * a ^ n * b ^ 2 ≤ 2 ^ m := by
  subst hm
  rw [pow_add, pow_add, mul_comm n cA, mul_comm 2 cB, pow_mul, pow_mul]
  have h4 : 2 ^ 2 = 4 := by decide
  rw [h4]
  calc 4 * a ^ n * b ^ 2
      ≤ 4 * (2 ^ cA) ^ n * (2 ^ cB) ^ 2 := by gcongr
    _ = (2 ^ cA) ^ n * (2 ^ cB) ^ 2 * 4 := by ring

/-- **Forbes–Kelley algebraic order-invariant fooling theorem** (cf. [ForbesKelley2018]):
for any additive finite-field encodings `bitsK : FK ≃+ BitString (fkFieldDeg L)`
and `bitsX : FX ≃+ BitString (fkBiasDeg L w invEps)`, the concrete algebraic generator
`fkGen L w invEps bitsK bitsX` (seed length
`fkSeedLen L w invEps = O(log(L + w + invEps) · log² L)`) `(1 / max 1 invEps)`-fools every
width-`≤ w` read-once branching program under every coordinate permutation `π`.

**Scope note:** matching `Powering.powering`, `fkGen` is parametrized by the field encodings
`bitsK` and `bitsX`; uniform machine-level polynomial-time computability (explicit finite-field
arithmetic) is not certified here. -/
theorem fkGen_fools_evalPerm {FK FX : Type*} [Field FK] [Field FX] (L w invEps : ℕ)
    (bitsK : FK ≃+ BitString (fkFieldDeg L))
    (bitsX : FX ≃+ BitString (fkBiasDeg L w invEps))
    {State : Type*} [Fintype State] (hState : Fintype.card State ≤ w)
    (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)) :
    Fools ((PMF.uniformOfFintype _).map (fkGen L w invEps bitsK bitsX))
      (1 / (max 1 invEps : ℝ)) (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let E := max 1 invEps
  let t := fkRounds L
  let b := fkFieldDeg L
  let r := fkHalfIndep L w invEps
  let m := fkBiasDeg L w invEps
  have hr1 : 1 ≤ r := by dsimp only [r, fkHalfIndep]; omega
  have hk1 : 1 ≤ 2 * r := by omega
  have ht1 : 1 ≤ t := Nat.clog_pos (by decide) (by omega)
  have ht_pow : 2 * (L + 1) ≤ 2 ^ t := Nat.le_pow_clog (by decide) _
  have hLb : L ≤ 2 ^ b :=
    (le_max_right 2 L).trans ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  have hE1 : 1 ≤ E := le_max_left _ _
  have h2r_nat : 2 * (4 * t * (L + 1) * (w + 1) * E) ≤ 2 ^ r :=
    two_mul_le_two_pow_clog_succ (4 * t * (L + 1) * (w + 1) * E)
  have h2m_nat : 4 * (L + 1) ^ (2 * (2 * r) + 3) * (4 * t * (w + 1) * E) ^ 2 ≤ 2 ^ m :=
    pow_mul_clog_bound (L + 1) (4 * t * (w + 1) * E) (2 * (2 * r) + 3) m _ _
      (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _) rfl
  change Fools ((PMF.uniformOfFintype (BitString (2 * r * b + t * (2 * r * b + 2 * m)))).map
    (fkGenOf (t := t)
      (polyKWiseGen (fkFieldDeg_pos L) bitsK (2 * r) L)
      (fun s => powering bitsX L
        (bitsX.symm fun i => s ⟨i.val, by omega⟩,
         bitsX.symm fun i => s ⟨m + i.val, by omega⟩))))
    (1 / (max 1 invEps : ℝ)) (fun x => bitVal ℝ (P.evalPerm π x))
  rw [map_fkGenOf_eq_fkDist]
  have hK := isKWiseIndependent_polyKWiseGen (fkFieldDeg_pos L) bitsK (2 * r) hLb
  have hX := isSmallBias_powering_halfSplit bitsX L
  have hfools := fkDist_fools_evalPerm hk1 ht_pow _ _ _ (by positivity)
    (fun _ => hK) (fun _ => hX) hK hState P π
  have herr := fk_error_bound L w t r m E ht1 hE1 h2r_nat h2m_nat
  have hE_cast : ((max 1 invEps : ℕ) : ℝ) = (max 1 invEps : ℝ) := by
    rcases le_total 1 invEps with h | h <;> simp [h]
  rw [← hE_cast]
  exact hfools.mono herr

/-- **Existential Forbes–Kelley order-invariant generator**: for all `L, w` and `ε > 0`,
instantiating `fkGen` over binary fields of degrees `fkFieldDeg L` and
`fkBiasDeg L w (⌈1 / ε⌉ + 1)` yields a map
`g : BitString (fkSeedLen L w (⌈1 / ε⌉ + 1)) → BitString L` that `ε`-fools every width-`≤ w`
read-once branching program under every coordinate permutation `π`.

**Scope note:** this bare existential does not certify uniform machine-level polynomial-time
computability, and taken as a bare existential alone its seed length `O(log(L w / ε) · log² L)`
is larger than the folklore non-explicit counting bound `O(log(L w / ε))`. The substantive formal
statements are the distribution-level `fkDist_fools_evalPerm` and the concrete algebraic
generator `fkGen` (`fkGen_fools_evalPerm`). -/
theorem exists_forbesKelleyPRG (L w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BitString (fkSeedLen L w (Nat.ceil (1 / ε) + 1)) → BitString L,
      ∀ {State : Type*} [Fintype State], Fintype.card State ≤ w →
        ∀ (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)),
          Fools ((PMF.uniformOfFintype (BitString (fkSeedLen L w (Nat.ceil (1 / ε) + 1)))).map g)
            ε (fun x => bitVal ℝ (P.evalPerm π x)) := by
  let invEps := Nat.ceil (1 / ε) + 1
  have hb0 : fkFieldDeg L ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hm0 : fkBiasDeg L w invEps ≠ 0 := by dsimp only [fkBiasDeg]; omega
  obtain ⟨FK, _, _, _, hFK⟩ := exists_field_card_eq_two_pow hb0
  obtain ⟨FX, _, _, _, hFX⟩ := exists_field_card_eq_two_pow hm0
  classical
  obtain ⟨bitsK⟩ := nonempty_addEquiv_bitString hFK
  obtain ⟨bitsX⟩ := nonempty_addEquiv_bitString hFX
  have h1E : 1 / (max 1 invEps : ℝ) ≤ ε := by
    have hE1 : (1 : ℝ) ≤ (max 1 invEps : ℝ) := le_max_left _ _
    have hER : (0 : ℝ) < (max 1 invEps : ℝ) := lt_of_lt_of_le zero_lt_one hE1
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hinv : (Nat.ceil (1 / ε) : ℝ) ≤ (invEps : ℝ) := by
      dsimp only [invEps]
      cast_linarith
    have hle : 1 / ε ≤ (max 1 invEps : ℝ) := (hceil.trans hinv).trans (le_max_right _ _)
    rw [div_le_iff₀ hER]
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ ≤ ε * (max 1 invEps : ℝ) := mul_le_mul_of_nonneg_left hle hε.le
  exact ⟨fkGen L w invEps bitsK bitsX, fun hState P π =>
    (fkGen_fools_evalPerm L w invEps bitsK bitsX hState P π).mono h1E⟩

/-- **Existential Forbes–Kelley order-invariant generator with polylogarithmic seed bound**:
combines `exists_forbesKelleyPRG` with `fkSeedLen_le`.

**Scope note:** this is a non-explicit existential corollary (uniform machine-level
polynomial-time computability is not certified here, and as a bare existential alone the seed
bound `O(log(L + w + 1 / ε) · log² L)` is weaker than the folklore counting bound
`O(log(L w / ε))`). See `fkDist_fools_evalPerm` and `fkGen_fools_evalPerm` for the substantive
distribution-level and algebraic theorems. -/
theorem exists_forbesKelleyPRG_logBound (L w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℕ) (g : BitString s → BitString L),
      s ≤ 128 * Nat.clog 2 (L + w + (Nat.ceil (1 / ε) + 1) + 4) * (Nat.clog 2 (L + 2) + 1) ^ 2 ∧
      ∀ {State : Type*} [Fintype State], Fintype.card State ≤ w →
        ∀ (P : ReadOnceProgram L State Bool) (π : Equiv.Perm (Fin L)),
          Fools ((PMF.uniformOfFintype (BitString s)).map g) ε
            (fun x => bitVal ℝ (P.evalPerm π x)) := by
  obtain ⟨g, hg⟩ := exists_forbesKelleyPRG L w hε
  exact ⟨fkSeedLen L w (Nat.ceil (1 / ε) + 1), g, fkSeedLen_le L w _, hg⟩

end MultiRound

end Cslib.BranchingPrograms
