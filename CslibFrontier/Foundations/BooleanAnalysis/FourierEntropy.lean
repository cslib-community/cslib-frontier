/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.Balanced
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier Entropy and Disjoint Composition on the Boolean Cube

This module defines the binary entropy atom `etaBits`, the Fourier entropy
`fourierEntropy` (in bits) of a real function on the Boolean cube `ι → Bool`,
bridges canonical balancedness (`IsBalanced`), and defines the raw and asymptotic
Fourier Entropy-Influence (FEI) ratios (`feiRatio`, `feiAsympRatio`) for the Friedgut-Kalai
conjecture [FriedgutKalai1996] [ODonnell2014].

It proves the exact entropy and total-influence composition identities for balanced
inner functions:

* Single-coordinate substitution `substCoord g i₀ h` on `{i : ι // i ≠ i₀} ⊕ κ`,
  satisfying `H(g ∘_{i₀} h) = H(g) + I_{i₀}(g) * H(h)` and
  `I(g ∘_{i₀} h) - 1 = (I(g) - 1) + I_{i₀}(g) * (I(h) - 1)`.
* Full disjoint composition `composeAll g h` on `ι × κ`, satisfying
  `H(g ∘ h) = H(g) + I(g) * H(h)` and `I(g ∘ h) = I(g) * I(h)`
  [ODonnellWrightZhou2011] [ODonnellTan2013].
* Iterated disjoint composition `iterCompose g k` on `IterCoord ι k` (representing the
  `(k + 1)`-fold iterate `g^{(k+1)}` on `|ι|^(k+1)` variables), yielding
  `feiRatio (iterCompose g k) = feiAsympRatio g * (1 - (I(g) ^ (k + 1))⁻¹)`.

Conventions match `Cslib.BitString.Fourier` and `Cslib.BitString.Influence`: bits are
read as signs via `signVal false = 1`, `signVal true = -1`, and monotonicity is
coordinatewise with `false < true`.

## Main definitions

* `Cslib.BitString.etaBits`: `x ↦ -x log₂ x` (with `etaBits 0 = 0`), matching
  `Real.negMulLog x / Real.log 2`.
* `Cslib.BitString.fourierEntropy`: `∑ S, etaBits (fourierCoeff f S ^ 2)`.
* `Cslib.BitString.isBalanced_iff_fourierCoeff_empty`: bridges canonical
  `Cslib.BitString.IsBalanced` with `fourierCoeff (fun x => signVal (f x)) ∅ = 0`.
* `Cslib.BitString.feiRatio`: raw FEI ratio `H(f) / I(f)`.
* `Cslib.BitString.feiAsympRatio`: asymptotic composition ratio `H(f) / (I(f) - 1)`.
* `Cslib.BitString.substCoord`: single-coordinate substitution on disjoint variables.
* `Cslib.BitString.composeAll`: full disjoint composition on `ι × κ`.
* `Cslib.BitString.IterCoord`, `Cslib.BitString.iterCompose`: `(k + 1)`-fold disjoint
  iterated composition.

## Main results

* `Cslib.BitString.etaBits_mul`, `Cslib.BitString.etaBits_div_two_pow`,
  `Cslib.BitString.etaBits_prod`: algebraic identities for `etaBits`.
* `Cslib.BitString.fourierEntropy_nonneg_signVal`,
  `Cslib.BitString.fourierEntropy_comp_arrowCongr`,
  `Cslib.BitString.totalInfluence_comp_arrowCongr`: basic properties and relabelling.
* `Cslib.BitString.fourierCoeff_substCoord`, `Cslib.BitString.fourierEntropy_substCoord`,
  `Cslib.BitString.totalInfluence_substCoord`: single-coordinate substitution formulas.
* `Cslib.BitString.fourierCoeff_composeAll`, `Cslib.BitString.fourierEntropy_composeAll`,
  `Cslib.BitString.totalInfluence_composeAll`: O'Donnell-Tan composition formulas.
* `Cslib.BitString.feiRatio_iterCompose`: finite iterated composition ratio formula.

## References

* [E. Friedgut and G. Kalai, *Every monotone graph property has a sharp
  threshold*][FriedgutKalai1996]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [R. O'Donnell, J. Wright, and Y. Zhou, *The Fourier Entropy-Influence Conjecture for
  Certain Classes of Boolean Functions*][ODonnellWrightZhou2011]
* [R. O'Donnell and L.-Y. Tan, *A Composition Theorem for the Fourier Entropy-Influence
  Conjecture*][ODonnellTan2013]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

/-! ### Binary entropy atom `etaBits` -/

/-- The base-2 entropy atom `x ↦ -x log₂ x`, with `etaBits 0 = 0`. -/
@[expose] noncomputable def etaBits (x : ℝ) : ℝ :=
  Real.negMulLog x / Real.log 2

/-- `etaBits` vanishes at `0`. -/
@[simp] theorem etaBits_zero : etaBits 0 = 0 := by
  simp only [etaBits, Real.negMulLog_zero, zero_div]

/-- `etaBits` vanishes at `1`. -/
@[simp] theorem etaBits_one : etaBits 1 = 0 := by
  simp only [etaBits, Real.negMulLog_one, zero_div]

/-- Explicit representation `etaBits x = -(x * Real.logb 2 x)`. -/
theorem etaBits_eq_neg_mul_logb (x : ℝ) : etaBits x = -(x * Real.logb 2 x) := by
  simp only [etaBits, Real.negMulLog, Real.logb, neg_mul, mul_div_assoc, neg_div]

/-- Multiplicative expansion `etaBits (x * y) = y * etaBits x + x * etaBits y`. -/
theorem etaBits_mul (x y : ℝ) : etaBits (x * y) = y * etaBits x + x * etaBits y := by
  simp only [etaBits, Real.negMulLog_mul, add_div, mul_div_assoc]

/-- Nonnegativity of `etaBits` on `[0, 1]`. -/
theorem etaBits_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ etaBits x :=
  div_nonneg (Real.negMulLog_nonneg hx0 hx1) (Real.log_nonneg (by norm_num))

/-- `etaBits` at a reciprocal power of two: `etaBits (1 / 2 ^ m) = m / 2 ^ m`. -/
theorem etaBits_inv_two_pow (m : ℕ) :
    etaBits (((2 : ℝ) ^ m)⁻¹) = (m : ℝ) / (2 : ℝ) ^ m := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp only [etaBits, Real.negMulLog, Real.log_inv, Real.log_pow, neg_mul, mul_neg, neg_neg]
  field_simp [hlog2]

/-- Scaling by a negative power of two:
`etaBits (x / 2 ^ m) = etaBits x / 2 ^ m + m * (x / 2 ^ m)`. -/
theorem etaBits_div_two_pow (m : ℕ) (x : ℝ) :
    etaBits (x / (2 : ℝ) ^ m) = etaBits x / (2 : ℝ) ^ m + (m : ℝ) * (x / (2 : ℝ) ^ m) := by
  rw [div_eq_mul_inv, etaBits_mul, etaBits_inv_two_pow]
  ring

/-- Scaling by a positive power of two:
`etaBits (2 ^ m * x) = 2 ^ m * etaBits x - m * (2 ^ m * x)`. -/
theorem etaBits_two_pow_mul (m : ℕ) (x : ℝ) :
    etaBits ((2 : ℝ) ^ m * x) = (2 : ℝ) ^ m * etaBits x - (m : ℝ) * ((2 : ℝ) ^ m * x) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [etaBits_mul]
  have h2 : etaBits ((2 : ℝ) ^ m) = -(m : ℝ) * (2 : ℝ) ^ m := by
    simp only [etaBits, Real.negMulLog, Real.log_pow]
    field_simp [hlog2]
  rw [h2]
  ring

/-- Product rule for `etaBits` over a finite set. -/
theorem etaBits_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    etaBits (∏ i ∈ s, f i) = ∑ i ∈ s, etaBits (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, etaBits_one, sum_empty]
  | insert a s ha ih =>
    rw [prod_insert ha, etaBits_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
      rw [erase_insert_of_ne hia.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring

/-! ### Fourier entropy, balance, and FEI ratios -/

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Fourier entropy** of a real function `f : (ι → Bool) → ℝ`, measured in bits:
`H(f) = ∑ S, -f̂(S)² log₂(f̂(S)²)`. -/
@[expose] noncomputable def fourierEntropy (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S : Finset ι, etaBits (fourierCoeff f S ^ 2)

/-- A Boolean function is balanced (`Cslib.BitString.IsBalanced`) iff its empty Fourier coefficient
(signed mean) vanishes. -/
theorem isBalanced_iff_fourierCoeff_empty {f : (ι → Bool) → Bool} :
    IsBalanced f ↔ fourierCoeff (fun x => signVal (f x)) ∅ = 0 := by
  rw [← sum_signVal_eq_zero_iff, fourierCoeff_eq_sum]
  simp only [chi_empty, mul_one, div_eq_zero_iff, pow_eq_zero_iff', two_ne_zero, false_and,
    or_false]

/-- The raw Fourier Entropy-Influence ratio `H(f) / I(f)` of a Boolean function. -/
@[expose] noncomputable def feiRatio (f : (ι → Bool) → Bool) : ℝ :=
  fourierEntropy (fun x => signVal (f x)) / totalInfluence (fun x => signVal (f x))

/-- The asymptotic composition FEI ratio `H(f) / (I(f) - 1)` of a Boolean function. -/
@[expose] noncomputable def feiAsympRatio (f : (ι → Bool) → Bool) : ℝ :=
  fourierEntropy (fun x => signVal (f x)) / (totalInfluence (fun x => signVal (f x)) - 1)

/-- The Fourier entropy of a Boolean function read as signs is nonnegative. -/
theorem fourierEntropy_nonneg_signVal (f : (ι → Bool) → Bool) :
    0 ≤ fourierEntropy (fun x => signVal (f x)) :=
  sum_nonneg fun S _ => etaBits_nonneg (sq_nonneg _) (fourierCoeff_sq_signVal_le_one f S)

/-- Relabelling coordinates preserves Fourier entropy. -/
theorem fourierEntropy_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → ℝ) :
    fourierEntropy (fun y : ι → Bool => g fun j => y (e.symm j)) = fourierEntropy g := by
  simp only [fourierEntropy, fourierCoeff_comp_arrowCongr]
  exact Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun S => rfl

/-- Relabelling coordinates preserves total influence. -/
theorem totalInfluence_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → ℝ) :
    totalInfluence (fun y : ι → Bool => g fun j => y (e.symm j)) = totalInfluence g := by
  simp only [totalInfluence, influence_comp_arrowCongr]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Relabelling coordinates preserves balancedness. -/
theorem isBalanced_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {g : (κ → Bool) → Bool} (hg : IsBalanced g) :
    IsBalanced (fun y : ι → Bool => g fun j => y (e.symm j)) := by
  rw [isBalanced_iff_fourierCoeff_empty,
    fourierCoeff_comp_arrowCongr e (fun z => signVal (g z)) ∅, Finset.map_empty]
  exact isBalanced_iff_fourierCoeff_empty.mp hg

omit [Fintype ι] [DecidableEq ι] in
/-- Relabelling coordinates preserves monotonicity. -/
theorem monotone_comp_arrowCongr {κ : Type*} (e : ι ≃ κ) {g : (κ → Bool) → Bool}
    (hg : Monotone g) : Monotone (fun y : ι → Bool => g fun j => y (e.symm j)) :=
  fun _ _ hxy => hg fun j => hxy (e.symm j)

/-- Relabelling coordinates preserves `feiRatio`. -/
theorem feiRatio_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → Bool) :
    feiRatio (fun y : ι → Bool => g fun j => y (e.symm j)) = feiRatio g := by
  rw [feiRatio, feiRatio, fourierEntropy_comp_arrowCongr e (fun z => signVal (g z)),
    totalInfluence_comp_arrowCongr e (fun z => signVal (g z))]

/-- Relabelling coordinates preserves `feiAsympRatio`. -/
theorem feiAsympRatio_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → Bool) :
    feiAsympRatio (fun y : ι → Bool => g fun j => y (e.symm j)) = feiAsympRatio g := by
  rw [feiAsympRatio, feiAsympRatio, fourierEntropy_comp_arrowCongr e (fun z => signVal (g z)),
    totalInfluence_comp_arrowCongr e (fun z => signVal (g z))]

end Basic

/-! ### Single-coordinate substitution `substCoord` -/

section SubstCoord

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Substitute a disjoint Boolean function `h` into coordinate `i₀` of `g`. -/
@[expose] def substCoord (g : (ι → Bool) → Bool) (i₀ : ι) (h : (κ → Bool) → Bool)
    (x : {i : ι // i ≠ i₀} ⊕ κ → Bool) : Bool :=
  g fun i => if hi : i = i₀ then h (fun j => x (Sum.inr j)) else x (Sum.inl ⟨i, hi⟩)

/-- Embed a set of outer coordinates (avoiding `i₀`) into `{i : ι // i ≠ i₀} ⊕ κ`. -/
@[expose] def substInl (i₀ : ι) (S : Finset ι) : Finset ({i : ι // i ≠ i₀} ⊕ κ) :=
  (S.subtype (· ≠ i₀)).map ⟨Sum.inl, Sum.inl_injective⟩

/-- Embed a set of inner coordinates into `{i : ι // i ≠ i₀} ⊕ κ`. -/
@[expose] def substInr (i₀ : ι) (T : Finset κ) : Finset ({i : ι // i ≠ i₀} ⊕ κ) :=
  T.map ⟨Sum.inr, Sum.inr_injective⟩

/-- Combine an outer set avoiding `i₀` and an inner set into a subset of `{i // i ≠ i₀} ⊕ κ`. -/
@[expose] def substCombine (i₀ : ι) (S : Finset ι) (T : Finset κ) :
    Finset ({i : ι // i ≠ i₀} ⊕ κ) :=
  substInl i₀ S ∪ substInr i₀ T

/-- Outer coordinates present in `U ⊆ {i // i ≠ i₀} ⊕ κ` (never contains `i₀`). -/
@[expose] def substLeft (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) : Finset ι :=
  univ.filter fun i => ∃ hi : i ≠ i₀, Sum.inl ⟨i, hi⟩ ∈ U

/-- Inner coordinates present in `U ⊆ {i // i ≠ i₀} ⊕ κ`. -/
@[expose] def substRight (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) : Finset κ :=
  univ.filter fun j => Sum.inr j ∈ U

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Membership of `Sum.inl p` in `substInl i₀ S`. -/
@[simp] theorem mem_substInl_inl (i₀ : ι) (S : Finset ι) (p : {i : ι // i ≠ i₀}) :
    (Sum.inl p : {i : ι // i ≠ i₀} ⊕ κ) ∈ substInl i₀ S ↔ p.val ∈ S := by
  simp only [substInl, mem_map, mem_subtype, Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- `Sum.inr j` never lies in `substInl i₀ S`. -/
@[simp] theorem notMem_substInl_inr (i₀ : ι) (S : Finset ι) (j : κ) :
    (Sum.inr j : {i : ι // i ≠ i₀} ⊕ κ) ∉ substInl i₀ S := by
  simp only [substInl, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
    not_false_eq_true]

omit [Fintype κ] in
/-- `substLeft i₀ U` never contains `i₀`. -/
theorem notMem_substLeft (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) :
    i₀ ∉ substLeft i₀ U := by
  simp only [substLeft, mem_filter, mem_univ, true_and, not_exists]
  exact fun h => (h rfl).elim

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- `substInl` and `substInr` are always disjoint. -/
theorem disjoint_substInl_substInr (i₀ : ι) (S : Finset ι) (T : Finset κ) :
    Disjoint (substInl i₀ S) (substInr i₀ T) := by
  rw [Finset.disjoint_left]
  intro u hL hR
  simp only [substInr, mem_map, Embedding.coeFn_mk] at hR
  obtain ⟨j, _, rfl⟩ := hR
  exact notMem_substInl_inr i₀ S j hL

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Cardinality of `substInl i₀ S` when `i₀ ∉ S`. -/
theorem card_substInl {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S) :
    #(substInl (κ := κ) i₀ S) = #S := by
  rw [substInl, card_map, card_subtype]
  congr 1
  exact filter_eq_self.mpr fun i hi heq => hS (heq ▸ hi)

omit [Fintype ι] [Fintype κ] in
/-- Cardinality of `substCombine i₀ S T` when `i₀ ∉ S`. -/
theorem card_substCombine {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S) (T : Finset κ) :
    #(substCombine i₀ S T) = #S + #T := by
  rw [substCombine, card_union_of_disjoint (disjoint_substInl_substInr i₀ S T),
    card_substInl hS, substInr, card_map]

/-- Equivalence splitting subsets of `{i // i ≠ i₀} ⊕ κ` into `(outer avoiding i₀, inner)`. -/
@[expose] def substFinsetEquiv (i₀ : ι) :
    Finset ({i : ι // i ≠ i₀} ⊕ κ) ≃ {S : Finset ι // i₀ ∉ S} × Finset κ where
  toFun U := (⟨substLeft i₀ U, notMem_substLeft i₀ U⟩, substRight i₀ U)
  invFun := fun ⟨⟨S, _⟩, T⟩ => substCombine i₀ S T
  left_inv U := by
    ext u
    cases u with
    | inl p =>
      simp only [substCombine, substInr, substLeft, mem_union, mem_substInl_inl, mem_filter,
        mem_univ, true_and, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        or_false]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨p.property, h⟩⟩
    | inr j =>
      simp only [substCombine, substInr, substRight, mem_union, notMem_substInl_inr, mem_filter,
        mem_univ, true_and, mem_map, Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right, false_or]
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, T⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i
      simp only [substLeft, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
        mem_substInl_inl, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
        or_false]
      exact ⟨fun ⟨_, h⟩ => h, fun hi => ⟨fun heq => hS (heq ▸ hi), hi⟩⟩
    · ext j
      simp only [substRight, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
        notMem_substInl_inr, mem_map, Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right, false_or]

/-- Recombining `substLeft` and `substRight` recovers `U`. -/
@[simp] theorem substCombine_left_right (i₀ : ι) (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) :
    substCombine i₀ (substLeft i₀ U) (substRight i₀ U) = U :=
  (substFinsetEquiv i₀).left_inv U

omit [Fintype κ] in
/-- `substLeft` of a combined set `substCombine i₀ S T` is `S` when `i₀ ∉ S`. -/
theorem substLeft_substCombine {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S) (T : Finset κ) :
    substLeft i₀ (substCombine i₀ S T) = S := by
  ext i
  simp only [substLeft, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
    mem_substInl_inl, mem_map, Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false]
  exact ⟨fun ⟨_, h⟩ => h, fun hi => ⟨fun heq => hS (heq ▸ hi), hi⟩⟩

omit [Fintype ι] in
/-- `substRight` of a combined set `substCombine i₀ S T` is `T` when `i₀ ∉ S`. -/
theorem substRight_substCombine {i₀ : ι} {S : Finset ι} (T : Finset κ) :
    substRight i₀ (substCombine i₀ S T) = T := by
  ext j
  simp only [substRight, substCombine, substInr, mem_filter, mem_univ, true_and, mem_union,
    notMem_substInl_inr, mem_map, Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right, false_or]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Character evaluation on `substInl i₀ S` for `i₀ ∉ S`. -/
theorem chi_substInl {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S)
    (x : {i : ι // i ≠ i₀} ⊕ κ → Bool) (b : Bool) :
    chi ℝ (substInl i₀ S) x =
      chi ℝ S (fun i => if hi : i = i₀ then b else x (Sum.inl ⟨i, hi⟩)) := by
  simp only [chi, substInl, prod_map, Embedding.coeFn_mk]
  refine prod_bij (fun p _ => p.val) (fun p hp => (mem_subtype.mp hp))
    (fun _ _ _ _ h => Subtype.ext h)
    (fun i hi => ⟨⟨i, fun heq => hS (heq ▸ hi)⟩, mem_subtype.mpr hi, rfl⟩)
    (fun p _ => by simp only [dite_eq_right p.property])

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Character evaluation on `substInr i₀ T`. -/
theorem chi_substInr (i₀ : ι) (T : Finset κ) (x : {i : ι // i ≠ i₀} ⊕ κ → Bool) :
    chi ℝ (substInr i₀ T) x = chi ℝ T (fun j => x (Sum.inr j)) := by
  simp only [chi, substInr, prod_map, Embedding.coeFn_mk]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Monotonicity of single-coordinate substitution. -/
theorem substCoord_monotone {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool} (i₀ : ι)
    (hg : Monotone g) (hh : Monotone h) : Monotone (substCoord g i₀ h) := by
  intro x y hxy
  refine hg fun i => ?_
  split_ifs with hi
  · exact hh fun j => hxy (Sum.inr j)
  · exact hxy (Sum.inl ⟨i, hi⟩)

private theorem sum_filter_mem_eq_notMem (i₀ : ι) (F : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset ι => i₀ ∈ S), F S =
      ∑ S ∈ univ.filter (fun S : Finset ι => i₀ ∉ S), F (insert i₀ S) := by
  refine sum_bij (fun S _ => S.erase i₀)
    (fun S _ => mem_filter.mpr ⟨mem_univ _, notMem_erase i₀ S⟩)
    (fun S₁ h₁ S₂ h₂ heq => by
      rw [← insert_erase (mem_filter.mp h₁).2, ← insert_erase (mem_filter.mp h₂).2, heq])
    (fun S hS => ⟨insert i₀ S, mem_filter.mpr ⟨mem_univ _, mem_insert_self i₀ S⟩,
      erase_insert (mem_filter.mp hS).2⟩)
    (fun S hS => by rw [insert_erase (mem_filter.mp hS).2])

private theorem sum_filter_notMem_eq_subtype (i₀ : ι) (F : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset ι => i₀ ∉ S), F S =
      ∑ S : {S : Finset ι // i₀ ∉ S}, F S.val := by
  refine sum_bij (fun S hS => ⟨S, (mem_filter.mp hS).2⟩) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun S _ => ⟨S.val, mem_filter.mpr ⟨mem_univ _, S.property⟩, rfl⟩) (fun _ _ => rfl)

/-- Exact Fourier coefficients of `substCoord g i₀ h` when `h` is balanced. -/
theorem fourierCoeff_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h)
    (U : Finset ({i : ι // i ≠ i₀} ⊕ κ)) :
    fourierCoeff (fun x => signVal (substCoord g i₀ h x)) U =
      if substRight i₀ U = ∅ then
        fourierCoeff (fun y => signVal (g y)) (substLeft i₀ U)
      else
        fourierCoeff (fun y => signVal (g y)) (insert i₀ (substLeft i₀ U)) *
          fourierCoeff (fun z => signVal (h z)) (substRight i₀ U) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hexp : (fun x => signVal (substCoord g i₀ h x)) = fun x =>
      ∑ V : Finset ({i : ι // i ≠ i₀} ⊕ κ),
        (if substRight i₀ V = ∅ then fourierCoeff fg (substLeft i₀ V)
         else fourierCoeff fg (insert i₀ (substLeft i₀ V)) *
           fourierCoeff fh (substRight i₀ V)) * chi ℝ V x := by
    funext x
    let y : ι → Bool := fun i =>
      if hi : i = i₀ then h (fun j => x (Sum.inr j)) else x (Sum.inl ⟨i, hi⟩)
    change fg y = _
    rw [← sum_fourierCoeff_mul_chi fg y]
    rw [← sum_filter_add_sum_filter_not univ (fun S : Finset ι => i₀ ∈ S)]
    have hsplit := Fintype.sum_equiv (substFinsetEquiv (κ := κ) i₀)
      (fun V => (if substRight i₀ V = ∅ then fourierCoeff fg (substLeft i₀ V)
        else fourierCoeff fg (insert i₀ (substLeft i₀ V)) *
          fourierCoeff fh (substRight i₀ V)) * chi ℝ V x)
      (fun p => (if p.2 = ∅ then fourierCoeff fg p.1.val
        else fourierCoeff fg (insert i₀ p.1.val) * fourierCoeff fh p.2) *
          chi ℝ (substCombine i₀ p.1.val p.2) x)
      (fun V => by
        dsimp only [substFinsetEquiv, Equiv.coe_fn_mk]
        rw [substCombine_left_right]
        rfl)
    rw [hsplit, Fintype.sum_prod_type]
    have hRHS :
        ∑ S : {S : Finset ι // i₀ ∉ S}, ∑ T : Finset κ,
          (if T = ∅ then fourierCoeff fg S.val
           else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) *
            chi ℝ (substCombine i₀ S.val T) x =
        (∑ S : {S : Finset ι // i₀ ∉ S}, fourierCoeff fg S.val *
          chi ℝ (substInl i₀ S.val) x) +
        (∑ S : {S : Finset ι // i₀ ∉ S}, fourierCoeff fg (insert i₀ S.val) *
          (fh (fun j => x (Sum.inr j)) * chi ℝ (substInl i₀ S.val) x)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter_add_sum_filter_not univ (fun T : Finset κ => T = ∅)]
      have h0 : ∑ T ∈ univ.filter (fun T : Finset κ => T = ∅),
          (if T = ∅ then fourierCoeff fg S.val
           else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) *
            chi ℝ (substCombine i₀ S.val T) x =
          fourierCoeff fg S.val * chi ℝ (substInl i₀ S.val) x := by
        simp only [filter_eq', mem_univ, ite_true, sum_singleton, substCombine, substInr,
          map_empty, union_empty]
      have h1 : ∑ T ∈ univ.filter (fun T : Finset κ => ¬T = ∅),
          (if T = ∅ then fourierCoeff fg S.val
           else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) *
            chi ℝ (substCombine i₀ S.val T) x =
          fourierCoeff fg (insert i₀ S.val) *
            (fh (fun j => x (Sum.inr j)) * chi ℝ (substInl i₀ S.val) x) := by
        have hstep : ∀ T ∈ univ.filter (fun T : Finset κ => ¬T = ∅),
            (if T = ∅ then fourierCoeff fg S.val
             else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) *
              chi ℝ (substCombine i₀ S.val T) x =
            fourierCoeff fg (insert i₀ S.val) *
              ((fourierCoeff fh T * chi ℝ T (fun j => x (Sum.inr j))) *
                chi ℝ (substInl i₀ S.val) x) := by
          intro T hT
          have hTne : T ≠ ∅ := (mem_filter.mp hT).2
          rw [ite_eq_right hTne, substCombine, chi_union (disjoint_substInl_substInr i₀ S.val T),
            chi_substInr]
          ring
        rw [sum_congr rfl hstep, ← mul_sum, ← sum_mul]
        have hsumT : ∑ T ∈ univ.filter (fun T : Finset κ => ¬T = ∅),
            fourierCoeff fh T * chi ℝ T (fun j => x (Sum.inr j)) =
            fh (fun j => x (Sum.inr j)) := by
          rw [← sum_fourierCoeff_mul_chi fh (fun j => x (Sum.inr j)),
            ← sum_filter_add_sum_filter_not univ (fun T : Finset κ => T = ∅)]
          have : ∑ T ∈ univ.filter (fun T : Finset κ => T = ∅),
              fourierCoeff fh T * chi ℝ T (fun j => x (Sum.inr j)) = 0 := by
            rw [filter_eq', ite_eq_left (mem_univ _), sum_singleton,
              show fourierCoeff fh ∅ = 0 from
          isBalanced_iff_fourierCoeff_empty.mp hh, zero_mul]
          rw [this, zero_add]
        rw [hsumT]
      rw [h0, h1]
    rw [hRHS, add_comm]
    congr 1
    · rw [sum_filter_notMem_eq_subtype]
      refine sum_congr rfl fun S _ => ?_
      rw [chi_substInl S.property x (h (fun j => x (Sum.inr j)))]
    · rw [sum_filter_mem_eq_notMem i₀, sum_filter_notMem_eq_subtype]
      refine sum_congr rfl fun S _ => ?_
      have hchi : chi ℝ (insert i₀ S.val) y =
          fh (fun j => x (Sum.inr j)) * chi ℝ (substInl i₀ S.val) x := by
        rw [chi, prod_insert S.property, ← chi, ← signVal_eq_neg_one_pow,
          chi_substInl S.property x (h (fun j => x (Sum.inr j)))]
        simp only [y, dite_eq_left rfl, fh]
      rw [hchi]
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- Exact Fourier coefficient on a combined set `substCombine i₀ S T` (`i₀ ∉ S`). -/
theorem fourierCoeff_substCoord_combine (g : (ι → Bool) → Bool) {i₀ : ι}
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) {S : Finset ι} (hS : i₀ ∉ S) (T : Finset κ) :
    fourierCoeff (fun x => signVal (substCoord g i₀ h x)) (substCombine i₀ S T) =
      if T = ∅ then fourierCoeff (fun y => signVal (g y)) S
      else fourierCoeff (fun y => signVal (g y)) (insert i₀ S) *
        fourierCoeff (fun z => signVal (h z)) T := by
  rw [fourierCoeff_substCoord g i₀ hh, substLeft_substCombine hS T,
    substRight_substCombine T]

/-- Single-coordinate substitution preserves balancedness. -/
theorem substCoord_isBalanced {g : (ι → Bool) → Bool} (i₀ : ι) {h : (κ → Bool) → Bool}
    (hg : IsBalanced g) (hh : IsBalanced h) : IsBalanced (substCoord g i₀ h) := by
  have hL : substLeft (κ := κ) i₀ ∅ = ∅ := by simp [substLeft]
  have hR : substRight (κ := κ) i₀ ∅ = ∅ := by simp [substRight]
  rw [isBalanced_iff_fourierCoeff_empty, fourierCoeff_substCoord g i₀ hh, hR,
    ite_eq_left rfl, hL]
  exact isBalanced_iff_fourierCoeff_empty.mp hg

/-- Helper splitting a sum over `Finset ι` into `i₀ ∉ S` and `insert i₀ S`. -/
theorem sum_finset_split_mem (i₀ : ι) (F : Finset ι → ℝ) :
    ∑ S : Finset ι, F S =
      ∑ S : {S : Finset ι // i₀ ∉ S}, (F S.val + F (insert i₀ S.val)) := by
  rw [← sum_filter_add_sum_filter_not univ (fun S : Finset ι => i₀ ∈ S), add_comm,
    sum_filter_mem_eq_notMem i₀, ← sum_add_distrib, sum_filter_notMem_eq_subtype]

/-- Exact entropy formula for single-coordinate substitution with balanced `h`:
`H(g ∘_{i₀} h) = H(g) + I_{i₀}(g) * H(h)`. -/
theorem fourierEntropy_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    fourierEntropy (fun x => signVal (substCoord g i₀ h x)) =
      fourierEntropy (fun y => signVal (g y)) +
        influence i₀ (fun y => signVal (g y)) *
          fourierEntropy (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hsum : fourierEntropy (fun x => signVal (substCoord g i₀ h x)) =
      ∑ S : {S : Finset ι // i₀ ∉ S}, ∑ T : Finset κ,
        etaBits ((if T = ∅ then fourierCoeff fg S.val
          else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2) := by
    rw [fourierEntropy, Fintype.sum_equiv (substFinsetEquiv (κ := κ) i₀) _
      (fun p => etaBits ((if p.2 = ∅ then fourierCoeff fg p.1.val
        else fourierCoeff fg (insert i₀ p.1.val) * fourierCoeff fh p.2) ^ 2))
      (fun U => by
        dsimp only [substFinsetEquiv, Equiv.coe_fn_mk]
        rw [fourierCoeff_substCoord g i₀ hh]
        rfl),
      Fintype.sum_prod_type]
  rw [hsum]
  have hinner (S : {S : Finset ι // i₀ ∉ S}) :
      ∑ T : Finset κ, etaBits ((if T = ∅ then fourierCoeff fg S.val
          else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2) =
        (etaBits (fourierCoeff fg S.val ^ 2) + etaBits (fourierCoeff fg (insert i₀ S.val) ^ 2)) +
          fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierEntropy fh := by
    rw [← sum_filter_add_sum_filter_not univ (fun T : Finset κ => T = ∅)]
    have h0 : ∑ T ∈ univ.filter (fun T : Finset κ => T = ∅),
        etaBits ((if T = ∅ then fourierCoeff fg S.val
          else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2) =
        etaBits (fourierCoeff fg S.val ^ 2) := by
      simp only [filter_eq', mem_univ, ite_true, sum_singleton]
    have h1 : ∑ T ∈ univ.filter (fun T : Finset κ => ¬T = ∅),
        etaBits ((if T = ∅ then fourierCoeff fg S.val
          else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2) =
        ∑ T : Finset κ,
            etaBits (fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierCoeff fh T ^ 2) := by
      rw [← sum_filter_add_sum_filter_not univ (fun T : Finset κ => T = ∅)]
      have hz : ∑ T ∈ univ.filter (fun T : Finset κ => T = ∅),
          etaBits (fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierCoeff fh T ^ 2) = 0 := by
        rw [filter_eq', ite_eq_left (mem_univ _), sum_singleton,
          show fourierCoeff fh ∅ = 0 from
          isBalanced_iff_fourierCoeff_empty.mp hh, zero_pow two_ne_zero, mul_zero, etaBits_zero]
      rw [hz, zero_add]
      refine sum_congr rfl fun T hT => ?_
      rw [ite_eq_right (mem_filter.mp hT).2, mul_pow]
    rw [h0, h1]
    simp only [etaBits_mul, sum_add_distrib, ← sum_mul, ← mul_sum, sum_fourierCoeff_sq_signVal,
      one_mul, fourierEntropy, fh]
    ring
  rw [sum_congr rfl fun S _ => hinner S, sum_add_distrib, ← sum_mul]
  congr 1
  · exact (sum_finset_split_mem i₀ fun S => etaBits (fourierCoeff fg S ^ 2)).symm
  · congr 1
    rw [influence_eq_sum_fourierCoeff_sq, sum_filter_mem_eq_notMem i₀,
      sum_filter_notMem_eq_subtype]

/-- Exact total-influence formula for single-coordinate substitution with balanced `h`:
`I(g ∘_{i₀} h) = I(g) - I_{i₀}(g) + I_{i₀}(g) * I(h)`. -/
theorem totalInfluence_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    totalInfluence (fun x => signVal (substCoord g i₀ h x)) =
      totalInfluence (fun y => signVal (g y)) -
        influence i₀ (fun y => signVal (g y)) +
        influence i₀ (fun y => signVal (g y)) *
          totalInfluence (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
  have hsum :
      ∑ U : Finset ({i : ι // i ≠ i₀} ⊕ κ),
        (#U : ℝ) * fourierCoeff (fun x => signVal (substCoord g i₀ h x)) U ^ 2 =
      ∑ S : {S : Finset ι // i₀ ∉ S}, ∑ T : Finset κ,
        ((#S.val : ℝ) + (#T : ℝ)) *
          (if T = ∅ then fourierCoeff fg S.val
           else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2 := by
    rw [Fintype.sum_equiv (substFinsetEquiv (κ := κ) i₀) _
      (fun p => ((#p.1.val : ℝ) + (#p.2 : ℝ)) *
        (if p.2 = ∅ then fourierCoeff fg p.1.val
         else fourierCoeff fg (insert i₀ p.1.val) * fourierCoeff fh p.2) ^ 2)
      (fun U => by
        dsimp only [substFinsetEquiv, Equiv.coe_fn_mk]
        rw [fourierCoeff_substCoord g i₀ hh]
        have hc : #U = #(substLeft i₀ U) + #(substRight i₀ U) := by
          conv_lhs => rw [← substCombine_left_right i₀ U]
          exact card_substCombine (notMem_substLeft i₀ U) _
        rw [hc, Nat.cast_add]
        rfl),
      Fintype.sum_prod_type]
  rw [hsum]
  have hinner (S : {S : Finset ι // i₀ ∉ S}) :
      ∑ T : Finset κ, ((#S.val : ℝ) + (#T : ℝ)) *
          (if T = ∅ then fourierCoeff fg S.val
           else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2 =
        ((#S.val : ℝ) * fourierCoeff fg S.val ^ 2 +
          (#(insert i₀ S.val) : ℝ) * fourierCoeff fg (insert i₀ S.val) ^ 2) -
          fourierCoeff fg (insert i₀ S.val) ^ 2 +
          fourierCoeff fg (insert i₀ S.val) ^ 2 * totalInfluence fh := by
    rw [← sum_filter_add_sum_filter_not univ (fun T : Finset κ => T = ∅)]
    have h0 : ∑ T ∈ univ.filter (fun T : Finset κ => T = ∅),
        ((#S.val : ℝ) + (#T : ℝ)) *
          (if T = ∅ then fourierCoeff fg S.val
           else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2 =
        (#S.val : ℝ) * fourierCoeff fg S.val ^ 2 := by
      simp only [filter_eq', mem_univ, ite_true, sum_singleton, card_empty, Nat.cast_zero, add_zero]
    have h1 : ∑ T ∈ univ.filter (fun T : Finset κ => ¬T = ∅),
        ((#S.val : ℝ) + (#T : ℝ)) *
          (if T = ∅ then fourierCoeff fg S.val
           else fourierCoeff fg (insert i₀ S.val) * fourierCoeff fh T) ^ 2 =
        ∑ T : Finset κ,
          ((#S.val : ℝ) + (#T : ℝ)) *
            (fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierCoeff fh T ^ 2) := by
      rw [← sum_filter_add_sum_filter_not univ (fun T : Finset κ => T = ∅)]
      have hz : ∑ T ∈ univ.filter (fun T : Finset κ => T = ∅),
          ((#S.val : ℝ) + (#T : ℝ)) *
            (fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierCoeff fh T ^ 2) = 0 := by
        rw [filter_eq', ite_eq_left (mem_univ _), sum_singleton,
          show fourierCoeff fh ∅ = 0 from
          isBalanced_iff_fourierCoeff_empty.mp hh, zero_pow two_ne_zero, mul_zero, mul_zero]
      rw [hz, zero_add]
      refine sum_congr rfl fun T hT => ?_
      rw [ite_eq_right (mem_filter.mp hT).2, mul_pow]
    have hcard : (#(insert i₀ S.val) : ℝ) = (#S.val : ℝ) + 1 := by
      rw [card_insert_of_notMem S.property, Nat.cast_add, Nat.cast_one]
    rw [h0, h1, hcard, totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
    have hsplitT :
        ∑ T : Finset κ, ((#S.val : ℝ) + (#T : ℝ)) *
          (fourierCoeff fg (insert i₀ S.val) ^ 2 * fourierCoeff fh T ^ 2) =
        (#S.val : ℝ) * fourierCoeff fg (insert i₀ S.val) ^ 2 * (∑ T : Finset κ,
            fourierCoeff fh T ^ 2) +
          fourierCoeff fg (insert i₀ S.val) ^ 2 *
            (∑ T : Finset κ, (#T : ℝ) * fourierCoeff fh T ^ 2) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      ring
    rw [hsplitT, show ∑ T : Finset κ, fourierCoeff fh T ^ 2 = 1 from sum_fourierCoeff_sq_signVal h]
    ring
  rw [sum_congr rfl fun S _ => hinner S, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  have hI : ∑ S : {S : Finset ι // i₀ ∉ S}, fourierCoeff fg (insert i₀ S.val) ^ 2 =
      influence i₀ fg := by
    rw [influence_eq_sum_fourierCoeff_sq, sum_filter_mem_eq_notMem i₀,
      sum_filter_notMem_eq_subtype]
  have htot :
      ∑ S : {S : Finset ι // i₀ ∉ S},
        ((#S.val : ℝ) * fourierCoeff fg S.val ^ 2 +
          (#(insert i₀ S.val) : ℝ) * fourierCoeff fg (insert i₀ S.val) ^ 2) =
      totalInfluence fg := by
    rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
    exact (sum_finset_split_mem i₀ fun S => (#S : ℝ) * fourierCoeff fg S ^ 2).symm
  rw [htot, hI]

/-- Shifted influence identity for single-coordinate substitution:
`I(g ∘_{i₀} h) - 1 = (I(g) - 1) + I_{i₀}(g) * (I(h) - 1)`. -/
theorem totalInfluence_sub_one_substCoord (g : (ι → Bool) → Bool) (i₀ : ι)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    totalInfluence (fun x => signVal (substCoord g i₀ h x)) - 1 =
      (totalInfluence (fun y => signVal (g y)) - 1) +
        influence i₀ (fun y => signVal (g y)) *
          (totalInfluence (fun z => signVal (h z)) - 1) := by
  rw [totalInfluence_substCoord g i₀ hh]
  ring

end SubstCoord

/-! ### Full disjoint composition `composeAll` and iterated composition `iterCompose` -/

section ComposeAll

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Full disjoint composition `(g ∘ h)(x) = g(i ↦ h(j ↦ x(i, j)))` on `ι × κ`. -/
@[expose] def composeAll (g : (ι → Bool) → Bool) (h : (κ → Bool) → Bool)
    (x : ι × κ → Bool) : Bool :=
  g fun i => h fun j => x (i, j)

/-- Fiber of `U ⊆ ι × κ` at outer coordinate `i`. -/
@[expose] def fiberSnd (U : Finset (ι × κ)) (i : ι) : Finset κ :=
  univ.filter fun j => (i, j) ∈ U

/-- Reconstruct `U ⊆ ι × κ` from its family of fibers `T : ι → Finset κ`. -/
@[expose] def ofFibers (T : ι → Finset κ) : Finset (ι × κ) :=
  univ.filter fun p => p.2 ∈ T p.1

/-- Equivalence between `Finset (ι × κ)` and fiber families `ι → Finset κ`. -/
@[expose] def finsetProdEquivFibers : Finset (ι × κ) ≃ (ι → Finset κ) where
  toFun := fiberSnd
  invFun := ofFibers
  left_inv U := by
    ext ⟨i, j⟩
    simp only [ofFibers, fiberSnd, mem_filter, mem_univ, true_and]
  right_inv T := by
    funext i
    ext j
    simp only [fiberSnd, ofFibers, mem_filter, mem_univ, true_and]

/-- Support projection `{i : ι | fiberSnd U i ≠ ∅}` of `U ⊆ ι × κ`. -/
@[expose] def fiberSupp (T : ι → Finset κ) : Finset ι :=
  univ.filter fun i => T i ≠ ∅

omit [DecidableEq ι] in
/-- Cardinality of `ofFibers T` is the sum of its fiber sizes. -/
theorem card_ofFibers (T : ι → Finset κ) :
    #(ofFibers T) = ∑ i : ι, #(T i) := by
  rw [ofFibers]
  have h1 : #{p : ι × κ | p.2 ∈ T p.1} = ∑ p : ι × κ, if p.2 ∈ T p.1 then 1 else 0 := by
    simpa only [Nat.cast_id] using (sum_boole (s := (univ : Finset (ι × κ)))
      (p := fun p : ι × κ => p.2 ∈ T p.1) (R := ℕ)).symm
  rw [h1, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simpa only [Nat.cast_id, filter_mem_eq_inter, univ_inter] using
    sum_boole (s := (univ : Finset κ)) (p := fun j => j ∈ T i) (R := ℕ)

omit [DecidableEq ι] in
/-- Character evaluation on `ofFibers T` factorizes across coordinates. -/
theorem chi_ofFibers (T : ι → Finset κ) (x : ι × κ → Bool) :
    chi ℝ (ofFibers T) x = ∏ i : ι, chi ℝ (T i) (fun j => x (i, j)) := by
  classical
  rw [chi_eq_prod_univ, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [chi_eq_prod_univ]
  refine prod_congr rfl fun j _ => ?_
  simp only [ofFibers, mem_filter, mem_univ, true_and]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Monotonicity of full disjoint composition. -/
theorem composeAll_monotone {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool}
    (hg : Monotone g) (hh : Monotone h) : Monotone (composeAll g h) :=
  fun _ _ hxy => hg fun i => hh fun j => hxy (i, j)

/-- Exact Fourier coefficients of `composeAll g h` for balanced `h`
[ODonnellTan2013]. -/
theorem fourierCoeff_composeAll (g : (ι → Bool) → Bool)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) (U : Finset (ι × κ)) :
    fourierCoeff (fun x => signVal (composeAll g h x)) U =
      fourierCoeff (fun y => signVal (g y)) (fiberSupp (fiberSnd U)) *
        ∏ i ∈ fiberSupp (fiberSnd U), fourierCoeff (fun z => signVal (h z)) (fiberSnd U i) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  have hexp : (fun x => signVal (composeAll g h x)) = fun x =>
      ∑ S : Finset ι, fourierCoeff fg S * ∏ i ∈ S, fh (fun j => x (i, j)) := by
    funext x
    change fg (fun i => h fun j => x (i, j)) = _
    rw [← sum_fourierCoeff_mul_chi fg]
    refine sum_congr rfl fun S _ => ?_
    rw [chi_eq_prod_signVal]
  rw [hexp, fourierCoeff_sum_mul]
  have hterm (S : Finset ι) :
      fourierCoeff (fun x => ∏ i ∈ S, fh (fun j => x (i, j))) U =
        if S = fiberSupp (fiberSnd U) then
          ∏ i ∈ S, fourierCoeff fh (fiberSnd U i)
        else 0 := by
    have hU : U = ofFibers (fiberSnd U) := (finsetProdEquivFibers.left_inv U).symm
    rw [fourierCoeff_eq_sum]
    have hsum :
        ∑ x : ι × κ → Bool, (∏ i ∈ S, fh (fun j => x (i, j))) * chi ℝ U x =
          ∏ i : ι, ∑ z : κ → Bool,
            (if i ∈ S then fh z else 1) * chi ℝ (fiberSnd U i) z := by
      have heq := Fintype.sum_equiv (Equiv.curry ι κ Bool)
        (fun x : ι × κ → Bool => (∏ i ∈ S, fh (fun j => x (i, j))) * chi ℝ U x)
        (fun x : ι → κ → Bool =>
          ∏ i : ι, (if i ∈ S then fh (x i) else 1) * chi ℝ (fiberSnd U i) (x i))
        (fun x => by
          conv_lhs => rw [hU]
          rw [chi_ofFibers, prod_mul_distrib, prod_ite_mem, univ_inter]
          rfl)
      rw [heq, Fintype.prod_sum]
    rw [hsum, Fintype.card_prod, mul_comm, pow_mul, ← card_univ (α := ι), ← prod_const,
      ← prod_div_distrib]
    have hfac (i : ι) :
        (∑ z : κ → Bool, (if i ∈ S then fh z else 1) * chi ℝ (fiberSnd U i) z) /
            (2 : ℝ) ^ Fintype.card κ =
          if i ∈ S then fourierCoeff fh (fiberSnd U i)
          else if fiberSnd U i = ∅ then 1 else 0 := by
      by_cases hi : i ∈ S
      · simp only [hi, ite_true, fourierCoeff_eq_sum]
      · simp only [hi, ite_false, one_mul, sum_chi, ite_div, zero_div,
          div_self (pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0))]
    rw [prod_congr rfl fun i _ => hfac i]
    split_ifs with hSeq
    · rw [← prod_mul_prod_compl S]
      have hc : ∏ i ∈ Sᶜ, (if i ∈ S then fourierCoeff fh (fiberSnd U i)
          else if fiberSnd U i = ∅ then 1 else 0) = 1 := by
        refine prod_eq_one fun i hi => ?_
        have hnotS : i ∉ S := mem_compl.mp hi
        have hnil : fiberSnd U i = ∅ := by
          rw [hSeq, fiberSupp, mem_filter, not_and, not_not] at hnotS
          exact hnotS (mem_univ i)
        simp only [hnotS, ite_false, hnil, ite_true]
      rw [hc, mul_one]
      exact prod_congr rfl fun i hi => ite_eq_left hi
    · have hex : ∃ i : ι, (i ∈ S ∧ fiberSnd U i = ∅) ∨ (i ∉ S ∧ fiberSnd U i ≠ ∅) := by
        by_contra hall
        push Not at hall
        apply hSeq
        ext i
        simp only [fiberSupp, mem_filter, mem_univ, true_and]
        exact ⟨fun hi => ne_empty_iff_nonempty.mpr ((hall i).1 hi),
          fun hne => by_contra fun hn => hne ((hall i).2 hn)⟩
      obtain ⟨i, ⟨hi, hnil⟩ | ⟨hi, hne⟩⟩ := hex
      · refine prod_eq_zero (mem_univ i) ?_
        rw [ite_eq_left hi, hnil]
        exact isBalanced_iff_fourierCoeff_empty.mp hh
      · refine prod_eq_zero (mem_univ i) ?_
        simp only [hi, ite_false, hne, ite_false]
  simp only [hterm, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, fg, fh]

/-- Balancedness is preserved by full disjoint composition. -/
theorem composeAll_isBalanced {g : (ι → Bool) → Bool} {h : (κ → Bool) → Bool}
    (hg : IsBalanced g) (hh : IsBalanced h) : IsBalanced (composeAll g h) := by
  have hfib : ∀ i : ι, fiberSnd (∅ : Finset (ι × κ)) i = ∅ := fun i => by simp [fiberSnd]
  have hsupp : fiberSupp (fiberSnd (∅ : Finset (ι × κ))) = ∅ := by
    ext i
    simp [fiberSupp, hfib]
  rw [isBalanced_iff_fourierCoeff_empty, fourierCoeff_composeAll g hh, hsupp,
    prod_empty, mul_one]
  exact isBalanced_iff_fourierCoeff_empty.mp hg

private theorem sum_over_fibers_by_supp {F : Finset ι → (ι → Finset κ) → ℝ}
    (hzero : ∀ S (T : ι → Finset κ), (∃ i ∈ S, T i = ∅) → F S T = 0)
    (hdep : ∀ S (T₁ T₂ : ι → Finset κ), (∀ i ∈ S, T₁ i = T₂ i) → F S T₁ = F S T₂) :
    ∑ T : ι → Finset κ, F (fiberSupp T) T =
      ∑ S : Finset ι, ∑ T : S → Finset κ, F S (fun i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅) := by
  rw [← sum_fiberwise_of_maps_to (g := fiberSupp) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun S _ => ?_
  have hsupp_eq : ∀ T ∈ univ.filter (fun T : ι → Finset κ => fiberSupp T = S),
      F (fiberSupp T) T = F S T := fun T hT => by rw [(mem_filter.mp hT).2]
  rw [sum_congr rfl hsupp_eq]
  rw [← sum_filter_add_sum_filter_not univ (fun T : S → Finset κ => ∀ i : S, T i ≠ ∅)]
  have hdrop : ∑ T ∈ univ.filter (fun T : S → Finset κ => ¬∀ i : S, T i ≠ ∅),
      F S (fun i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅) = 0 := by
    refine sum_eq_zero fun T hT => ?_
    have hnot := (mem_filter.mp hT).2
    push Not at hnot
    obtain ⟨⟨i, hi⟩, hTi⟩ := hnot
    exact hzero S _ ⟨i, hi, by simp only [dite_eq_left hi, hTi]⟩
  rw [hdrop, add_zero]
  refine sum_bij (fun T _ i => T i.val) (fun T hT => ?_) (fun T₁ hT₁ T₂ hT₂ heq => ?_)
    (fun T hT => ?_) (fun T hT => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hT ⊢
    intro ⟨i, hi⟩
    rw [← hT, fiberSupp, mem_filter] at hi
    exact hi.2
  · simp only [mem_filter, mem_univ, true_and] at hT₁ hT₂
    funext i
    by_cases hi : i ∈ S
    · exact congrFun heq ⟨i, hi⟩
    · have h1 : T₁ i = ∅ := by
        rw [← hT₁, fiberSupp, mem_filter, not_and, not_not] at hi
        exact hi (mem_univ i)
      have h2 : T₂ i = ∅ := by
        rw [← hT₂, fiberSupp, mem_filter, not_and, not_not] at hi
        exact hi (mem_univ i)
      rw [h1, h2]
  · simp only [mem_filter, mem_univ, true_and] at hT
    refine ⟨fun i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      ext i
      simp only [fiberSupp, mem_filter, mem_univ, true_and]
      by_cases hi : i ∈ S
      · rw [dite_eq_left hi]; exact ⟨fun _ => hi, fun _ => hT ⟨i, hi⟩⟩
      · rw [dite_eq_right hi]; exact ⟨fun h => (h rfl).elim, fun h => (hi h).elim⟩
    · funext ⟨i, hi⟩
      simp only [dite_eq_left hi]
  · refine hdep S _ _ fun i hi => ?_
    simp only [dite_eq_left hi]

/-- **O'Donnell-Tan entropy composition identity** [ODonnellTan2013]: for balanced `h`,
`H(g ∘ h) = H(g) + I(g) * H(h)`. -/
theorem fourierEntropy_composeAll (g : (ι → Bool) → Bool)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    fourierEntropy (fun x => signVal (composeAll g h x)) =
      fourierEntropy (fun y => signVal (g y)) +
        totalInfluence (fun y => signVal (g y)) *
          fourierEntropy (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  let F : Finset ι → (ι → Finset κ) → ℝ := fun S T =>
    etaBits (fourierCoeff fg S ^ 2 * ∏ i ∈ S, fourierCoeff fh (T i) ^ 2)
  have hrew : fourierEntropy (fun x => signVal (composeAll g h x)) =
      ∑ T : ι → Finset κ, F (fiberSupp T) T := by
    rw [fourierEntropy]
    refine Fintype.sum_equiv finsetProdEquivFibers _ _ fun U => ?_
    simp only [finsetProdEquivFibers, Equiv.coe_fn_mk, fourierCoeff_composeAll g hh, F,
      mul_pow, prod_pow, fg, fh]
  rw [hrew, sum_over_fibers_by_supp]
  · have hinner (S : Finset ι) :
        ∑ T : S → Finset κ, F S (fun i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅) =
          etaBits (fourierCoeff fg S ^ 2) +
            (#S : ℝ) * fourierCoeff fg S ^ 2 * fourierEntropy fh := by
      have hsub (T : S → Finset κ) :
          ∏ i ∈ S, fourierCoeff fh (if hi : i ∈ S then T ⟨i, hi⟩ else ∅) ^ 2 =
            ∏ i : S, fourierCoeff fh (T i) ^ 2 := by
        rw [← prod_coe_sort S]
        exact prod_congr rfl fun i _ => by simp only [dite_eq_left i.property]
      have hterm (T : S → Finset κ) :
          F S (fun i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅) =
            (∏ i : S, fourierCoeff fh (T i) ^ 2) * etaBits (fourierCoeff fg S ^ 2) +
              fourierCoeff fg S ^ 2 *
                ∑ i : S, etaBits (fourierCoeff fh (T i) ^ 2) *
                  ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 := by
        dsimp only [F]
        rw [hsub T, etaBits_mul, etaBits_prod]
      rw [sum_congr rfl fun T _ => hterm T, sum_add_distrib, ← sum_mul, ← mul_sum]
      have hparseval : ∑ T : S → Finset κ, ∏ i : S, fourierCoeff fh (T i) ^ 2 = 1 := by
        rw [← Fintype.prod_sum (fun (_ : S) (U : Finset κ) => fourierCoeff fh U ^ 2)]
        exact prod_eq_one fun _ _ => sum_fourierCoeff_sq_signVal h
      have hent :
          ∑ T : S → Finset κ, ∑ i : S, etaBits (fourierCoeff fh (T i) ^ 2) *
              ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 =
            (#S : ℝ) * fourierEntropy fh := by
        rw [sum_comm]
        have hi_eq (i : S) :
            ∑ T : S → Finset κ, etaBits (fourierCoeff fh (T i) ^ 2) *
                ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 =
              fourierEntropy fh := by
          have hprod (T : S → Finset κ) :
              etaBits (fourierCoeff fh (T i) ^ 2) *
                  ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 =
                ∏ j : S, if j = i then etaBits (fourierCoeff fh (T j) ^ 2)
                  else fourierCoeff fh (T j) ^ 2 := by
            rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
            congr 1
            exact prod_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm
          rw [sum_congr rfl fun T _ => hprod T,
            ← Fintype.prod_sum (fun (j : S) (U : Finset κ) =>
              if j = i then etaBits (fourierCoeff fh U ^ 2) else fourierCoeff fh U ^ 2),
            ← mul_prod_erase univ _ (mem_univ i)]
          have hrest :
              ∏ j ∈ univ.erase i, ∑ U : Finset κ,
                (if j = i then etaBits (fourierCoeff fh U ^ 2) else fourierCoeff fh U ^ 2) = 1 := by
            refine prod_eq_one fun j hj => ?_
            simp only [ite_eq_right (ne_of_mem_erase hj)]
            exact sum_fourierCoeff_sq_signVal h
          rw [hrest, mul_one]
          simp only [ite_true, fourierEntropy]
        rw [sum_congr rfl fun i _ => hi_eq i, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [hparseval, one_mul, hent]
      ring
    rw [sum_congr rfl fun S _ => hinner S, sum_add_distrib, ← sum_mul,
      totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
    rfl
  · intro S T ⟨i, hi, hTi⟩
    simp only [F]
    rw [prod_eq_zero hi (by rw [hTi, show fourierCoeff fh ∅ = 0 from
          isBalanced_iff_fourierCoeff_empty.mp hh, zero_pow two_ne_zero]),
      mul_zero, etaBits_zero]
  · intro S T₁ T₂ hT
    simp only [F]
    congr 2
    exact prod_congr rfl fun i hi => by rw [hT i hi]

/-- **O'Donnell-Tan total-influence composition identity** [ODonnellTan2013]: for balanced `h`,
`I(g ∘ h) = I(g) * I(h)`. -/
theorem totalInfluence_composeAll (g : (ι → Bool) → Bool)
    {h : (κ → Bool) → Bool} (hh : IsBalanced h) :
    totalInfluence (fun x => signVal (composeAll g h x)) =
      totalInfluence (fun y => signVal (g y)) *
        totalInfluence (fun z => signVal (h z)) := by
  let fg : (ι → Bool) → ℝ := fun y => signVal (g y)
  let fh : (κ → Bool) → ℝ := fun z => signVal (h z)
  let F : Finset ι → (ι → Finset κ) → ℝ := fun S T =>
    (∑ i ∈ S, (#(T i) : ℝ)) * (fourierCoeff fg S ^ 2 * ∏ i ∈ S, fourierCoeff fh (T i) ^ 2)
  have hrew : totalInfluence (fun x => signVal (composeAll g h x)) =
      ∑ T : ι → Finset κ, F (fiberSupp T) T := by
    rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
    refine Fintype.sum_equiv finsetProdEquivFibers _ _ fun U => ?_
    simp only [finsetProdEquivFibers, Equiv.coe_fn_mk, fourierCoeff_composeAll g hh, F,
      mul_pow, prod_pow, fg, fh]
    congr 1
    have hcard : #U = ∑ i ∈ fiberSupp (fiberSnd U), #(fiberSnd U i) := by
      conv_lhs => rw [← finsetProdEquivFibers.left_inv U]
      change #(ofFibers (fiberSnd U)) = _
      rw [card_ofFibers, ← sum_subset (subset_univ (fiberSupp (fiberSnd U)))]
      intro i _ hi
      simp only [fiberSupp, mem_filter, mem_univ, true_and, not_not] at hi
      rw [hi, card_empty]
    rw [hcard, Nat.cast_sum]
  rw [hrew, sum_over_fibers_by_supp]
  · have hinner (S : Finset ι) :
        ∑ T : S → Finset κ, F S (fun i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅) =
          (#S : ℝ) * fourierCoeff fg S ^ 2 * totalInfluence fh := by
      have hterm (T : S → Finset κ) :
          F S (fun i => if hi : i ∈ S then T ⟨i, hi⟩ else ∅) =
            fourierCoeff fg S ^ 2 * ∑ i : S,
              (#(T i) : ℝ) * fourierCoeff fh (T i) ^ 2 *
                ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 := by
        simp only [F]
        have hs : ∑ i ∈ S, (#(if hi : i ∈ S then T ⟨i, hi⟩ else ∅) : ℝ) =
            ∑ i : S, (#(T i) : ℝ) := by
          rw [← sum_coe_sort S]
          exact sum_congr rfl fun i _ => by simp only [dite_eq_left i.property]
        have hp : ∏ i ∈ S, fourierCoeff fh (if hi : i ∈ S then T ⟨i, hi⟩ else ∅) ^ 2 =
            ∏ i : S, fourierCoeff fh (T i) ^ 2 := by
          rw [← prod_coe_sort S]
          exact prod_congr rfl fun i _ => by simp only [dite_eq_left i.property]
        rw [hs, hp, sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_prod_erase univ (fun j : S => fourierCoeff fh (T j) ^ 2) (mem_univ i)]
        ring
      rw [sum_congr rfl fun T _ => hterm T, ← mul_sum, sum_comm]
      have hi_eq (i : S) :
          ∑ T : S → Finset κ, (#(T i) : ℝ) * fourierCoeff fh (T i) ^ 2 *
              ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 =
            totalInfluence fh := by
        have hprod (T : S → Finset κ) :
            (#(T i) : ℝ) * fourierCoeff fh (T i) ^ 2 *
                ∏ j ∈ univ.erase i, fourierCoeff fh (T j) ^ 2 =
              ∏ j : S, if j = i then (#(T j) : ℝ) * fourierCoeff fh (T j) ^ 2
                else fourierCoeff fh (T j) ^ 2 := by
          rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
          congr 1
          exact prod_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm
        rw [sum_congr rfl fun T _ => hprod T,
          ← Fintype.prod_sum (fun (j : S) (U : Finset κ) =>
            if j = i then (#U : ℝ) * fourierCoeff fh U ^ 2 else fourierCoeff fh U ^ 2),
          ← mul_prod_erase univ _ (mem_univ i)]
        have hrest :
            ∏ j ∈ univ.erase i, ∑ U : Finset κ,
              (if j = i then (#U : ℝ) * fourierCoeff fh U ^ 2 else fourierCoeff fh U ^ 2) = 1 := by
          refine prod_eq_one fun j hj => ?_
          simp only [ite_eq_right (ne_of_mem_erase hj)]
          exact sum_fourierCoeff_sq_signVal h
        rw [hrest, mul_one]
        simp only [ite_true, totalInfluence_eq_sum_card_mul_fourierCoeff_sq]
      rw [sum_congr rfl fun i _ => hi_eq i, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    rw [sum_congr rfl fun S _ => hinner S, ← sum_mul,
      totalInfluence_eq_sum_card_mul_fourierCoeff_sq fg]
  · intro S T ⟨i, hi, hTi⟩
    simp only [F]
    rw [prod_eq_zero hi (by rw [hTi, show fourierCoeff fh ∅ = 0 from
          isBalanced_iff_fourierCoeff_empty.mp hh, zero_pow two_ne_zero]),
      mul_zero, mul_zero]
  · intro S T₁ T₂ hT
    simp only [F]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [hT i hi]
    · congr 1
      exact prod_congr rfl fun i hi => by rw [hT i hi]

/-! ### Iterated disjoint composition `iterCompose` -/

/-- Coordinate index type for the `(k + 1)`-fold disjoint iterated composition of a function on
`ι`: `IterCoord ι 0 = ι`, `IterCoord ι (k + 1) = ι × IterCoord ι k`. -/
@[expose] def IterCoord (ι : Type*) : ℕ → Type _
  | 0 => ι
  | k + 1 => ι × IterCoord ι k

instance instFintypeIterCoord (k : ℕ) : Fintype (IterCoord ι k) :=
  match k with
  | 0 => inferInstanceAs (Fintype ι)
  | k + 1 => let _ := instFintypeIterCoord k; inferInstanceAs (Fintype (ι × IterCoord ι k))

instance instDecidableEqIterCoord (k : ℕ) : DecidableEq (IterCoord ι k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq ι)
  | k + 1 => let _ := instDecidableEqIterCoord k; inferInstanceAs (DecidableEq (ι × IterCoord ι k))

omit [DecidableEq ι] in
/-- Cardinality of `IterCoord ι k` is `|ι| ^ (k + 1)`. -/
theorem card_iterCoord (k : ℕ) :
    Fintype.card (IterCoord ι k) = Fintype.card ι ^ (k + 1) := by
  induction k with
  | zero => simp only [IterCoord, zero_add, pow_one]; rfl
  | succ k ih =>
    change Fintype.card (ι × IterCoord ι k) = _
    rw [Fintype.card_prod, ih, ← pow_succ']

/-- The `(k + 1)`-fold disjoint iterated composition `g^{(k+1)}` on `IterCoord ι k`. -/
@[expose] def iterCompose (g : (ι → Bool) → Bool) : (k : ℕ) → (IterCoord ι k → Bool) → Bool
  | 0 => g
  | k + 1 => composeAll g (iterCompose g k)

/-- `iterCompose g k` is balanced whenever `g` is balanced. -/
theorem iterCompose_isBalanced {g : (ι → Bool) → Bool} (hg : IsBalanced g) :
    ∀ k : ℕ, IsBalanced (iterCompose g k)
  | 0 => hg
  | k + 1 => composeAll_isBalanced hg (iterCompose_isBalanced hg k)

omit [Fintype ι] [DecidableEq ι] in
/-- `iterCompose g k` is monotone whenever `g` is monotone. -/
theorem iterCompose_monotone {g : (ι → Bool) → Bool} (hg : Monotone g) :
    ∀ k : ℕ, Monotone (iterCompose g k)
  | 0 => hg
  | k + 1 => composeAll_monotone hg (iterCompose_monotone hg k)

/-- Total influence of the `(k + 1)`-fold iterated disjoint composition:
`I(g^{(k+1)}) = I(g) ^ (k + 1)`. -/
theorem totalInfluence_iterCompose {g : (ι → Bool) → Bool} (hg : IsBalanced g) :
    ∀ k : ℕ, totalInfluence (fun x => signVal (iterCompose g k x)) =
      totalInfluence (fun y => signVal (g y)) ^ (k + 1)
  | 0 => by simp only [iterCompose, zero_add, pow_one]; rfl
  | k + 1 => by
    change totalInfluence (fun x => signVal (composeAll g (iterCompose g k) x)) = _
    rw [totalInfluence_composeAll g (iterCompose_isBalanced hg k),
      totalInfluence_iterCompose hg k, ← pow_succ']

/-- Fourier entropy of the `(k + 1)`-fold iterated disjoint composition (in multiplicative form):
`H(g^{(k+1)}) * (I(g) - 1) = H(g) * (I(g) ^ (k + 1) - 1)`. -/
theorem fourierEntropy_iterCompose_mul {g : (ι → Bool) → Bool} (hg : IsBalanced g) :
    ∀ k : ℕ,
      fourierEntropy (fun x => signVal (iterCompose g k x)) *
          (totalInfluence (fun y => signVal (g y)) - 1) =
        fourierEntropy (fun y => signVal (g y)) *
          (totalInfluence (fun y => signVal (g y)) ^ (k + 1) - 1)
  | 0 => by simp only [iterCompose, zero_add, pow_one]; rfl
  | k + 1 => by
    change fourierEntropy (fun x => signVal (composeAll g (iterCompose g k) x)) * _ = _
    rw [fourierEntropy_composeAll g (iterCompose_isBalanced hg k), add_mul, mul_assoc,
      fourierEntropy_iterCompose_mul hg k, pow_succ']
    ring

/-- **O'Donnell-Tan iterated composition ratio identity** [ODonnellWrightZhou2011]
[ODonnellTan2013]: for any balanced Boolean function `g` with `I(g) > 1`, the `(k + 1)`-fold
disjoint iterate satisfies `feiRatio (g^{(k+1)}) = feiAsympRatio g * (1 - (I(g) ^ (k + 1))⁻¹)`. -/
theorem feiRatio_iterCompose {g : (ι → Bool) → Bool} (hg : IsBalanced g)
    (hI : 1 < totalInfluence (fun y => signVal (g y))) (k : ℕ) :
    feiRatio (iterCompose g k) =
      feiAsympRatio g * (1 - (totalInfluence (fun y => signVal (g y)) ^ (k + 1))⁻¹) := by
  have hIpos : 0 < totalInfluence (fun y => signVal (g y)) := by linarith
  have hIpow : totalInfluence (fun y => signVal (g y)) ^ (k + 1) ≠ 0 :=
    ne_of_gt (pow_pos hIpos _)
  have hIsub : totalInfluence (fun y => signVal (g y)) - 1 ≠ 0 := by linarith
  rw [feiRatio, feiAsympRatio, totalInfluence_iterCompose hg k]
  have hH : fourierEntropy (fun x => signVal (iterCompose g k x)) =
      fourierEntropy (fun y => signVal (g y)) *
        (totalInfluence (fun y => signVal (g y)) ^ (k + 1) - 1) /
        (totalInfluence (fun y => signVal (g y)) - 1) := by
    rw [eq_div_iff hIsub]
    exact fourierEntropy_iterCompose_mul hg k
  rw [hH]
  field_simp [hIpow, hIsub]

/-- Explicit `Fin (|ι| ^ (k + 1)) → Bool` repackaging of `iterCompose g k` preserving balance,
monotonicity, and the exact raw FEI ratio. -/
theorem exists_fin_iterCompose {g : (ι → Bool) → Bool} (hg : IsBalanced g) (hm : Monotone g)
    (hI : 1 < totalInfluence (fun y => signVal (g y))) (k : ℕ) :
    ∃ h : (Fin (Fintype.card ι ^ (k + 1)) → Bool) → Bool,
      IsBalanced h ∧ Monotone h ∧
        feiRatio h =
          feiAsympRatio g * (1 - (totalInfluence (fun y => signVal (g y)) ^ (k + 1))⁻¹) := by
  let e : Fin (Fintype.card ι ^ (k + 1)) ≃ IterCoord ι k :=
    (Fintype.equivFinOfCardEq (card_iterCoord (ι := ι) k)).symm
  refine ⟨fun y => iterCompose g k fun j => y (e.symm j),
    isBalanced_comp_arrowCongr e (iterCompose_isBalanced hg k),
    monotone_comp_arrowCongr e (iterCompose_monotone hm k), ?_⟩
  rw [feiRatio_comp_arrowCongr, feiRatio_iterCompose hg hI k]

end ComposeAll

end Cslib.BitString
