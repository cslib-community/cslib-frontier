/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWDesign
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWGenerator
public import CslibFrontier.Computability.Circuit.Arithmetic.RootCircuit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# General-circuit hardness-to-hitting-set and Nisan–Wigderson full-grid domain floors

This module combines the unconditional combinatorial universe and full-grid domain lower bounds for
Nisan–Wigderson designs with the non-uniform Kabanets–Impagliazzo hardness-to-hitting-set theorem
for general arithmetic circuits [KabanetsImpagliazzo2004]:

1. **Unconditional design and full-grid floors:** every `(m, a)`-design of `n` blocks inside a
   finite seed universe `L` with `a < m` satisfies the logarithmic floor `⌈log₂ n⌉ ≤ |L|`
   (`clog_le_card_of_isDesign`), the two-block bound `2 * m - a ≤ |L|`
   (`two_mul_sub_le_card_of_isDesign`), and the Johnson-ratio packing bounds
   (`mul_choose_le_choose_of_isDesign`, `mul_sub_pow_le_sub_pow_of_isDesign`,
   `real_rpow_le_card_of_isDesign`). Across any ring or field, any full grid `T ^ L` of side at
   least `d + 1` has size at least `(d + 1) ^ ⌈log₂ n⌉` (`pow_clog_le_card_piFinset_of_isDesign`,
   `two_pow_mul_le_card_piFinset_of_isDesign`, `pow_clog_le_card_nwDesignGrid`).
2. **General-circuit hybrid argument (`exists_circuit_root_of_generator_vanishing`):** if a
   multilinear polynomial `f` of degree at most `e` in `m` variables is fed through a
   Nisan–Wigderson design `S` of `n` blocks with pairwise intersections at most `a`, and a nonzero
   polynomial `P` of degree at most `d` with a circuit of size at most `s` vanishes at
   `nwGenerator f S`, then `exists_hybrid_of_generator_vanishing` produces a nonzero `Q` in `m + 1`
   variables of degree at most `d * (e + 1)` and circuit size at most `s + n * (2 ^ a * (a + 2))`
   satisfying `Q(y, f(y)) = 0`.
3. **Hardness-to-hitting-set for general circuits
   (`isHittingSet_generatorHittingSet_of_not_hasCircuit`):** in characteristic zero, combining the
   hybrid argument with `exists_circuit_of_root` (parallel to
   `isHittingSet_generatorHittingSet_of_hard` for constant-depth formulas) shows that if `f` has
   no arithmetic circuit of size `kiCost n a s d e`, then `generatorHittingSet f S (d * e)` hits
   every nonzero `n`-variate polynomial of degree at most `d` and circuit size at most `s`.
4. **Permanent hardness to subexponential hitting sets
   (`eventually_isHittingSet_kiHittingSet_of_permanentHard`,
   `frequently_isHittingSet_kiHittingSet_of_not_mem_VP`):** instantiating `f` with the generic
   `m × m` permanent `(permFamily K).poly m` at `m = kiSeed ε s = ⌈s ^ (min ε 1 / 5)⌉₊` and `S`
   with `nwDesign (m * m) n` gives hitting sets of size at most `2 ^ (s ^ ε)` eventually under
   `PermanentHard K` and infinitely often under `permFamily K ∉ VP K`.

## Scope and model conventions

* Arithmetic circuits use `Cslib.Circuits.arithSignature K` (binary `+` and `×`, plus constant
  gates, all counted in `Circuit.size`).
* Only set cardinality (`#(kiHittingSet K ε s n) ≤ 2 ^ (s ^ ε)`) and the black-box hitting
  property (`IsHittingSet`) are formalized; `kiSeed` and `kiHittingSet` are `noncomputable`
  definitions, and uniform Turing/Word-RAM deterministic PIT time complexity is not modeled here.

## Main definitions

* `Cslib.Circuits.Arithmetic.kiCost`: circuit-size threshold required of the hard polynomial.
* `Cslib.Circuits.Arithmetic.PermanentHard`: almost-everywhere superpolynomial arithmetic circuit
  hardness of `permFamily K`.
* `Cslib.Circuits.Arithmetic.kiSeed`, `Cslib.Circuits.Arithmetic.kiHittingSet`: the seed dimension
  `⌈s ^ (min ε 1 / 5)⌉₊` and the Nisan–Wigderson permanent hitting set.

## Main results

* `Cslib.Circuits.Arithmetic.le_two_pow_card_of_injective_blocks`,
  `Cslib.Circuits.Arithmetic.clog_le_card_of_isDesign`: logarithmic universe floor `⌈log₂ n⌉ ≤ |L|`.
* `Cslib.Circuits.Arithmetic.two_mul_sub_le_card_of_isDesign`: two-block bound `2 * m - a ≤ |L|`.
* `Cslib.Circuits.Arithmetic.mul_choose_le_choose_of_isDesign`,
  `Cslib.Circuits.Arithmetic.mul_sub_pow_le_sub_pow_of_isDesign`,
  `Cslib.Circuits.Arithmetic.real_rpow_le_card_of_isDesign`: sharp Johnson-ratio design packing.
* `Cslib.Circuits.Arithmetic.pow_clog_le_card_piFinset_of_isDesign`,
  `Cslib.Circuits.Arithmetic.two_pow_mul_le_card_piFinset_of_isDesign`,
  `Cslib.Circuits.Arithmetic.pow_clog_le_card_nwDesignGrid`: unconditional full-grid domain floor
  across all characteristics and for `nwDesign`.
* `Cslib.Circuits.Arithmetic.exists_circuit_root_of_generator_vanishing`: the hybrid argument for
  general arithmetic circuits.
* `Cslib.Circuits.Arithmetic.isHittingSet_generatorHittingSet_of_not_hasCircuit`: multilinear
  circuit hardness gives a hitting set for bounded-size, bounded-degree circuits.
* `Cslib.Circuits.Arithmetic.degreeOf_permanent_genericMatrix_le`: multilinearity of the generic
  permanent.
* `Cslib.Circuits.Arithmetic.PermanentHard.permFamily_not_mem_VP`: `PermanentHard K` implies
  `permFamily K ∉ VP K`.
* `Cslib.Circuits.Arithmetic.eventually_isHittingSet_kiHittingSet_of_permanentHard`: non-uniform
  black-box hitting-set step after [KabanetsImpagliazzo2004] from `PermanentHard K`.
* `Cslib.Circuits.Arithmetic.frequently_isHittingSet_kiHittingSet_of_not_mem_VP`: infinitely-often
  non-uniform black-box hitting-set step after [KabanetsImpagliazzo2004] from `permFamily K ∉ VP K`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [E. Kaltofen, *Factorization of Polynomials Given by Straight-Line Programs*][Kaltofen1989]
* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
-/

/-! ## Unconditional Nisan–Wigderson design and full-grid domain floors -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset

/-! ### Combinatorial universe lower bounds for designs -/

/-- Any family of `n` pairwise distinct subsets of a finite universe `L` satisfies
`n ≤ 2 ^ Fintype.card L`. -/
theorem le_two_pow_card_of_injective_blocks {L : Type*} [Fintype L] {n : ℕ}
    {S : Fin n → Finset L} (hS : Function.Injective S) :
    n ≤ 2 ^ Fintype.card L := by
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Finset L) :=
    Fintype.card_le_of_injective S hS
  simpa only [Fintype.card_fin, Fintype.card_finset] using hcard

/-- Any family of `n` pairwise distinct subsets of a finite universe `L` satisfies
`Nat.clog 2 n ≤ Fintype.card L`. -/
theorem clog_le_card_of_injective_blocks {L : Type*} [Fintype L] {n : ℕ}
    {S : Fin n → Finset L} (hS : Function.Injective S) :
    Nat.clog 2 n ≤ Fintype.card L :=
  (Nat.clog_le_iff_le_pow one_lt_two).2 (le_two_pow_card_of_injective_blocks hS)

/-- Every `(m, a)`-design with strict overlap bound `a < m` has pairwise distinct blocks. -/
theorem injective_of_isDesign {ι L : Type*} [DecidableEq L] {S : ι → Finset L} {m a : ℕ}
    (hD : IsDesign S m a) (ham : a < m) : Function.Injective S := by
  intro i j hij
  by_contra hne
  have h1 : #(S i ∩ S j) ≤ a := hD.2 i j hne
  rw [hij, inter_self, hD.1 j] at h1
  omega

/-- Every `(m, a)`-design of `n` blocks in `L` with `a < m` satisfies
`Nat.clog 2 n ≤ Fintype.card L`. -/
theorem clog_le_card_of_isDesign {L : Type*} [Fintype L] [DecidableEq L] {n m a : ℕ}
    {S : Fin n → Finset L} (hD : IsDesign S m a) (ham : a < m) :
    Nat.clog 2 n ≤ Fintype.card L :=
  clog_le_card_of_injective_blocks (injective_of_isDesign hD ham)

/-- Every `(m, a)`-design of `n ≥ 2` blocks in `L` with `a ≤ m` satisfies
`2 * m - a ≤ Fintype.card L`. -/
theorem two_mul_sub_le_card_of_isDesign {L : Type*} [Fintype L] [DecidableEq L] {n m a : ℕ}
    {S : Fin n → Finset L} (hD : IsDesign S m a) (hn : 2 ≤ n) :
    2 * m - a ≤ Fintype.card L := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp only [i₀, i₁] at hval
    omega
  have hu : #(S i₀ ∪ S i₁) + #(S i₀ ∩ S i₁) = #(S i₀) + #(S i₁) :=
    card_union_add_card_inter (S i₀) (S i₁)
  have hle : #(S i₀ ∪ S i₁) ≤ Fintype.card L := card_le_univ _
  have hinter : #(S i₀ ∩ S i₁) ≤ a := hD.2 i₀ i₁ hne
  rw [hD.1 i₀, hD.1 i₁] at hu
  omega

/-- **Binomial design packing bound:** for any `(m, a)`-design of `n` blocks in `L`, the
`(a + 1)`-element subsets of distinct blocks are pairwise disjoint, so
`n * Nat.choose m (a + 1) ≤ Nat.choose (Fintype.card L) (a + 1)`. -/
theorem mul_choose_le_choose_of_isDesign {L : Type*} [Fintype L] [DecidableEq L] {n m a : ℕ}
    {S : Fin n → Finset L} (hD : IsDesign S m a) :
    n * Nat.choose m (a + 1) ≤ Nat.choose (Fintype.card L) (a + 1) := by
  have hdisj :
      Set.PairwiseDisjoint (univ : Finset (Fin n)) fun i => (S i).powersetCard (a + 1) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTi hTj
    rw [mem_powersetCard] at hTi hTj
    have hsub : T ⊆ S i ∩ S j := subset_inter hTi.1 hTj.1
    have hcard : a + 1 ≤ #(S i ∩ S j) := hTi.2 ▸ card_le_card hsub
    have hinter : #(S i ∩ S j) ≤ a := hD.2 i j hij
    omega
  have hsub :
      (univ : Finset (Fin n)).biUnion (fun i => (S i).powersetCard (a + 1)) ⊆
        (univ : Finset L).powersetCard (a + 1) := by
    intro T hT
    rw [mem_biUnion] at hT
    obtain ⟨i, -, hi⟩ := hT
    rw [mem_powersetCard] at hi ⊢
    exact ⟨subset_univ T, hi.2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj, card_powersetCard, card_univ] at hcard
  have hsum :
      ∑ i : Fin n, #((S i).powersetCard (a + 1)) = n * Nat.choose m (a + 1) := by
    have hterm : ∀ i : Fin n, #((S i).powersetCard (a + 1)) = Nat.choose m (a + 1) := fun i => by
      rw [card_powersetCard, hD.1 i]
    simp only [hterm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact hsum ▸ hcard

/-- Descending factorial as a product over `Finset.range k`. -/
private theorem descFactorial_eq_prod_range (u k : ℕ) :
    u.descFactorial k = ∏ j ∈ range k, (u - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, ih, mul_comm]

/-- Single-factor Johnson ratio inequality: for `j ≤ a < m ≤ u`,
`(u - j) * (m - a) ≤ (u - a) * (m - j)`. -/
private theorem sub_mul_sub_le_of_le {u m a j : ℕ} (hja : j ≤ a) (ham : a < m) (hmu : m ≤ u) :
    (u - j) * (m - a) ≤ (u - a) * (m - j) := by
  zify [show j ≤ u by omega, show a ≤ m by omega, show a ≤ u by omega, show j ≤ m by omega]
  nlinarith

/-- Product Johnson ratio inequality on descending factorials: for `a < m ≤ u`,
`u.descFactorial (a + 1) * (m - a) ^ (a + 1) ≤ (u - a) ^ (a + 1) * m.descFactorial (a + 1)`. -/
private theorem descFactorial_mul_pow_le {u m a : ℕ} (ham : a < m) (hmu : m ≤ u) :
    u.descFactorial (a + 1) * (m - a) ^ (a + 1) ≤
      (u - a) ^ (a + 1) * m.descFactorial (a + 1) := by
  rw [descFactorial_eq_prod_range u (a + 1), descFactorial_eq_prod_range m (a + 1)]
  have hpow1 : (m - a) ^ (a + 1) = ∏ _j ∈ range (a + 1), (m - a) := by
    rw [prod_const, card_range]
  have hpow2 : (u - a) ^ (a + 1) = ∏ _j ∈ range (a + 1), (u - a) := by
    rw [prod_const, card_range]
  rw [hpow1, hpow2, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod fun j hj => ?_
  exact sub_mul_sub_le_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj)) ham hmu

/-- **Sharp Johnson-ratio design packing inequality (exact integer form):** for any `(m, a)`-design
of `n ≥ 1` blocks in `L` with `a < m`,
`n * (m - a) ^ (a + 1) ≤ (Fintype.card L - a) ^ (a + 1)`. -/
theorem mul_sub_pow_le_sub_pow_of_isDesign {L : Type*} [Fintype L] [DecidableEq L] {n m a : ℕ}
    {S : Fin n → Finset L} (hD : IsDesign S m a) (hn : 1 ≤ n) (ham : a < m) :
    n * (m - a) ^ (a + 1) ≤ (Fintype.card L - a) ^ (a + 1) := by
  have hmU : m ≤ Fintype.card L := by
    let i₀ : Fin n := ⟨0, by omega⟩
    exact hD.1 i₀ ▸ card_le_univ (S i₀)
  have hchoose := mul_choose_le_choose_of_isDesign hD
  have hdesc : n * m.descFactorial (a + 1) ≤ (Fintype.card L).descFactorial (a + 1) := by
    have hmul := Nat.mul_le_mul_left (a + 1).factorial hchoose
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    linarith
  have hpos : 0 < m.descFactorial (a + 1) :=
    Nat.descFactorial_pos.2 ham
  have hprod :
      (n * (m - a) ^ (a + 1)) * m.descFactorial (a + 1) ≤
        (Fintype.card L - a) ^ (a + 1) * m.descFactorial (a + 1) := by
    calc
      (n * (m - a) ^ (a + 1)) * m.descFactorial (a + 1)
          = (n * m.descFactorial (a + 1)) * (m - a) ^ (a + 1) := by ring
      _ ≤ (Fintype.card L).descFactorial (a + 1) * (m - a) ^ (a + 1) :=
          Nat.mul_le_mul_right _ hdesc
      _ ≤ (Fintype.card L - a) ^ (a + 1) * m.descFactorial (a + 1) :=
          descFactorial_mul_pow_le ham hmU
  exact Nat.le_of_mul_le_mul_right hprod hpos

/-- **Sharp Johnson-ratio design packing inequality (real `n ^ (1 / (a + 1))` form):** for any
`(m, a)`-design of `n ≥ 1` blocks in `L` with `a < m`,
`(a : ℝ) + ((m - a : ℕ) : ℝ) * (n : ℝ) ^ (1 / (a + 1 : ℝ)) ≤ Fintype.card L`. -/
theorem real_rpow_le_card_of_isDesign {L : Type*} [Fintype L] [DecidableEq L] {n m a : ℕ}
    {S : Fin n → Finset L} (hD : IsDesign S m a) (hn : 1 ≤ n) (ham : a < m) :
    (a : ℝ) + ((m - a : ℕ) : ℝ) * (n : ℝ) ^ ((1 : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      (Fintype.card L : ℝ) := by
  have hmU : m ≤ Fintype.card L := by
    let i₀ : Fin n := ⟨0, by omega⟩
    exact hD.1 i₀ ▸ card_le_univ (S i₀)
  have haU : a ≤ Fintype.card L := ham.le.trans hmU
  have hnat : ((n * (m - a) ^ (a + 1) : ℕ) : ℝ) ≤ (((Fintype.card L - a) ^ (a + 1) : ℕ) : ℝ) := by
    exact_mod_cast mul_sub_pow_le_sub_pow_of_isDesign hD hn ham
  push_cast at hnat
  have he : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  have hinv : (0 : ℝ) ≤ (1 : ℝ) / ((a + 1 : ℕ) : ℝ) := by positivity
  have hma_nonneg : (0 : ℝ) ≤ ((m - a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hUa_nonneg : (0 : ℝ) ≤ ((Fintype.card L - a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrpow := Real.rpow_le_rpow (by positivity) hnat hinv
  rw [Real.mul_rpow (Nat.cast_nonneg n) (pow_nonneg hma_nonneg (a + 1)),
    ← Real.rpow_natCast ((m - a : ℕ) : ℝ) (a + 1),
    ← Real.rpow_natCast ((Fintype.card L - a : ℕ) : ℝ) (a + 1),
    ← Real.rpow_mul hma_nonneg, ← Real.rpow_mul hUa_nonneg,
    mul_one_div_cancel he.ne', Real.rpow_one, Real.rpow_one] at hrpow
  have hsub : ((Fintype.card L - a : ℕ) : ℝ) = (Fintype.card L : ℝ) - (a : ℝ) :=
    Nat.cast_sub haU
  linarith

/-! ### Unconditional full-grid hitting-set domain floor across all characteristics -/

/-- **Unconditional full-grid domain floor across all characteristics:** for any `(m, a)`-design
of `n` block embeddings `S : Fin n → (Fin m ↪ L)` with `a < m` and any evaluation grid
`T : Finset K` with `d * e + 1 ≤ #T` (`1 ≤ e`), the full-grid domain `T ^ L` (matching
`generatorHittingSet`) has cardinality at least `(d + 1) ^ Nat.clog 2 n`, regardless of the seed
polynomial's complexity. -/
theorem pow_clog_le_card_piFinset_of_isDesign {K L : Type*} [Fintype L] [DecidableEq L]
    {n m a d e : ℕ} {S : Fin n → (Fin m ↪ L)}
    (hD : IsDesign (fun i => univ.map (S i)) m a) (ham : a < m) (he : 1 ≤ e)
    (T : Finset K) (hT : d * e + 1 ≤ #T) :
    (d + 1) ^ Nat.clog 2 n ≤ #(Fintype.piFinset fun _ : L => T) := by
  rw [Fintype.card_piFinset, prod_const, card_univ]
  have hdT : d + 1 ≤ #T := by
    have : d ≤ d * e := Nat.le_mul_of_pos_right d he
    omega
  have hL : Nat.clog 2 n ≤ Fintype.card L := clog_le_card_of_isDesign hD ham
  exact (Nat.pow_le_pow_left hdT _).trans (Nat.pow_le_pow_right (by omega) hL)

/-- **Quasipolynomial `2 ^ (k * r)` full-grid floor:** if `2 ^ k ≤ d + 1` and `2 ^ r ≤ n`, any
full-grid domain `T ^ L` over an `(m, a)`-design with `a < m`, `1 ≤ e`, and `d * e + 1 ≤ #T` has
cardinality at least `2 ^ (k * r)` (specializing to `2 ^ Ω(γ (log₂ n)²)` when `d ≥ n ^ γ`). -/
theorem two_pow_mul_le_card_piFinset_of_isDesign {K L : Type*} [Fintype L] [DecidableEq L]
    {n m a d e k r : ℕ} {S : Fin n → (Fin m ↪ L)}
    (hD : IsDesign (fun i => univ.map (S i)) m a) (ham : a < m) (he : 1 ≤ e)
    (hk : 2 ^ k ≤ d + 1) (hr : 2 ^ r ≤ n)
    (T : Finset K) (hT : d * e + 1 ≤ #T) :
    2 ^ (k * r) ≤ #(Fintype.piFinset fun _ : L => T) := by
  have hr_clog : r ≤ Nat.clog 2 n := by
    have h1 : 2 ^ r ≤ 2 ^ Nat.clog 2 n := hr.trans (Nat.le_pow_clog one_lt_two n)
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 h1
  calc
    2 ^ (k * r) = (2 ^ k) ^ r := by rw [pow_mul]
    _ ≤ (d + 1) ^ r := Nat.pow_le_pow_left hk r
    _ ≤ (d + 1) ^ Nat.clog 2 n := Nat.pow_le_pow_right (Nat.succ_pos d) hr_clog
    _ ≤ #(Fintype.piFinset fun _ : L => T) :=
        pow_clog_le_card_piFinset_of_isDesign hD ham he T hT

/-- Specialization of the full-grid domain floor to the library's explicit prime-field
Nisan–Wigderson design `nwDesign m n` whenever `Nat.log 2 n < m`. -/
theorem pow_clog_le_card_nwDesignGrid {K : Type*} {n m d e : ℕ}
    (hm : Nat.log 2 n < m) (he : 1 ≤ e) (T : Finset K) (hT : d * e + 1 ≤ #T) :
    (d + 1) ^ Nat.clog 2 n ≤ #(Fintype.piFinset fun _ : DesignUniverse m => T) :=
  pow_clog_le_card_piFinset_of_isDesign (isDesign_nwDesign m n) hm he T hT

end Cslib.Circuits.Arithmetic

end

/-! ## General-circuit hardness-to-hitting-set and permanent hitting sets -/

public section

namespace Cslib.Circuits.Arithmetic

open Filter Finset MvPolynomial

universe u

/-- The circuit-size bound that the multilinear seed polynomial must exceed in
`isHittingSet_generatorHittingSet_of_not_hasCircuit`, for `n` blocks of pairwise overlap at most
`a`, target circuits of size `s` and degree `d`, and seed degree at most `e`. -/
@[expose] def kiCost (n a s d e : ℕ) : ℕ :=
  (s + n * (2 ^ a * (a + 2)) + d * (e + 1) + 2) ^ 18

/-! ### General-circuit hybrid argument and hitting sets from multilinear hardness -/

/-- **The Kabanets–Impagliazzo hybrid argument for general arithmetic circuits**
[KabanetsImpagliazzo2004]. If `f` is multilinear of total degree at most `e`, any two blocks of `S`
share at most `a` seed variables, and a nonzero polynomial `P` of total degree at most `d` with a
circuit of size at most `s` vanishes at `nwGenerator f S`, then there is a nonzero polynomial `Q`
in `m + 1` variables of total degree at most `d * (e + 1)` and circuit size at most
`s + n * (2 ^ a * (a + 2))` that vanishes when `f` is substituted for its last variable. -/
theorem exists_circuit_root_of_generator_vanishing {K : Type u} [Field K] [Infinite K]
    {L : Type*} [DecidableEq L] {m n a s d e : ℕ}
    {f : MvPolynomial (Fin m) K} (hmul : ∀ i, f.degreeOf i ≤ 1) (he : f.totalDegree ≤ e)
    {S : Fin n → (Fin m ↪ L)} (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    {P : MvPolynomial (Fin n) K} (hP0 : P ≠ 0) (hP : HasCircuit P s) (hd : P.totalDegree ≤ d)
    (hvan : aeval (nwGenerator f S) P = 0) :
    ∃ Q : MvPolynomial (Fin (m + 1)) K,
      Q ≠ 0 ∧ HasCircuit Q (s + n * (2 ^ a * (a + 2))) ∧
      Q.totalDegree ≤ d * (e + 1) ∧ aeval (Fin.lastCases f X) Q = 0 := by
  obtain ⟨G, hne, hroot, hG⟩ := exists_hybrid_of_generator_vanishing hmul hS hP0 hvan
  refine ⟨aeval G P, hne, hP.aeval G fun j => ?_, ?_, hroot⟩
  · rcases (hG j).2 with ⟨h1, h2⟩ | ⟨x, hx⟩ | ⟨c, hc⟩
    · exact HasCircuit.ofSparse (G j) h1 h2 Nat.one_le_two_pow
    · exact hx ▸ (HasCircuit.X x).mono (Nat.zero_le _)
    · exact hc ▸ (HasCircuit.C c).mono (Nat.mul_pos (Nat.two_pow_pos a) (Nat.succ_pos _))
  · exact (totalDegree_aeval_le_mul (fun j => (hG j).1.trans (Nat.succ_le_succ he)) P).trans
      (Nat.mul_le_mul_right (e + 1) hd)

/-- **Hardness of a multilinear polynomial gives hitting sets for general arithmetic circuits**
(black-box generator hitting-set step after [KabanetsImpagliazzo2004]). Over a field `K` of
characteristic zero, if a multilinear polynomial `f` of total degree at most `e` has no circuit of
size `kiCost n a s d e`, and the blocks of `S` pairwise share at most `a` seed variables, then
`generatorHittingSet f S (d * e)` hits every nonzero polynomial in `n` variables of total degree at
most `d` with a circuit of size at most `s`. -/
theorem isHittingSet_generatorHittingSet_of_not_hasCircuit {K : Type u} [Field K] [CharZero K]
    {L : Type*} [Fintype L] [DecidableEq L] {m n a s d e : ℕ}
    {f : MvPolynomial (Fin m) K} (hmul : ∀ i, f.degreeOf i ≤ 1) (he : f.totalDegree ≤ e)
    {S : Fin n → (Fin m ↪ L)} (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    (hf : ¬ HasCircuit f (kiCost n a s d e)) :
    IsHittingSet (generatorHittingSet f S (d * e))
      {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ d} := by
  rintro P ⟨hPc, hd⟩ hP0
  by_cases hvan : aeval (nwGenerator f S) P = 0
  · exfalso
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    obtain ⟨Q, hQ0, hQc, hQd, hroot⟩ :=
      exists_circuit_root_of_generator_vanishing hmul he hS hP0 hPc hd hvan
    exact hf (exists_circuit_of_root hQ0 hQc hQd hroot)
  · exact exists_mem_generatorHittingSet_of_aeval_ne_zero he hd hvan

/-! ### Permanent multilinearity and superpolynomial hardness -/

/-- Every entry variable has degree at most `1` in the generic `m × m` permanent. -/
theorem degreeOf_permanent_genericMatrix_le {K : Type u} [CommSemiring K]
    (m : ℕ) (k : Fin (m * m)) :
    ((genericMatrix K m).permanent).degreeOf k ≤ 1 := by
  classical
  rcases subsingleton_or_nontrivial K with hsub | _
  · simp [Subsingleton.elim ((genericMatrix K m).permanent) 0]
  rw [Matrix.permanent]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (degreeOf_prod_le _ _ _).trans ?_
  simp only [genericMatrix, Matrix.of_apply, degreeOf_X, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact (Prod.ext_iff.1 (finProdFinEquiv.injective (hi.symm.trans hj))).2

/-- **Almost-everywhere superpolynomial circuit hardness of the permanent** over `K`: for every
exponent `C`, for all sufficiently large `m`, the generic `m × m` permanent `(permFamily K).poly m`
has no arithmetic circuit over `K` with at most `m ^ C` gates.

This strengthens `permFamily K ∉ VP K` (`PermanentHard.permFamily_not_mem_VP`), which requires
exceeding `m ^ C` infinitely often (`∃ᶠ m`), to an eventual lower bound (`∀ᶠ m in atTop`). -/
@[expose] def PermanentHard (K : Type u) [CommSemiring K] : Prop :=
  ∀ C : ℕ, ∀ᶠ m in atTop, ¬ HasCircuit ((permFamily K).poly m) (m ^ C)

/-- Almost-everywhere superpolynomial hardness of `permFamily K` implies `permFamily K ∉ VP K`. -/
theorem PermanentHard.permFamily_not_mem_VP {K : Type u} [CommSemiring K]
    (hP : PermanentHard K) : permFamily K ∉ VP K := by
  rintro ⟨-, c, ⟨C, hC⟩, hpoly⟩
  obtain ⟨m, hmC, hmH⟩ := (hC.and (hP C)).exists
  exact hmH ⟨c m, hpoly m, hmC⟩

private theorem frequently_not_hasCircuit_of_not_mem_VP {K : Type u} [CommRing K]
    (hVP : permFamily K ∉ VP K) (C : ℕ) :
    ∃ᶠ m in atTop, ¬ HasCircuit ((permFamily K).poly m) (m ^ C) := by
  by_contra h
  rw [Filter.not_frequently] at h
  simp only [not_not] at h
  have hex (m : ℕ) : ∃ c : Circuit (arithSignature K) ((permFamily K).vars m) 1,
      c.polynomial 0 = (permFamily K).poly m ∧
      (HasCircuit ((permFamily K).poly m) (m ^ C) → c.size ≤ m ^ C) := by
    by_cases hm : HasCircuit ((permFamily K).poly m) (m ^ C)
    · obtain ⟨c, hc, hs⟩ := hm
      exact ⟨c, hc, fun _ => hs⟩
    · set q := (permFamily K).poly m
      obtain ⟨c, hc, -⟩ :=
        HasCircuit.ofSparse q (le_max_right 1 #q.support) le_rfl (le_max_left 1 _)
      exact ⟨c, hc, fun hm' => (hm hm').elim⟩
  choose c hpoly hsize using hex
  exact hVP ⟨isPFamily_permFamily, c, ⟨C, h.mono fun m hm => hsize m hm⟩, hpoly⟩

/-! ### Permanent Nisan–Wigderson hitting set and asymptotic parameter bounds -/

/-- The permanent dimension `m = ⌈s ^ (min ε 1 / 5)⌉₊` used by `kiHittingSet`. -/
@[expose] noncomputable def kiSeed (ε : ℝ) (s : ℕ) : ℕ :=
  ⌈(s : ℝ) ^ (min ε 1 / 5)⌉₊

/-- The **Kabanets–Impagliazzo hitting set** [KabanetsImpagliazzo2004]: the values of the
Nisan–Wigderson generator built from the generic `m × m` permanent (`m = kiSeed ε s`) and the
prime-field Reed–Solomon design `nwDesign (m * m) n`, evaluated on the grid `{0, …, s * m} ^ L`. -/
@[expose] noncomputable def kiHittingSet (K : Type u) [CommRing K] (ε : ℝ) (s n : ℕ) :
    Finset (Fin n → K) :=
  generatorHittingSet ((permFamily K).poly (kiSeed ε s))
    (nwDesign (kiSeed ε s * kiSeed ε s) n) (s * kiSeed ε s)

private theorem kiDelta_pos {ε : ℝ} (hε : 0 < ε) : 0 < min ε 1 / 5 := by
  have := lt_min hε one_pos
  positivity

private theorem rpow_le_kiSeed (ε : ℝ) (s : ℕ) : (s : ℝ) ^ (min ε 1 / 5) ≤ kiSeed ε s :=
  Nat.le_ceil _

private theorem kiSeed_lt (ε : ℝ) (s : ℕ) : (kiSeed ε s : ℝ) < (s : ℝ) ^ (min ε 1 / 5) + 1 :=
  Nat.ceil_lt_add_one (by positivity)

private theorem kiSeed_le {ε : ℝ} {s : ℕ} (hs : 1 ≤ s) : kiSeed ε s ≤ s := by
  refine Nat.ceil_le.2 ?_
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hmin : min ε 1 ≤ 1 := min_le_right ε 1
  real_log

private theorem tendsto_kiSeed {ε : ℝ} (hε : 0 < ε) : Tendsto (kiSeed ε) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h := ((tendsto_rpow_atTop (kiDelta_pos hε)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (b : ℝ)
  filter_upwards [h] with s hs
  exact_mod_cast hs.trans (rpow_le_kiSeed ε s)

private theorem nw_hybrid_term_le {n s : ℕ} (hn : n ≤ s) :
    n * (2 ^ Nat.log 2 n * (Nat.log 2 n + 2)) ≤ s * s * (s + 2) := by
  have h2 : n * 2 ^ Nat.log 2 n ≤ s * s := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · exact Nat.mul_le_mul hn ((Nat.pow_log_le_self 2 hn0.ne').trans hn)
  have hlog : Nat.log 2 n + 2 ≤ s + 2 := by
    have := Nat.log_le_self 2 n
    omega
  rw [← mul_assoc]
  exact Nat.mul_le_mul h2 hlog

private theorem kiCost_le {n s m : ℕ} (hn : n ≤ s) (hm : m ≤ s) (hs : 8 ≤ s) :
    kiCost n (Nat.log 2 n) s s m ≤ s ^ 72 := by
  rw [kiCost, show (72 : ℕ) = 4 * 18 by rfl, pow_mul]
  refine Nat.pow_le_pow_left ?_ 18
  have h3 := nw_hybrid_term_le hn
  have h4 : s * (m + 1) ≤ s * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : s + s * s * (s + 2) + s * (s + 1) + 2 ≤ s ^ 4 := by
    have : 8 * (s * s * s) ≤ s * (s * s * s) := Nat.mul_le_mul_right _ hs
    nlinarith
  omega

private theorem pow_le_kiSeed_pow {ε : ℝ} (hε : 0 < ε) (A : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    s ^ A ≤ kiSeed ε s ^ ⌈(A : ℝ) / (min ε 1 / 5)⌉₊ := by
  set δ := min ε 1 / 5
  have hδ : 0 < δ := kiDelta_pos hε
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hC : (A : ℝ) ≤ δ * ⌈(A : ℝ) / δ⌉₊ := by
    have := Nat.le_ceil ((A : ℝ) / δ)
    rw [div_le_iff₀ hδ] at this
    linarith
  have key : (s : ℝ) ^ (A : ℕ) ≤ (kiSeed ε s : ℝ) ^ ⌈(A : ℝ) / δ⌉₊ := by
    have hki : (0 : ℝ) < kiSeed ε s := lt_of_lt_of_le (by positivity) (rpow_le_kiSeed ε s)
    real_log [δ, hC, rpow_le_kiSeed ε s]
  exact_mod_cast key

private theorem card_designUniverse_sq_le (m : ℕ) :
    Fintype.card (DesignUniverse (m * m)) ≤ 4 * (m + 1) ^ 4 := by
  refine (card_designUniverse_le (m * m)).trans ?_
  nlinarith

private theorem grid_exp_le {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs2 : 2 ≤ s)
    (hlogx : Real.log (s : ℝ) ≤ Real.log 2 / 1000 * (s : ℝ) ^ (min ε 1 / 5)) :
    ((4 * (kiSeed ε s + 1) ^ 4 : ℕ) : ℝ) * Real.log ((s * kiSeed ε s + 1 : ℕ) : ℝ) ≤
      Real.log 2 * (s : ℝ) ^ ε := by
  set δ := min ε 1 / 5
  set m := kiSeed ε s
  set x : ℝ := (s : ℝ)
  set u : ℝ := x ^ δ with hudef
  have hδ : 0 < δ := kiDelta_pos hε
  have hx1 : (1 : ℝ) ≤ x := by simp only [x]; exact_mod_cast (by omega : 1 ≤ s)
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 hδ.le
  have hy : ((s * m + 1 : ℕ) : ℝ) ≤ x ^ 3 := by
    have hms : m ≤ s := kiSeed_le (by omega)
    have : s * m + 1 ≤ s ^ 3 := by
      have : s * m ≤ s * s := Nat.mul_le_mul_left _ hms
      have : 2 * (s * s) ≤ s * (s * s) := Nat.mul_le_mul_right _ hs2
      nlinarith
    simp only [x]
    exact_mod_cast this
  have hlogy : Real.log ((s * m + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by real_log [hy]
  have hN : ((4 * (m + 1) ^ 4 : ℕ) : ℝ) ≤ 324 * u ^ 4 := by
    have : (m : ℝ) + 1 ≤ 3 * u := by linarith [kiSeed_lt ε s]
    calc ((4 * (m + 1) ^ 4 : ℕ) : ℝ) = 4 * ((m : ℝ) + 1) ^ 4 := by push_cast; rfl
      _ ≤ 4 * (3 * u) ^ 4 := by gcongr
      _ = 324 * u ^ 4 := by ring
  have hu5 : u ^ 5 ≤ x ^ ε := by
    have hmin : min ε 1 ≤ ε := min_le_left ε 1
    real_log [u, δ]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl0 : 0 ≤ Real.log ((s * m + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (s * m))
  calc ((4 * (m + 1) ^ 4 : ℕ) : ℝ) * Real.log ((s * m + 1 : ℕ) : ℝ)
      ≤ 324 * u ^ 4 * (3 * (Real.log 2 / 1000 * u)) := by
        gcongr
        exact hlogy.trans (by gcongr)
    _ = 972 / 1000 * Real.log 2 * u ^ 5 := by ring
    _ ≤ Real.log 2 * x ^ ε := by
        have : 0 ≤ u ^ 5 := by positivity
        nlinarith

private theorem eventually_grid_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      ((s * kiSeed ε s + 1 : ℕ) : ℝ) ^ (4 * (kiSeed ε s + 1) ^ 4) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_log_le_mul_rpow (kiDelta_pos hε)
        (by have := Real.log_pos one_lt_two; positivity : (0 : ℝ) < Real.log 2 / 1000)),
    eventually_ge_atTop 2] with s hlogx hs2
  real_log [grid_exp_le hε hs2 hlogx]

private theorem isHittingSet_and_card_kiHittingSet {K : Type u} [Field K] [CharZero K]
    {ε : ℝ} (hε : 0 < ε) {s : ℕ} (hs8 : 8 ≤ s)
    (hgrid : ((s * kiSeed ε s + 1 : ℕ) : ℝ) ^ (4 * (kiSeed ε s + 1) ^ 4) ≤ 2 ^ ((s : ℝ) ^ ε))
    (hhard : ¬ HasCircuit ((permFamily K).poly (kiSeed ε s))
      (kiSeed ε s ^ ⌈(72 : ℝ) / (min ε 1 / 5)⌉₊))
    {n : ℕ} (hn : n ≤ s) :
    IsHittingSet (kiHittingSet K ε s n)
      {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ s} ∧
      (#(kiHittingSet K ε s n) : ℝ) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  set m := kiSeed ε s
  refine ⟨isHittingSet_generatorHittingSet_of_not_hasCircuit
    (degreeOf_permanent_genericMatrix_le m) (totalDegree_permanent_genericMatrix_le m)
    (isDesign_nwDesign (m * m) n).2 (fun hc => hhard (hc.mono ?_)), ?_⟩
  · exact (kiCost_le hn (kiSeed_le (by omega)) hs8).trans (pow_le_kiSeed_pow hε 72 (by omega))
  · calc (#(kiHittingSet K ε s n) : ℝ)
        ≤ (((s * m + 1) ^ Fintype.card (DesignUniverse (m * m)) : ℕ) : ℝ) := by
          exact_mod_cast card_generatorHittingSet_le _ _ _
      _ ≤ ((s * m + 1 : ℕ) : ℝ) ^ (4 * (m + 1) ^ 4) := by
          push_cast
          exact pow_le_pow_right₀ (by norm_cast; omega) (card_designUniverse_sq_le m)
      _ ≤ 2 ^ ((s : ℝ) ^ ε) := hgrid

private theorem rpow_add_one_le {a r : ℝ} (ha1 : 1 ≤ a) (hr2 : 2 ≤ r) :
    a ^ r + 1 ≤ (a + 1) ^ r := by
  have ha0 : 0 < a := by linarith
  have hmul : a ^ r * (((a + 1) / a) ^ 2) ≤ (a + 1) ^ r := by real_log [show a ≤ a + 1 by linarith]
  have ha2_le : a ^ 2 ≤ a ^ r := by real_log
  have hident : a ^ r * (((a + 1) / a) ^ 2) = a ^ r + (a ^ r / a ^ 2) * (2 * a + 1) := by
    field_simp [ha0.ne']
    ring
  have hquot1 : 1 ≤ a ^ r / a ^ 2 := (one_le_div (by positivity)).2 ha2_le
  have h3 : 1 ≤ (a ^ r / a ^ 2) * (2 * a + 1) := by nlinarith
  linarith

private theorem exists_kiSeed_eq {ε : ℝ} (hε : 0 < ε) {S₁ m : ℕ} (hm2 : 2 ≤ m)
    (hmS : kiSeed ε S₁ < m) : ∃ s ≥ S₁, kiSeed ε s = m := by
  set δ := min ε 1 / 5
  have hδ : 0 < δ := kiDelta_pos hε
  have hδ5 : δ ≤ 1 / 5 := div_le_div_of_nonneg_right (min_le_right ε 1) (by norm_num)
  set r := δ⁻¹
  have hr2 : (2 : ℝ) ≤ r := by
    have hr5 : (5 : ℝ) ≤ r := by
      rw [show (5 : ℝ) = (1 / 5 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hδ hδ5
    linarith
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by simp only [a]; exact_mod_cast (by omega : 1 ≤ m - 1)
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have ham : a + 1 = (m : ℝ) := by
    simp only [a]
    exact_mod_cast (show m - 1 + 1 = m by omega)
  let s : ℕ := ⌊a ^ r⌋₊ + 1
  have hs_gt : a ^ r < (s : ℝ) := by
    simp only [s, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (a ^ r)
  have hs_le : (s : ℝ) ≤ (a + 1) ^ r := by
    have hfl : (⌊a ^ r⌋₊ : ℝ) ≤ a ^ r := Nat.floor_le (by positivity)
    have hgap := rpow_add_one_le ha1 hr2
    simp only [s, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨s, ?_, ?_⟩
  · have hS_le_a : (S₁ : ℝ) ^ δ ≤ a := by
      have hm1 : kiSeed ε S₁ ≤ m - 1 := by omega
      exact (rpow_le_kiSeed ε S₁).trans (by simp only [a]; exact_mod_cast hm1)
    have hS_le_ar : (S₁ : ℝ) ≤ a ^ r := by
      rcases Nat.eq_zero_or_pos S₁ with rfl | hS1
      · simp only [Nat.cast_zero]; positivity
      · real_log [r, hS_le_a]
    have hlt : (S₁ : ℝ) < (s : ℝ) := hS_le_ar.trans_lt hs_gt
    exact le_of_lt (by exact_mod_cast hlt)
  · rw [kiSeed, Nat.ceil_eq_iff (by omega)]
    have hs_pos : (0 : ℝ) < s := by positivity
    constructor
    · change a < (s : ℝ) ^ δ
      real_log [r, hs_gt]
    · rw [← ham]
      real_log [r, δ, hs_le]

/-! ### Main Kabanets–Impagliazzo permanent-to-hitting-set theorems -/

/-- **Non-uniform black-box hitting-set step from `PermanentHard K`** after
[KabanetsImpagliazzo2004] (leaving uniform deterministic `DTIME` PIT open). Over a field `K` of
characteristic zero, if `PermanentHard K` holds, then for every `ε > 0` and all sufficiently large
`s`, `kiHittingSet K ε s n` has at most `2 ^ (s ^ ε)` points and hits every nonzero polynomial in
`n ≤ s` variables of total degree at most `s` computed by an arithmetic circuit with at most `s`
gates. -/
theorem eventually_isHittingSet_kiHittingSet_of_permanentHard {K : Type u} [Field K] [CharZero K]
    (hP : PermanentHard K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ n ≤ s,
      IsHittingSet (kiHittingSet K ε s n)
        {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ s} ∧
      (#(kiHittingSet K ε s n) : ℝ) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  have hhard := (tendsto_kiSeed hε).eventually (hP ⌈(72 : ℝ) / (min ε 1 / 5)⌉₊)
  filter_upwards [hhard, eventually_grid_le hε, eventually_ge_atTop 8] with s hs hgrid hs8 n hn
  exact isHittingSet_and_card_kiHittingSet hε hs8 hgrid hs hn

/-- **Infinitely-often non-uniform black-box hitting-set step from `permFamily K ∉ VP K`** after
[KabanetsImpagliazzo2004] (leaving uniform deterministic `DTIME` PIT open). Over a field `K` of
characteristic zero, if `permFamily K ∉ VP K`, then for every `ε > 0` there are infinitely many `s`
such that for every `n ≤ s`, `kiHittingSet K ε s n` has at most `2 ^ (s ^ ε)` points and hits every
nonzero polynomial in `n` variables of total degree at most `s` computed by an arithmetic circuit
with at most `s` gates. -/
theorem frequently_isHittingSet_kiHittingSet_of_not_mem_VP {K : Type u} [Field K] [CharZero K]
    (hVP : permFamily K ∉ VP K) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ s : ℕ in atTop, ∀ n ≤ s,
      IsHittingSet (kiHittingSet K ε s n)
        {P : MvPolynomial (Fin n) K | HasCircuit P s ∧ P.totalDegree ≤ s} ∧
      (#(kiHittingSet K ε s n) : ℝ) ≤ 2 ^ ((s : ℝ) ^ ε) := by
  have hfreq := frequently_not_hasCircuit_of_not_mem_VP hVP ⌈(72 : ℝ) / (min ε 1 / 5)⌉₊
  obtain ⟨Sgrid, hSgrid⟩ := eventually_atTop.1 (eventually_grid_le hε)
  rw [frequently_atTop] at hfreq ⊢
  intro S₀
  set S₁ := max (max S₀ Sgrid) 8
  obtain ⟨m, hm, hhard⟩ := hfreq (max 2 (kiSeed ε S₁ + 1))
  obtain ⟨s, hsS₁, hsm⟩ := exists_kiSeed_eq hε (le_of_max_le_left hm) (le_of_max_le_right hm)
  refine ⟨s, (le_max_left S₀ Sgrid).trans ((le_max_left _ 8).trans hsS₁), fun n hn => ?_⟩
  exact isHittingSet_and_card_kiHittingSet hε ((le_max_right _ 8).trans hsS₁)
    (hSgrid s ((le_max_right S₀ Sgrid).trans ((le_max_left _ 8).trans hsS₁)))
    (hsm.symm ▸ hhard) hn

end Cslib.Circuits.Arithmetic

end
