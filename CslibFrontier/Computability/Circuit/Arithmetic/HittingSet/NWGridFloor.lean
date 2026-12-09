/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWDesign
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NWGenerator
public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Nisan–Wigderson Design and Full-Grid Hitting-Set Domain Floors

Every `(m, a)`-design of `n` blocks inside a finite seed universe `L` with `a < m` satisfies three
elementary combinatorial lower bounds on `|L|`, independently of the polynomial evaluated on its
blocks or the ambient field characteristic:

1. **Logarithmic universe floor (`clog_le_card_of_isDesign`):** distinct blocks inject `Fin n` into
   `Finset L`, so `n ≤ 2 ^ |L|` and `⌈log₂ n⌉ ≤ |L|`.
2. **Two-block overlap floor (`two_mul_sub_le_card_of_isDesign`):** for `n ≥ 2` and `a ≤ m`, the
   union of two distinct blocks forces `2 * m - a ≤ |L|`.
3. **Sharp Johnson-ratio design packing (`mul_choose_le_choose_of_isDesign`,
   `mul_sub_pow_le_sub_pow_of_isDesign`, `real_rpow_le_card_of_isDesign`):** the `(a + 1)`-element
   subsets of distinct blocks are pairwise disjoint, giving
   `n * choose m (a + 1) ≤ choose |L| (a + 1)` and, via
   `(U - j) * (m - a) ≤ (U - a) * (m - j)` for `0 ≤ j ≤ a < m ≤ U`, the exact integer
   power inequality `n * (m - a) ^ (a + 1) ≤ (|L| - a) ^ (a + 1)` and its real form
   `a + (m - a) * n ^ (1 / (a + 1)) ≤ |L|`.

Consequently, for any field or ring `K` (of any characteristic) and any finite evaluation grid
`T : Finset K` of size at least `d * e + 1` (matching the grid domain of `generatorHittingSet`),
the full-grid domain `T ^ L` has cardinality at least `(d + 1) ^ ⌈log₂ n⌉`
(`pow_clog_le_card_piFinset_of_isDesign`), forcing `2 ^ (k * r)` whenever `2 ^ k ≤ d + 1` and
`2 ^ r ≤ n` (`two_pow_mul_le_card_piFinset_of_isDesign`)—a `2 ^ Ω(γ (log₂ n)²)` quasipolynomial
floor for polynomial degree schedules `d = Ω(n ^ γ)` regardless of the seed polynomial's circuit
complexity. Escaping this single-shot grid-enumeration floor requires constant-seed curves or
multi-round block compression rather than full-grid evaluation over an `n`-block design.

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

## References

* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
-/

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
