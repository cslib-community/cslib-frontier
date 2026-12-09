/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tietäväinen–van Lint–Zinoviev–Leontiev Classification, Lloyd's Theorem, and Golay Codes

This module provides a self-contained, purely algebraic formalization (without `Real`, `Complex`,
or `native_decide`) of:

1. **General nonlinear perfect codes, Steiner systems, and sphere packing:**
   `IsPerfectCode`, `IsSteinerSystem`, and the exact sphere-packing identity
   `card_mul_sphereVol_eq_of_isPerfectCode`.
2. **Explicit Binary and Ternary Golay codes and Witt Steiner `5`-designs:**
   - Turyn's extended binary Golay `[24, 12, 8]_2` code (`extBinaryGolay24`), its dimension,
     self-duality, doubly-even weights, minimum weight `8`, exact weight distribution
     `(1, 759, 2576, 759, 1)`, punctured `3`-perfect `[23, 12, 7]_2` code
     (`exists_binaryGolay23_perfect`), and the `759`-octad Witt Steiner system `S(5, 8, 24)`
     (`exists_steinerSystem_5_8_24`).
   - Pless's Paley-`5` symmetry extended ternary Golay `[12, 6, 6]_3` code (`extTernaryGolay12`),
     its dimension, self-duality, weights divisible by `3`, minimum weight `6`, exact weight
     distribution `(1, 264, 440, 24)`, punctured `2`-perfect `[11, 6, 5]_3` code
     (`exists_ternaryGolay11_perfect`), and the `132`-hexad Witt Steiner system `S(5, 6, 12)`
     (`exists_steinerSystem_5_6_12`).
3. **All-alphabet nonlinear Lloyd's theorem (`lloyd_theorem`):**
   For every finite alphabet `α` of cardinality `q ≥ 2` (prime power or composite) and every
   `e`-perfect code `C` of length `n ≥ e ≥ 1`, Lloyd's polynomial `lloydPoly q n e` splits
   completely into `e` distinct integer roots in `{1, …, n}`.
4. **Complete prime-power perfect-code classification (`exists_nontrivial_perfectCode_primePow_iff`,
   `isPerfectCode_primePow_classification`):**
   Over every prime-power alphabet `|α| = p^f`, a nontrivial `e`-perfect code of length `n ≥ 1`
   (`e ≥ 1`) exists if and only if `(n, q, e)` has `q`-ary Hamming parameters, odd binary
   repetition parameters, binary Golay parameters `(23, 2, 3)`, or ternary Golay parameters
   `(11, 3, 2)`, together with exact code-cardinality classification including `#C = 1 ↔ n ≤ e`.

## Main definitions

* `Cslib.Code.TietavainenGolay.codeWordWeight`, `Cslib.Code.TietavainenGolay.codeWordDist`:
  `Real`-free Hamming weight and distance on `Fin n → α`.
* `Cslib.Code.TietavainenGolay.IsPerfectCode`, `Cslib.Code.TietavainenGolay.IsSteinerSystem`:
  unrestricted `e`-perfect codes on `Fin n → α` and Steiner systems `S(t, k, v)`.
* `Cslib.Code.TietavainenGolay.chooseRatPoly`, `Cslib.Code.TietavainenGolay.krawtchoukPoly`,
  `Cslib.Code.TietavainenGolay.lloydPoly`: falling-factorial, `q`-ary Krawtchouk, and Lloyd
  polynomials in `ℚ[X]`.
* `Cslib.Code.TietavainenGolay.extCyclicHamming8`, `Cslib.Code.TietavainenGolay.extBinaryGolay24`:
  extended cyclic `[8, 4, 4]_2` Hamming codes and Turyn's extended binary Golay `[24, 12, 8]_2`
  code.
* `Cslib.Code.TietavainenGolay.paley5Entry`, `Cslib.Code.TietavainenGolay.extTernaryGolay12`:
  Paley-`5` conference matrix entries and Pless's extended ternary Golay `[12, 6, 6]_3` code.

## Main results

* `Cslib.Code.TietavainenGolay.card_mul_sphereVol_eq_of_isPerfectCode`: exact Hamming
  sphere-packing cardinality identity for unrestricted `e`-perfect codes.
* `Cslib.Code.TietavainenGolay.extBinaryGolay24_properties`,
  `Cslib.Code.TietavainenGolay.exists_binaryGolay23_perfect`,
  `Cslib.Code.TietavainenGolay.exists_steinerSystem_5_8_24`: dimension, self-duality, doubly-even
  weight enumerator `(1, 759, 2576, 759, 1)`, punctured `3`-perfect `G_{23}`, and Witt
  `S(5, 8, 24)`.
* `Cslib.Code.TietavainenGolay.extTernaryGolay12_properties`,
  `Cslib.Code.TietavainenGolay.exists_ternaryGolay11_perfect`,
  `Cslib.Code.TietavainenGolay.exists_steinerSystem_5_6_12`: dimension, self-duality, weight
  enumerator `(1, 264, 440, 24)`, punctured `2`-perfect `G_{11}`, and Witt `S(5, 6, 12)`.
* `Cslib.Code.TietavainenGolay.lloyd_theorem`: all-alphabet (`∀ q ≥ 2`) nonlinear Lloyd's theorem.
* `Cslib.Code.TietavainenGolay.exists_nontrivial_perfectCode_primePow_iff`,
  `Cslib.Code.TietavainenGolay.isPerfectCode_primePow_classification`: complete
  Tietäväinen–van Lint–Zinoviev–Leontiev prime-power perfect-code `iff` and cardinality
  classification.

## References

* M. J. E. Golay, *Notes on digital coding*, Proc. IRE 37 (1949), 657.
* S. P. Lloyd, *Binary block coding*, Bell Syst. Tech. J. 36 (1957), 517–535.
* E. F. Assmus and H. F. Mattson, *On tactical configurations and error-correcting codes*, 1967.
* J. H. van Lint, *Coding Theory*, Lecture Notes in Mathematics 201, Springer, 1971.
* H. W. Lenstra Jr., *Two theorems on perfect codes*, Discrete Math. 3 (1972), 125–132.
* V. Pless, *Symmetry codes over GF(3) and new five-designs*, J. Combin. Theory Ser. A 12 (1972).
* A. Tietäväinen, *On the nonexistence of perfect codes over finite fields*, SIAM J. Appl. Math.
  24 (1973), 88–96.
* V. A. Zinoviev and V. K. Leontiev, *The nonexistence of perfect codes over Galois fields*,
  Probl. Control Inform. Theory 2 (1973), 123–132.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Perfect codes (general nonlinear!), Steiner systems, and Lloyd's polynomial -/

/-- Computable Hamming weight of a word in `Fin n → α` (zero `Real` dependency). -/
@[expose] def codeWordWeight {α : Type u} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ 0).card

/-- Computable Hamming distance between two words in `Fin n → α` (zero `Real` dependency). -/
@[expose] def codeWordDist {α : Type u} [DecidableEq α] {n : ℕ} (x y : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ y i).card

/-- An unrestricted (not necessarily linear) finite code `C : Finset (Fin n → α)` is *`e`-perfect*
if the closed Hamming balls of radius `e` around codewords `c ∈ C` partition `Fin n → α`. -/
@[expose] def IsPerfectCode {α : Type u} [DecidableEq α] {n : ℕ}
    (e : ℕ) (C : Finset (Fin n → α)) : Prop :=
  ∀ z : Fin n → α, ∃! c : Fin n → α, c ∈ C ∧ codeWordDist z c ≤ e

private lemma codeWordDist_comm {α : Type u} [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    codeWordDist x y = codeWordDist y x := by
  unfold codeWordDist
  congr 1
  ext i
  simp [ne_comm]

private lemma codeWordDist_eq_zero {α : Type u} [DecidableEq α] {n : ℕ} {x y : Fin n → α} :
    codeWordDist x y = 0 ↔ x = y := by
  unfold codeWordDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (mem_univ i) hne
  · rintro rfl i _
    simp

private lemma codeWordDist_le_length {α : Type u} [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    codeWordDist x y ≤ n := by
  simpa [codeWordDist] using Finset.card_filter_le (univ : Finset (Fin n)) (fun i => x i ≠ y i)

private lemma codeWordDist_triangle {α : Type u} [DecidableEq α] {n : ℕ}
    (x y z : Fin n → α) :
    codeWordDist x z ≤ codeWordDist x y + codeWordDist y z := by
  unfold codeWordDist
  calc
    (univ.filter fun i : Fin n => x i ≠ z i).card
        ≤ ((univ.filter fun i : Fin n => x i ≠ y i) ∪
            (univ.filter fun i : Fin n => y i ≠ z i)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
          by_cases hxy : x i = y i
          · exact Or.inr (hxy ▸ hi)
          · exact Or.inl hxy
    _ ≤ (univ.filter fun i : Fin n => x i ≠ y i).card +
          (univ.filter fun i : Fin n => y i ≠ z i).card :=
        Finset.card_union_le _ _

private lemma codeWordWeight_zero {α : Type u} [Zero α] [DecidableEq α] {n : ℕ} :
    codeWordWeight (0 : Fin n → α) = 0 := by
  simp [codeWordWeight]

private lemma codeWordWeight_eq_zero {α : Type u} [Zero α] [DecidableEq α] {n : ℕ}
    {x : Fin n → α} : codeWordWeight x = 0 ↔ x = 0 := by
  simpa [codeWordWeight, codeWordDist] using (codeWordDist_eq_zero (x := x) (y := 0))

private lemma codeWordDist_zero {α : Type u} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : codeWordDist x 0 = codeWordWeight x := rfl

private lemma codeWordDist_sub {α : Type u} [AddGroup α] [DecidableEq α] {n : ℕ}
    (x y : Fin n → α) : codeWordDist x y = codeWordWeight (x - y) := by
  unfold codeWordDist codeWordWeight
  congr 1
  ext i
  simp [sub_ne_zero]

private lemma pairwiseDisjoint_filter_eq {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) :
    Set.PairwiseDisjoint (t : Set β) (fun b => s.filter fun a => f a = b) := by
  intro b₁ _ b₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  exact hne ((Finset.mem_filter.mp ha₁).right.symm.trans (Finset.mem_filter.mp ha₂).right)

private lemma sphere_eq_biUnion_fibers {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : Fin n → α) (j : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c = j) =
      (univ.powersetCard j).biUnion fun Δ =>
        univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
  exact ⟨fun hz => ⟨univ.filter fun i => z i ≠ c i, hz, rfl⟩, fun ⟨_, hΔ, rfl⟩ => hΔ⟩

private def sphereFiberEquiv {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : Fin n → α) (Δ : Finset (Fin n)) :
    {z : Fin n → α // z ∈ univ.filter fun z : Fin n → α =>
      (univ.filter fun i => z i ≠ c i) = Δ} ≃
      (∀ i : Δ, {a : α // a ≠ c i.val}) where
  toFun z i := ⟨z.val i.val, by
    have hz := (Finset.mem_filter.mp z.property).right
    have hi : i.val ∈ univ.filter (fun k => z.val k ≠ c k) := by rw [hz]; exact i.property
    exact (Finset.mem_filter.mp hi).right⟩
  invFun g := ⟨fun i => if hi : i ∈ Δ then (g ⟨i, hi⟩).val else c i, by
    simp only [mem_filter, mem_univ, true_and]
    ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ Δ
    · simp [hi, (g ⟨i, hi⟩).property]
    · simp [hi]⟩
  left_inv z := by
    ext i
    have hz := (Finset.mem_filter.mp z.property).right
    by_cases hi : i ∈ Δ
    · simp [hi]
    · simp only [hi, dite_false]
      by_contra hne
      have : i ∈ univ.filter (fun k => z.val k ≠ c k) :=
        Finset.mem_filter.mpr ⟨mem_univ i, Ne.symm hne⟩
      rw [hz] at this
      exact hi this
  right_inv g := by
    ext i
    simp [i.property]

private lemma card_sphere_eq {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : Fin n → α) (j : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c = j).card =
      n.choose j * (Fintype.card α - 1) ^ j := by
  rw [sphere_eq_biUnion_fibers c j, Finset.card_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  have hfiber : ∀ Δ ∈ (univ : Finset (Fin n)).powersetCard j,
      (univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ).card =
        (Fintype.card α - 1) ^ j := by
    intro Δ hΔ
    have hcardΔ : Δ.card = j := (Finset.mem_powersetCard.mp hΔ).right
    rw [← Fintype.card_coe, Fintype.card_congr (sphereFiberEquiv c Δ), Fintype.card_pi]
    have hsub : ∀ i : Δ, Fintype.card {a : α // a ≠ c i.val} = Fintype.card α - 1 := by
      intro i
      rw [Fintype.card_subtype_compl]
      congr 1
    simp [hsub, hcardΔ]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  simp

private lemma card_ball_eq {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : Fin n → α) (e : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
      ∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j := by
  have hpart :
      (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) =
        (range (e + 1)).biUnion fun j =>
          univ.filter fun z : Fin n → α => codeWordDist z c = j := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    constructor
    · intro hz
      exact ⟨codeWordDist z c, Nat.lt_succ_of_le hz, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact Nat.le_of_lt_succ hj
  rw [hpart, Finset.card_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  exact Finset.sum_congr rfl fun j _ => card_sphere_eq c j

/-- Exact sphere-packing cardinality law for every `e`-perfect code over a finite alphabet `α`. -/
theorem card_mul_sphereVol_eq_of_isPerfectCode {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    C.card * (∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j) =
      Fintype.card α ^ n := by
  have huniv :
      (univ : Finset (Fin n → α)) =
        C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e := by
    ext z
    simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    obtain ⟨c, ⟨hcC, hdz⟩, _⟩ := hC z
    exact ⟨c, hcC, hdz⟩
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α))
      (fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨c, _, huniq⟩ := hC z
    have h1 : c₁ = c := huniq c₁ ⟨hc₁, (Finset.mem_filter.mp hz₁).right⟩
    have h2 : c₂ = c := huniq c₂ ⟨hc₂, (Finset.mem_filter.mp hz₂).right⟩
    exact hne (h1.trans h2.symm)
  have hcard : (univ : Finset (Fin n → α)).card =
      ∑ c ∈ C, (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card := by
    conv_lhs => rw [huniv]
    exact Finset.card_biUnion hdisj
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  rw [hcard]
  have hterm : ∀ c ∈ C, (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
      ∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j :=
    fun c _ => card_ball_eq c e
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma isPerfectCode_of_minDist_of_card {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} {C : Finset (Fin n → α)}
    (hd : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * e + 1 ≤ codeWordDist c₁ c₂)
    (hcard : C.card * (∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j) =
      Fintype.card α ^ n) :
    IsPerfectCode e C := by
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α))
      (fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (Finset.mem_filter.mp hz₁).right
    have h2 := (Finset.mem_filter.mp hz₂).right
    have htri := codeWordDist_triangle c₁ z c₂
    rw [codeWordDist_comm c₁ z] at htri
    have hmin := hd c₁ hc₁ c₂ hc₂ hne
    omega
  have hbi_card :
      (C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
        (univ : Finset (Fin n → α)).card := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ c ∈ C, (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
        ∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j :=
      fun c _ => card_ball_eq c e
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard]
    simp
  have hbi_eq :
      (C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) = univ :=
    Finset.eq_univ_of_card _ hbi_card
  intro z
  have hz : z ∈ C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e := by
    rw [hbi_eq]; exact mem_univ z
  rw [Finset.mem_biUnion] at hz
  obtain ⟨c, hcC, hzc⟩ := hz
  refine ⟨c, ⟨hcC, (Finset.mem_filter.mp hzc).right⟩, ?_⟩
  rintro c' ⟨hc'C, hzc'⟩
  by_contra hne
  have hmin := hd c' hc'C c hcC hne
  have htri := codeWordDist_triangle c' z c
  rw [codeWordDist_comm c' z] at htri
  have hzc_le := (Finset.mem_filter.mp hzc).right
  omega

private lemma minDist_of_isPerfectCode {α : Type u} [DecidableEq α] {n e : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C)
    {c₁ c₂ : Fin n → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    2 * e + 1 ≤ codeWordDist c₁ c₂ := by
  by_contra hlt
  push Not at hlt
  let D : Finset (Fin n) := univ.filter fun i => c₁ i ≠ c₂ i
  have hD : D.card = codeWordDist c₁ c₂ := rfl
  let k : ℕ := min e D.card
  obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right e D.card)
  let z : Fin n → α := fun i => if i ∈ S then c₂ i else c₁ i
  have hz1 : codeWordDist z c₁ ≤ e := by
    have hsub : (univ.filter fun i => z i ≠ c₁ i) ⊆ S := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, z] at hi
      by_contra hiS
      simp [hiS] at hi
    calc
      codeWordDist z c₁ ≤ S.card := Finset.card_le_card hsub
      _ = k := hScard
      _ ≤ e := Nat.min_le_left e D.card
  have hz2 : codeWordDist z c₂ ≤ e := by
    have hsub : (univ.filter fun i => z i ≠ c₂ i) ⊆ D \ S := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, z] at hi
      rw [Finset.mem_sdiff]
      by_cases hiS : i ∈ S
      · simp [hiS] at hi
      · simp only [hiS, ite_false] at hi
        exact ⟨Finset.mem_filter.mpr ⟨mem_univ i, hi⟩, hiS⟩
    calc
      codeWordDist z c₂ ≤ (D \ S).card := Finset.card_le_card hsub
      _ = D.card - S.card := Finset.card_sdiff_of_subset hSD
      _ = D.card - k := by rw [hScard]
      _ ≤ e := by omega
  obtain ⟨c, _, huniq⟩ := hC z
  exact hne ((huniq c₁ ⟨hc₁, hz1⟩).trans (huniq c₂ ⟨hc₂, hz2⟩).symm)

/-- A *Steiner system `S(t, k, v)`* on `Fin v`: a family `ℬ` of `k`-subsets of `Fin v` such that
every `t`-subset of `Fin v` is contained in a unique block `B ∈ ℬ`. -/
@[expose] def IsSteinerSystem (t k v : ℕ) (ℬ : Finset (Finset (Fin v))) : Prop :=
  (∀ B ∈ ℬ, B.card = k) ∧
  ∀ T : Finset (Fin v), T.card = t → ∃! B : Finset (Fin v), B ∈ ℬ ∧ T ⊆ B

private lemma card_mul_choose_of_isSteinerSystem {t k v : ℕ} {ℬ : Finset (Finset (Fin v))}
    (hS : IsSteinerSystem t k v ℬ) :
    ℬ.card * k.choose t = v.choose t := by
  have h1 :
      ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
        (ℬ.filter fun B => T ⊆ B).card = v.choose t := by
    have hterm : ∀ T ∈ (univ : Finset (Fin v)).powersetCard t,
        (ℬ.filter fun B => T ⊆ B).card = 1 := by
      intro T hT
      have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).right
      obtain ⟨B, ⟨hBℬ, hTB⟩, huniq⟩ := hS.right T hTcard
      rw [Finset.card_eq_one]
      refine ⟨B, ?_⟩
      ext B'
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => huniq B' h, fun h => h ▸ ⟨hBℬ, hTB⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    simp
  have h2 :
      ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
        (ℬ.filter fun B => T ⊆ B).card = ℬ.card * k.choose t := by
    calc
      ∑ T ∈ (univ : Finset (Fin v)).powersetCard t, (ℬ.filter fun B => T ⊆ B).card
          = ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
              ∑ B ∈ ℬ, if T ⊆ B then 1 else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.card_filter]
      _ = ∑ B ∈ ℬ, ∑ T ∈ (univ : Finset (Fin v)).powersetCard t,
            if T ⊆ B then 1 else 0 := Finset.sum_comm
      _ = ∑ B ∈ ℬ, (B.powersetCard t).card := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.card_filter]
            congr 1
            ext T
            simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
            tauto
      _ = ∑ B ∈ ℬ, k.choose t := by
            refine Finset.sum_congr rfl fun B hB => ?_
            rw [Finset.card_powersetCard, hS.left B hB]
      _ = ℬ.card * k.choose t := by rw [Finset.sum_const, smul_eq_mul]
  exact h2.symm.trans h1

/-- Falling-factorial polynomial `∏_{i < r} (P - i) / r!` over `ℚ`. -/
@[expose] noncomputable def chooseRatPoly (P : Polynomial ℚ) (r : ℕ) : Polynomial ℚ :=
  Polynomial.C ((r.factorial : ℚ)⁻¹) *
    ∏ i ∈ range r, (P - Polynomial.C (i : ℚ))

/-- Exact `q`-ary Krawtchouk polynomial `K_k(X; n, q) ∈ ℚ[X]`. -/
@[expose] noncomputable def krawtchoukPoly (q n k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (k + 1),
    Polynomial.C ((-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (k - j)) *
      chooseRatPoly Polynomial.X j *
      chooseRatPoly (Polynomial.C (n : ℚ) - Polynomial.X) (k - j)

/-- Lloyd's polynomial `Ψ_e(X; n, q) = ∑_{j=0}^e K_j(X; n, q) ∈ ℚ[X]`. -/
@[expose] noncomputable def lloydPoly (q n e : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (e + 1), krawtchoukPoly q n j

/-! ### Explicit Binary Golay `[24,12,8]_2` & Ternary Golay `[12,6,6]_3` Codes -/

/-- Extended cyclic `[8, 4, 4]_2` Hamming code generated by shifts of a 4-tap polynomial `g` on
`Fin 7` plus overall parity at coordinate `7`. -/
@[expose] def extCyclicHamming8 (g : Fin 4 → ZMod 2) : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range fun s : Fin 4 => fun i : Fin 8 =>
      if i.val < 7 then
        ∑ j : Fin 4, if (s.val + j.val) % 7 = i.val then g j else 0
      else
        ∑ k : Fin 7, ∑ j : Fin 4, if (s.val + j.val) % 7 = k.val then g j else 0)

/-- Turyn's extended binary Golay `[24, 12, 8]_2` code constructed from complementary extended
cyclic `[8, 4, 4]_2` Hamming codes `H₁(1 + X + X^3)` and `H₂(1 + X^2 + X^3)`. -/
@[expose] def extBinaryGolay24 : Submodule (ZMod 2) (Fin 24 → ZMod 2) :=
  let H₁ := extCyclicHamming8 (fun j => if j.val = 2 then 0 else 1)
  let H₂ := extCyclicHamming8 (fun j => if j.val = 1 then 0 else 1)
  { carrier := {w |
      let u : Fin 8 → ZMod 2 := fun i => w ⟨i.val, by omega⟩
      let v : Fin 8 → ZMod 2 := fun i => w ⟨8 + i.val, by omega⟩
      let z : Fin 8 → ZMod 2 := fun i => w ⟨16 + i.val, by omega⟩
      v + z ∈ H₁ ∧ u + z ∈ H₁ ∧ u + v + z ∈ H₂}
    zero_mem' := by
      refine ⟨?_, ?_, ?_⟩
      · convert H₁.zero_mem using 1; funext i; simp
      · convert H₁.zero_mem using 1; funext i; simp
      · convert H₂.zero_mem using 1; funext i; simp
    add_mem' := fun {w₁ w₂} h₁ h₂ => by
      rcases h₁ with ⟨h₁a, h₁b, h₁c⟩
      rcases h₂ with ⟨h₂a, h₂b, h₂c⟩
      refine ⟨?_, ?_, ?_⟩
      · convert H₁.add_mem h₁a h₂a using 1; funext i; dsimp; ring
      · convert H₁.add_mem h₁b h₂b using 1; funext i; dsimp; ring
      · convert H₂.add_mem h₁c h₂c using 1; funext i; dsimp; ring
    smul_mem' := fun r {w} hw => by
      rcases hw with ⟨ha, hb, hc⟩
      refine ⟨?_, ?_, ?_⟩
      · convert H₁.smul_mem r ha using 1; funext i; dsimp; ring
      · convert H₁.smul_mem r hb using 1; funext i; dsimp; ring
      · convert H₂.smul_mem r hc using 1; funext i; dsimp; ring }

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := x.val_lt
  interval_cases h : x.val
  · left; exact (ZMod.val_eq_zero x).mp h
  · right; exact Fin.ext h

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hx : x.val < 3 := x.val_lt
  interval_cases h : x.val
  · left; exact (ZMod.val_eq_zero x).mp h
  · right; left; exact Fin.ext h
  · right; right; exact Fin.ext h

private lemma selfDual_of_range_injective {F : Type u} [Field F] {k n : ℕ}
    (f : (Fin k → F) →ₗ[F] (Fin n → F)) (hf : Function.Injective f)
    (hkn : 2 * k = n)
    (horth : ∀ a b : Fin k → F, dotProduct (f a) (f b) = 0) :
    ∀ y : Fin n → F, (∀ c ∈ LinearMap.range f, dotProduct c y = 0) ↔ y ∈ LinearMap.range f := by
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
  obtain ⟨g, hgf⟩ := f.exists_leftInverse_of_injective hker
  let check : (Fin n → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun y r => dotProduct (f (Pi.single r 1)) y
      map_add' := fun y₁ y₂ => by
        ext r; exact dotProduct_add _ y₁ y₂
      map_smul' := fun s y => by
        ext r; exact dotProduct_smul s _ y }
  have hcheck_surj : Function.Surjective check := by
    intro b
    refine ⟨fun i => ∑ r : Fin k, b r * g (Pi.single i 1) r, ?_⟩
    ext s
    change ∑ i : Fin n, f (Pi.single s 1) i * (∑ r : Fin k, b r * g (Pi.single i 1) r) = b s
    calc
      ∑ i : Fin n, f (Pi.single s 1) i * (∑ r : Fin k, b r * g (Pi.single i 1) r)
          = ∑ r : Fin k, b r * ∑ i : Fin n, f (Pi.single s 1) i * g (Pi.single i 1) r := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ r : Fin k, b r * (g (f (Pi.single s 1))) r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            have hdecomp : f (Pi.single s 1) =
                ∑ i : Fin n, f (Pi.single s 1) i • Pi.single i (1 : F) := by
              ext j
              simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hdecomp]
            rw [map_sum]
            simp [Finset.sum_apply, smul_eq_mul]
      _ = ∑ r : Fin k, b r * (Pi.single s (1 : F) : Fin k → F) r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hgf_s : g (f (Pi.single s 1)) = Pi.single s (1 : F) :=
              LinearMap.congr_fun hgf (Pi.single s 1)
            rw [hgf_s]
      _ = b s := by
            simp [Pi.single_apply]
  have hker_eq : ∀ y : Fin n → F,
      y ∈ LinearMap.ker check ↔ ∀ c ∈ LinearMap.range f, dotProduct c y = 0 := by
    intro y
    constructor
    · intro hy c hc
      obtain ⟨a, rfl⟩ := hc
      have ha : a = ∑ r : Fin k, a r • Pi.single r (1 : F) := by
        ext s; simp [Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_smul, smul_dotProduct]
      have h0 : dotProduct (f (Pi.single r 1)) y = 0 :=
        congr_fun (LinearMap.mem_ker.mp hy) r
      rw [h0, smul_zero]
    · intro hy
      rw [LinearMap.mem_ker]
      ext r
      exact hy (f (Pi.single r 1)) ⟨Pi.single r 1, rfl⟩
  have hle : LinearMap.range f ≤ LinearMap.ker check := by
    intro c hc
    rw [hker_eq]
    obtain ⟨a, rfl⟩ := hc
    rintro _ ⟨b, rfl⟩
    exact horth b a
  have hfr_range : Module.finrank F (LinearMap.range f) = k := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]
  have hfr_ker : Module.finrank F (LinearMap.ker check) = k := by
    have hsum := LinearMap.finrank_range_add_finrank_ker check
    rw [LinearMap.range_eq_top.mpr hcheck_surj, finrank_top,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hsum
    omega
  have heq : LinearMap.range f = LinearMap.ker check :=
    Submodule.eq_of_le_of_finrank_eq hle (hfr_range.trans hfr_ker.symm)
  intro y
  rw [← hker_eq, ← heq]

private lemma card_finset_of_submodule {F : Type u} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    (univ.filter fun c : Fin n → F => c ∈ C).card =
      Fintype.card F ^ Module.finrank F C := by
  have h1 : (univ.filter fun c : Fin n → F => c ∈ C).card = Fintype.card C := by
    rw [Fintype.card_subtype]
  exact h1.trans (Module.card_eq_pow_finrank (K := F) (V := C))

private lemma codeWordWeight_add_zmod2 {m : ℕ} (x y : Fin m → ZMod 2) :
    codeWordWeight (x + y) +
      2 * (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card =
      codeWordWeight x + codeWordWeight y := by
  unfold codeWordWeight
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
    simp only [Pi.add_apply, hx, hy] <;> decide

private lemma zmod2_dotProduct_eq_zero_iff {m : ℕ} (x y : Fin m → ZMod 2) :
    dotProduct x y = 0 ↔ 2 ∣ (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card := by
  have hsum : dotProduct x y =
      ((univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card : ZMod 2) := by
    unfold dotProduct
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
      rw [hx, hy] <;> decide
  rw [hsum, ZMod.natCast_eq_zero_iff]

private lemma dvd_four_codeWordWeight_add_zmod2 {m : ℕ} {x y : Fin m → ZMod 2}
    (hx : 4 ∣ codeWordWeight x) (hy : 4 ∣ codeWordWeight y)
    (hxy : dotProduct x y = 0) :
    4 ∣ codeWordWeight (x + y) := by
  have h2 := (zmod2_dotProduct_eq_zero_iff x y).mp hxy
  have hadd := codeWordWeight_add_zmod2 x y
  omega

private lemma even_codeWordWeight_add_zmod2 {m : ℕ} (x y : Fin m → ZMod 2) :
    codeWordWeight (x + y) % 2 = (codeWordWeight x + codeWordWeight y) % 2 := by
  have hadd := codeWordWeight_add_zmod2 x y
  omega

private def g1Bin : Fin 4 → ZMod 2 := fun j => if j.val = 2 then 0 else 1

private def g2Bin : Fin 4 → ZMod 2 := fun j => if j.val = 1 then 0 else 1

private def hamGen (g : Fin 4 → ZMod 2) (s : Fin 4) : Fin 8 → ZMod 2 :=
  fun i =>
    if i.val < 7 then
      ∑ j : Fin 4, if (s.val + j.val) % 7 = i.val then g j else 0
    else
      ∑ k : Fin 7, ∑ j : Fin 4, if (s.val + j.val) % 7 = k.val then g j else 0

private def hamMap (g : Fin 4 → ZMod 2) : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun a := ∑ s : Fin 4, a s • hamGen g s
  map_add' a b := by
    simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma range_hamMap (g : Fin 4 → ZMod 2) :
    LinearMap.range (hamMap g) = extCyclicHamming8 g := by
  unfold extCyclicHamming8
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change ∑ s : Fin 4, a s • hamGen g s ∈ _
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (show hamGen g s ∈ Set.range (hamGen g) from ⟨s, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    refine ⟨(Pi.single s (1 : ZMod 2) : Fin 4 → ZMod 2), ?_⟩
    change ∑ t : Fin 4, (Pi.single s (1 : ZMod 2) : Fin 4 → ZMod 2) t • hamGen g t = hamGen g s
    simp [Pi.single_apply]

private lemma hamGen_diag (g : Fin 4 → ZMod 2) (s i : Fin 4) :
    hamGen g s ⟨i.val, by omega⟩ =
      if s.val ≤ i.val then g ⟨i.val - s.val, by omega⟩ else 0 := by
  unfold hamGen
  have hs4 : s.val < 4 := s.isLt
  have hi4 : i.val < 4 := i.isLt
  have hi7 : i.val < 7 := by omega
  simp only [hi7, ite_true]
  by_cases hsi : s.val ≤ i.val
  · simp only [hsi, ite_true]
    rw [Finset.sum_eq_single (⟨i.val - s.val, by omega⟩ : Fin 4)]
    · have hmod : (s.val + (i.val - s.val)) % 7 = i.val := by omega
      simp [hmod]
    · intro j _ hjne
      have hj4 : j.val < 4 := j.isLt
      have hne : (s.val + j.val) % 7 ≠ i.val := by
        intro heq
        apply hjne
        ext
        dsimp
        omega
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  · simp only [hsi, ite_false]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj4 : j.val < 4 := j.isLt
    have hne : (s.val + j.val) % 7 ≠ i.val := by omega
    simp [hne]

private lemma hamMap_injective (g : Fin 4 → ZMod 2) (hg0 : g 0 = 1) :
    Function.Injective (hamMap g) := by
  have hker : ∀ a : Fin 4 → ZMod 2, hamMap g a = 0 → a = 0 := by
    intro a ha
    have hev : ∀ i : Fin 4,
        ∑ s : Fin 4, a s * (if s.val ≤ i.val then g ⟨i.val - s.val, by omega⟩ else 0) = 0 := by
      intro i
      have hi := congr_fun ha ⟨i.val, by omega⟩
      simp only [hamMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simpa only [hamGen_diag] using hi
    have h0 : a 0 = 0 := by
      have := hev 0
      rw [Fin.sum_univ_four] at this
      simpa [hg0] using this
    have h1 : a 1 = 0 := by
      have := hev 1
      rw [Fin.sum_univ_four] at this
      simpa [h0, hg0] using this
    have h2 : a 2 = 0 := by
      have := hev 2
      rw [Fin.sum_univ_four] at this
      simpa [h0, h1, hg0] using this
    have h3 : a 3 = 0 := by
      have := hev 3
      rw [Fin.sum_univ_four] at this
      simpa [h0, h1, h2, hg0] using this
    funext i
    fin_cases i <;> assumption
  intro a b hab
  have hsub : hamMap g (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (hker (a - b) hsub)

private lemma hamGen_g1_orth (s t : Fin 4) :
    dotProduct (hamGen g1Bin s) (hamGen g1Bin t) = 0 := by
  fin_cases s <;> fin_cases t <;> decide

private lemma hamGen_g2_orth (s t : Fin 4) :
    dotProduct (hamGen g2Bin s) (hamGen g2Bin t) = 0 := by
  fin_cases s <;> fin_cases t <;> decide

private lemma hamGen_g1_wt4 (s : Fin 4) : 4 ∣ codeWordWeight (hamGen g1Bin s) := by
  fin_cases s <;> decide

private lemma hamGen_g2_wt4 (s : Fin 4) : 4 ∣ codeWordWeight (hamGen g2Bin s) := by
  fin_cases s <;> decide

private lemma span_zmod2_orth_and_wt4 {m : ℕ} {ι : Type*} (v : ι → Fin m → ZMod 2)
    (horth : ∀ s t, dotProduct (v s) (v t) = 0)
    (hwt : ∀ s, 4 ∣ codeWordWeight (v s)) :
    (∀ x ∈ Submodule.span (ZMod 2) (Set.range v),
      ∀ y ∈ Submodule.span (ZMod 2) (Set.range v), dotProduct x y = 0) ∧
    (∀ x ∈ Submodule.span (ZMod 2) (Set.range v), 4 ∣ codeWordWeight x) := by
  have h1 : ∀ x ∈ Submodule.span (ZMod 2) (Set.range v),
      ∀ y ∈ Submodule.span (ZMod 2) (Set.range v), dotProduct x y = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ =>
      ∀ y ∈ Submodule.span (ZMod 2) (Set.range v), dotProduct x y = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, rfl⟩ y hy
      refine Submodule.span_induction (p := fun y _ => dotProduct (v s) y = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨t, rfl⟩; exact horth s t
      · exact dotProduct_zero _
      · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
      · intro r a _ ha; rw [dotProduct_smul, ha, smul_zero]
    · intro y _; exact zero_dotProduct y
    · intro a b _ _ ha hb y hy; rw [add_dotProduct, ha y hy, hb y hy, add_zero]
    · intro r a _ ha y hy; rw [smul_dotProduct, ha y hy, smul_zero]
  refine ⟨h1, ?_⟩
  intro x hx
  refine Submodule.span_induction (p := fun x _ => 4 ∣ codeWordWeight x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩; exact hwt s
  · simp [codeWordWeight]
  · intro a b ha hb hwa hwb
    exact dvd_four_codeWordWeight_add_zmod2 hwa hwb (h1 a ha b hb)
  · intro r a _ hwa
    rcases zmod2_cases r with rfl | rfl
    · simp [codeWordWeight]
    · simpa using hwa

private lemma extCyclicHamming8_g1_props :
    Module.finrank (ZMod 2) (extCyclicHamming8 g1Bin) = 4 ∧
    (∀ x ∈ extCyclicHamming8 g1Bin, ∀ y ∈ extCyclicHamming8 g1Bin, dotProduct x y = 0) ∧
    (∀ x ∈ extCyclicHamming8 g1Bin, 4 ∣ codeWordWeight x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfr : Module.finrank (ZMod 2) (extCyclicHamming8 g1Bin) = 4 := by
    rw [← range_hamMap, LinearMap.finrank_range_of_inj (hamMap_injective g1Bin rfl),
      Module.finrank_fin_fun]
  have hspan := span_zmod2_orth_and_wt4 (hamGen g1Bin) hamGen_g1_orth hamGen_g1_wt4
  exact ⟨hfr, hspan.left, hspan.right⟩

private lemma extCyclicHamming8_g2_props :
    Module.finrank (ZMod 2) (extCyclicHamming8 g2Bin) = 4 ∧
    (∀ x ∈ extCyclicHamming8 g2Bin, ∀ y ∈ extCyclicHamming8 g2Bin, dotProduct x y = 0) ∧
    (∀ x ∈ extCyclicHamming8 g2Bin, 4 ∣ codeWordWeight x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfr : Module.finrank (ZMod 2) (extCyclicHamming8 g2Bin) = 4 := by
    rw [← range_hamMap, LinearMap.finrank_range_of_inj (hamMap_injective g2Bin rfl),
      Module.finrank_fin_fun]
  have hspan := span_zmod2_orth_and_wt4 (hamGen g2Bin) hamGen_g2_orth hamGen_g2_wt4
  exact ⟨hfr, hspan.left, hspan.right⟩

private lemma allOnes8_mem_g2 : (fun _ : Fin 8 => (1 : ZMod 2)) ∈ extCyclicHamming8 g2Bin := by
  rw [← range_hamMap]
  refine ⟨fun j => if j.val = 2 then 0 else 1, ?_⟩
  funext i
  fin_cases i <;> decide

private lemma hamming8_inter {w : Fin 8 → ZMod 2}
    (h1 : w ∈ extCyclicHamming8 g1Bin) (h2 : w ∈ extCyclicHamming8 g2Bin) :
    w = 0 ∨ w = fun _ => 1 := by
  rw [← range_hamMap] at h1 h2
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hc : ∀ i : Fin 7,
      hamMap g1Bin a ⟨i.val, by omega⟩ = hamMap g2Bin b ⟨i.val, by omega⟩ := fun i =>
    congr_fun hb.symm ⟨i.val, by omega⟩
  have h0 : a 0 = b 0 := by simpa [hamMap, hamGen, g1Bin, g2Bin, Fin.sum_univ_four] using hc 0
  have h1' : a 0 + a 1 = b 1 := by
    simpa [hamMap, hamGen, g1Bin, g2Bin, Fin.sum_univ_four] using hc 1
  have h2' : a 1 + a 2 = b 0 + b 2 := by
    simpa [hamMap, hamGen, g1Bin, g2Bin, Fin.sum_univ_four] using hc 2
  have h3 : a 0 + a 2 + a 3 = b 0 + b 1 + b 3 := by
    simpa [hamMap, hamGen, g1Bin, g2Bin, Fin.sum_univ_four] using hc 3
  have h4 : a 1 + a 3 = b 1 + b 2 := by
    simpa [hamMap, hamGen, g1Bin, g2Bin, Fin.sum_univ_four] using hc 4
  have h5 : a 2 = b 2 + b 3 := by
    simpa [hamMap, hamGen, g1Bin, g2Bin, Fin.sum_univ_four] using hc 5
  have h6 : a 3 = b 3 := by
    simpa [hamMap, hamGen, g1Bin, g2Bin, Fin.sum_univ_four] using hc 6
  have ha0123 : a 1 = 0 ∧ a 2 = a 0 ∧ a 3 = a 0 := by
    have hb2 : b 2 = a 2 + a 3 := by
      have h2a : a 3 + a 3 = 0 := by
        rcases zmod2_cases (a 3) with h | h <;> rw [h] <;> decide
      calc b 2 = b 2 + (a 3 + a 3) := by rw [h2a, add_zero]
        _ = (b 2 + a 3) + a 3 := (add_assoc _ _ _).symm
        _ = a 2 + a 3 := by rw [h6, ← h5]
    have h4' : a 1 + a 3 = (a 0 + a 1) + (a 2 + a 3) := by
      rw [← h1', hb2] at h4; exact h4
    have ha2 : a 2 = a 0 := by
      have h1a : a 1 + a 1 = 0 := by rcases zmod2_cases (a 1) with h | h <;> rw [h] <;> decide
      have h3a : a 3 + a 3 = 0 := by rcases zmod2_cases (a 3) with h | h <;> rw [h] <;> decide
      have h0a : a 0 + a 0 = 0 := by rcases zmod2_cases (a 0) with h | h <;> rw [h] <;> decide
      calc a 2 = (a 0 + a 0) + (a 1 + a 1) + (a 3 + a 3) + a 2 := by rw [h0a, h1a, h3a]; ring
        _ = a 0 + (a 1 + a 3) + ((a 0 + a 1) + (a 2 + a 3)) := by ring
        _ = a 0 + ((a 0 + a 1) + (a 2 + a 3)) + ((a 0 + a 1) + (a 2 + a 3)) := by rw [h4']
        _ = a 0 + (a 0 + a 0) + (a 1 + a 1) + (a 2 + a 2) + (a 3 + a 3) := by ring
        _ = a 0 := by
          have h2a : a 2 + a 2 = 0 := by rcases zmod2_cases (a 2) with h | h <;> rw [h] <;> decide
          rw [h0a, h1a, h2a, h3a]; ring
    have h3' : a 0 + a 0 + a 3 = a 0 + (a 0 + a 1) + a 3 := by
      rw [← h0, ← h1', ← h6, ha2] at h3; exact h3
    have ha1 : a 1 = 0 := by
      have h0a : a 0 + a 0 = 0 := by rcases zmod2_cases (a 0) with h | h <;> rw [h] <;> decide
      have h3a : a 3 + a 3 = 0 := by rcases zmod2_cases (a 3) with h | h <;> rw [h] <;> decide
      calc a 1 = (a 0 + a 0) + (a 3 + a 3) + a 1 := by rw [h0a, h3a]; ring
        _ = (a 0 + a 0 + a 3) + (a 0 + (a 0 + a 1) + a 3) := by
          have := h0a; calc (a 0 + a 0) + (a 3 + a 3) + a 1
              = (a 0 + a 0) + (a 0 + a 0) + (a 3 + a 3) + a 1 := by rw [h0a]; ring
            _ = (a 0 + a 0 + a 3) + (a 0 + (a 0 + a 1) + a 3) := by ring
        _ = (a 0 + a 0 + a 3) + (a 0 + a 0 + a 3) := by rw [← h3']
        _ = (a 0 + a 0) + (a 0 + a 0) + (a 3 + a 3) := by ring
        _ = 0 := by rw [h0a, h3a]; ring
    have h2'' : a 0 = a 0 + (a 0 + a 3) := by
      rw [ha1, zero_add, ha2, ← h0, hb2, ha2] at h2'; exact h2'
    have ha3 : a 3 = a 0 := by
      have h0a : a 0 + a 0 = 0 := by rcases zmod2_cases (a 0) with h | h <;> rw [h] <;> decide
      calc a 3 = (a 0 + a 0) + a 3 := by rw [h0a, zero_add]
        _ = a 0 + (a 0 + a 3) := by ring
        _ = a 0 := h2''.symm
    exact ⟨ha1, ha2, ha3⟩
  rcases ha0123 with ⟨ha1, ha2, ha3⟩
  rcases zmod2_cases (a 0) with h00 | h01
  · left
    have ha0 : a = 0 := by
      funext i; fin_cases i <;> simp [h00, ha1, ha2, ha3]
    rw [ha0, map_zero]
  · right
    have ha1' : a = fun j => if j.val = 1 then 0 else 1 := by
      funext i; fin_cases i <;> simp [h01, ha1, ha2, ha3]
    rw [ha1']
    funext i
    fin_cases i <;> decide

private def join3 (u v z : Fin 8 → ZMod 2) : Fin 24 → ZMod 2 :=
  fun i =>
    if h1 : i.val < 8 then u ⟨i.val, h1⟩
    else if h2 : i.val < 16 then v ⟨i.val - 8, by omega⟩
    else z ⟨i.val - 16, by omega⟩

private def slice0 (w : Fin 24 → ZMod 2) : Fin 8 → ZMod 2 := fun i => w ⟨i.val, by omega⟩
private def slice1 (w : Fin 24 → ZMod 2) : Fin 8 → ZMod 2 := fun i => w ⟨8 + i.val, by omega⟩
private def slice2 (w : Fin 24 → ZMod 2) : Fin 8 → ZMod 2 := fun i => w ⟨16 + i.val, by omega⟩

private lemma slice_join3 (u v z : Fin 8 → ZMod 2) :
    slice0 (join3 u v z) = u ∧ slice1 (join3 u v z) = v ∧ slice2 (join3 u v z) = z := by
  refine ⟨?_, ?_, ?_⟩
  · funext i; simp [slice0, join3, i.isLt]
  · funext i
    have h1 : ¬ (8 + i.val < 8) := by omega
    have h2 : 8 + i.val < 16 := by omega
    simp [slice1, join3, h1, h2]
  · funext i
    have h1 : ¬ (16 + i.val < 8) := by omega
    have h2 : ¬ (16 + i.val < 16) := by omega
    simp [slice2, join3, h1, h2]

private lemma join3_slice (w : Fin 24 → ZMod 2) :
    join3 (slice0 w) (slice1 w) (slice2 w) = w := by
  funext i
  unfold join3 slice0 slice1 slice2
  split_ifs with h1 h2
  · congr 1
  · congr 1; ext; dsimp; omega
  · congr 1; ext; dsimp; omega

private lemma sum_fin24_split {M : Type*} [AddCommMonoid M] (f : Fin 24 → M) :
    (∑ i : Fin 24, f i) =
      (∑ i : Fin 8, f ⟨i.val, by omega⟩) +
      (∑ i : Fin 8, f ⟨8 + i.val, by omega⟩) +
      (∑ i : Fin 8, f ⟨16 + i.val, by omega⟩) := by
  have h1 : (∑ i : Fin 24, f i) =
      (∑ i : Fin 16, f ⟨i.val, by omega⟩) + (∑ i : Fin 8, f ⟨16 + i.val, by omega⟩) := by
    have h := Fin.sum_univ_add (f := fun i : Fin (16 + 8) => f ⟨i.val, by omega⟩)
    simpa [Fin.natAdd, Fin.castAdd, Nat.add_comm] using h
  have h2 : (∑ i : Fin 16, f ⟨i.val, by omega⟩) =
      (∑ i : Fin 8, f ⟨i.val, by omega⟩) + (∑ i : Fin 8, f ⟨8 + i.val, by omega⟩) := by
    have h := Fin.sum_univ_add (f := fun i : Fin (8 + 8) => f ⟨i.val, by omega⟩)
    simpa [Fin.natAdd, Fin.castAdd, Nat.add_comm] using h
  rw [h1, h2]

private lemma sum_fin24_join3 {M : Type*} [AddCommMonoid M] (g : ZMod 2 → ZMod 2 → M)
    (u₁ v₁ z₁ u₂ v₂ z₂ : Fin 8 → ZMod 2) :
    (∑ i : Fin 24, g (join3 u₁ v₁ z₁ i) (join3 u₂ v₂ z₂ i)) =
      (∑ i : Fin 8, g (u₁ i) (u₂ i)) +
      (∑ i : Fin 8, g (v₁ i) (v₂ i)) +
      (∑ i : Fin 8, g (z₁ i) (z₂ i)) := by
  rw [sum_fin24_split]
  obtain ⟨h01, h11, h21⟩ := slice_join3 u₁ v₁ z₁
  obtain ⟨h02, h12, h22⟩ := slice_join3 u₂ v₂ z₂
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun i _ => congr_arg₂ g (congr_fun h01 i) (congr_fun h02 i)
  · exact Finset.sum_congr rfl fun i _ => congr_arg₂ g (congr_fun h11 i) (congr_fun h12 i)
  · exact Finset.sum_congr rfl fun i _ => congr_arg₂ g (congr_fun h21 i) (congr_fun h22 i)

private lemma join3_dotProduct (u₁ v₁ z₁ u₂ v₂ z₂ : Fin 8 → ZMod 2) :
    dotProduct (join3 u₁ v₁ z₁) (join3 u₂ v₂ z₂) =
      dotProduct u₁ u₂ + dotProduct v₁ v₂ + dotProduct z₁ z₂ :=
  sum_fin24_join3 (· * ·) u₁ v₁ z₁ u₂ v₂ z₂

private lemma join3_weight (u v z : Fin 8 → ZMod 2) :
    codeWordWeight (join3 u v z) =
      codeWordWeight u + codeWordWeight v + codeWordWeight z := by
  unfold codeWordWeight
  simp_rw [Finset.card_filter]
  exact sum_fin24_join3 (fun a _ => if a ≠ 0 then 1 else 0) u v z u v z

private lemma zmod2_add_self_elem (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private lemma zmod2_add_self (a : Fin 8 → ZMod 2) : a + a = 0 := by
  funext i; exact zmod2_add_self_elem (a i)

private def turynMap : (Fin 12 → ZMod 2) →ₗ[ZMod 2] (Fin 24 → ZMod 2) where
  toFun t :=
    let a := hamMap g1Bin (fun j => t ⟨j.val, by omega⟩)
    let b := hamMap g1Bin (fun j => t ⟨4 + j.val, by omega⟩)
    let x := hamMap g2Bin (fun j => t ⟨8 + j.val, by omega⟩)
    join3 (a + x) (b + x) (a + b + x)
  map_add' t₁ t₂ := by
    have hA : (fun j : Fin 4 => (t₁ + t₂) ⟨j.val, by omega⟩) =
        (fun j => t₁ ⟨j.val, by omega⟩) + (fun j => t₂ ⟨j.val, by omega⟩) := rfl
    have hB : (fun j : Fin 4 => (t₁ + t₂) ⟨4 + j.val, by omega⟩) =
        (fun j => t₁ ⟨4 + j.val, by omega⟩) + (fun j => t₂ ⟨4 + j.val, by omega⟩) := rfl
    have hC : (fun j : Fin 4 => (t₁ + t₂) ⟨8 + j.val, by omega⟩) =
        (fun j => t₁ ⟨8 + j.val, by omega⟩) + (fun j => t₂ ⟨8 + j.val, by omega⟩) := rfl
    dsimp only
    rw [hA, hB, hC, map_add, map_add, map_add]
    funext i
    simp only [Pi.add_apply, join3]
    split_ifs <;> ring
  map_smul' r t := by
    have hA : (fun j : Fin 4 => (r • t) ⟨j.val, by omega⟩) =
        r • (fun j => t ⟨j.val, by omega⟩) := rfl
    have hB : (fun j : Fin 4 => (r • t) ⟨4 + j.val, by omega⟩) =
        r • (fun j => t ⟨4 + j.val, by omega⟩) := rfl
    have hC : (fun j : Fin 4 => (r • t) ⟨8 + j.val, by omega⟩) =
        r • (fun j => t ⟨8 + j.val, by omega⟩) := rfl
    dsimp only
    rw [hA, hB, hC, map_smul, map_smul, map_smul]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply, join3]
    split_ifs <;> ring

private lemma zmod2_turyn_inv1 (u v w : Fin 8 → ZMod 2) : (v + w) + (u + v + w) = u := by
  funext i
  simp only [Pi.add_apply]
  calc (v i + w i) + (u i + v i + w i) = u i + (v i + v i) + (w i + w i) := by ring
    _ = u i := by simp [zmod2_add_self_elem]

private lemma zmod2_turyn_inv2 (u v w : Fin 8 → ZMod 2) : (u + w) + (u + v + w) = v := by
  funext i
  simp only [Pi.add_apply]
  calc (u i + w i) + (u i + v i + w i) = v i + (u i + u i) + (w i + w i) := by ring
    _ = v i := by simp [zmod2_add_self_elem]

private lemma zmod2_turyn_inv3 (u v w : Fin 8 → ZMod 2) :
    (u + w) + (v + w) + (u + v + w) = w := by
  funext i
  simp only [Pi.add_apply]
  calc (u i + w i) + (v i + w i) + (u i + v i + w i)
      = w i + (u i + u i) + (v i + v i) + (w i + w i) := by ring
    _ = w i := by simp [zmod2_add_self_elem]

private lemma turynMap_injective : Function.Injective turynMap := by
  intro t₁ t₂ h
  have hs := congr_arg slice0 h
  have hs1 := congr_arg slice1 h
  have hs2 := congr_arg slice2 h
  simp only [turynMap, LinearMap.coe_mk, AddHom.coe_mk, slice_join3] at hs hs1 hs2
  set a₁ := hamMap g1Bin (fun j => t₁ ⟨j.val, by omega⟩)
  set b₁ := hamMap g1Bin (fun j => t₁ ⟨4 + j.val, by omega⟩)
  set x₁ := hamMap g2Bin (fun j => t₁ ⟨8 + j.val, by omega⟩)
  set a₂ := hamMap g1Bin (fun j => t₂ ⟨j.val, by omega⟩)
  set b₂ := hamMap g1Bin (fun j => t₂ ⟨4 + j.val, by omega⟩)
  set x₂ := hamMap g2Bin (fun j => t₂ ⟨8 + j.val, by omega⟩)
  have ha : a₁ = a₂ := by
    rw [← zmod2_turyn_inv1 a₁ b₁ x₁, hs1, hs2, zmod2_turyn_inv1]
  have hb : b₁ = b₂ := by
    rw [← zmod2_turyn_inv2 a₁ b₁ x₁, hs, hs2, zmod2_turyn_inv2]
  have hx : x₁ = x₂ := by
    rw [← zmod2_turyn_inv3 a₁ b₁ x₁, hs, hs1, hs2, zmod2_turyn_inv3]
  have ha' := hamMap_injective g1Bin rfl ha
  have hb' := hamMap_injective g1Bin rfl hb
  have hx' := hamMap_injective g2Bin rfl hx
  funext i
  by_cases h1 : i.val < 4
  · simpa using congr_fun ha' ⟨i.val, h1⟩
  · by_cases h2 : i.val < 8
    · have := congr_fun hb' ⟨i.val - 4, by omega⟩
      have hi : (⟨4 + (i.val - 4), by omega⟩ : Fin 12) = i := by ext; dsimp; omega
      simpa [hi] using this
    · have := congr_fun hx' ⟨i.val - 8, by omega⟩
      have hi : (⟨8 + (i.val - 8), by omega⟩ : Fin 12) = i := by ext; dsimp; omega
      simpa [hi] using this

private lemma range_turynMap : LinearMap.range turynMap = extBinaryGolay24 := by
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    change slice1 (turynMap t) + slice2 (turynMap t) ∈ extCyclicHamming8 g1Bin ∧
      slice0 (turynMap t) + slice2 (turynMap t) ∈ extCyclicHamming8 g1Bin ∧
      slice0 (turynMap t) + slice1 (turynMap t) + slice2 (turynMap t) ∈ extCyclicHamming8 g2Bin
    set a := hamMap g1Bin (fun j => t ⟨j.val, by omega⟩)
    set b := hamMap g1Bin (fun j => t ⟨4 + j.val, by omega⟩)
    set x := hamMap g2Bin (fun j => t ⟨8 + j.val, by omega⟩)
    have hs := slice_join3 (a + x) (b + x) (a + b + x)
    refine ⟨?_, ?_, ?_⟩
    · change slice1 (join3 (a + x) (b + x) (a + b + x)) +
        slice2 (join3 (a + x) (b + x) (a + b + x)) ∈ extCyclicHamming8 g1Bin
      rw [hs.right.left, hs.right.right, zmod2_turyn_inv1, ← range_hamMap]
      exact ⟨_, rfl⟩
    · change slice0 (join3 (a + x) (b + x) (a + b + x)) +
        slice2 (join3 (a + x) (b + x) (a + b + x)) ∈ extCyclicHamming8 g1Bin
      rw [hs.left, hs.right.right, zmod2_turyn_inv2, ← range_hamMap]
      exact ⟨_, rfl⟩
    · change slice0 (join3 (a + x) (b + x) (a + b + x)) +
        slice1 (join3 (a + x) (b + x) (a + b + x)) +
        slice2 (join3 (a + x) (b + x) (a + b + x)) ∈ extCyclicHamming8 g2Bin
      rw [hs.left, hs.right.left, hs.right.right, zmod2_turyn_inv3, ← range_hamMap]
      exact ⟨_, rfl⟩
  · intro hw
    rcases hw with ⟨ha, hb, hx⟩
    change slice1 w + slice2 w ∈ extCyclicHamming8 g1Bin at ha
    change slice0 w + slice2 w ∈ extCyclicHamming8 g1Bin at hb
    change slice0 w + slice1 w + slice2 w ∈ extCyclicHamming8 g2Bin at hx
    rw [← range_hamMap] at ha hb hx
    obtain ⟨ta, hta⟩ := ha
    obtain ⟨tb, htb⟩ := hb
    obtain ⟨tx, htx⟩ := hx
    let t : Fin 12 → ZMod 2 := fun i =>
      if h1 : i.val < 4 then ta ⟨i.val, h1⟩
      else if h2 : i.val < 8 then tb ⟨i.val - 4, by omega⟩
      else tx ⟨i.val - 8, by omega⟩
    refine ⟨t, ?_⟩
    have hta' : (fun j : Fin 4 => t ⟨j.val, by omega⟩) = ta := by
      funext j; simp [t, j.isLt]
    have htb' : (fun j : Fin 4 => t ⟨4 + j.val, by omega⟩) = tb := by
      funext j
      have h1 : ¬ (4 + j.val < 4) := by omega
      have h2 : 4 + j.val < 8 := by omega
      simp [t, h1, h2]
    have htx' : (fun j : Fin 4 => t ⟨8 + j.val, by omega⟩) = tx := by
      funext j
      have h1 : ¬ (8 + j.val < 4) := by omega
      have h2 : ¬ (8 + j.val < 8) := by omega
      simp [t, h1, h2]
    change join3 (hamMap g1Bin (fun j => t ⟨j.val, by omega⟩) +
      hamMap g2Bin (fun j => t ⟨8 + j.val, by omega⟩))
      (hamMap g1Bin (fun j => t ⟨4 + j.val, by omega⟩) +
        hamMap g2Bin (fun j => t ⟨8 + j.val, by omega⟩))
      (hamMap g1Bin (fun j => t ⟨j.val, by omega⟩) +
        hamMap g1Bin (fun j => t ⟨4 + j.val, by omega⟩) +
        hamMap g2Bin (fun j => t ⟨8 + j.val, by omega⟩)) = w
    rw [hta', htb', htx', hta, htb, htx]
    conv_rhs => rw [← join3_slice w]
    congr 1
    · exact zmod2_turyn_inv1 (slice0 w) (slice1 w) (slice2 w)
    · exact zmod2_turyn_inv2 (slice0 w) (slice1 w) (slice2 w)
    · rw [add_comm (slice1 w + slice2 w) (slice0 w + slice2 w)]
      exact zmod2_turyn_inv3 (slice0 w) (slice1 w) (slice2 w)

private lemma zmod2_two_mul (s : ZMod 2) : 2 * s = 0 := by
  rcases zmod2_cases s with rfl | rfl <;> decide

private lemma zmod2_turyn_dot_eq (a₁ b₁ x₁ a₂ b₂ x₂ : Fin 8 → ZMod 2) :
    dotProduct (a₁ + x₁) (a₂ + x₂) + dotProduct (b₁ + x₁) (b₂ + x₂) +
      dotProduct (a₁ + b₁ + x₁) (a₂ + b₂ + x₂) =
    dotProduct a₁ b₂ + dotProduct b₁ a₂ + dotProduct x₁ x₂ := by
  simp only [add_dotProduct, dotProduct_add]
  have h0 :
      (dotProduct a₁ a₂ + dotProduct x₁ a₂ + (dotProduct a₁ x₂ + dotProduct x₁ x₂)) +
        (dotProduct b₁ b₂ + dotProduct x₁ b₂ + (dotProduct b₁ x₂ + dotProduct x₁ x₂)) +
        ((dotProduct a₁ a₂ + dotProduct b₁ a₂ + dotProduct x₁ a₂) +
          (dotProduct a₁ b₂ + dotProduct b₁ b₂ + dotProduct x₁ b₂) +
          (dotProduct a₁ x₂ + dotProduct b₁ x₂ + dotProduct x₁ x₂)) =
      2 * (dotProduct a₁ a₂ + dotProduct a₁ x₂ + dotProduct x₁ a₂ + dotProduct x₁ x₂ +
        dotProduct b₁ b₂ + dotProduct b₁ x₂ + dotProduct x₁ b₂) +
        (dotProduct a₁ b₂ + dotProduct b₁ a₂ + dotProduct x₁ x₂) := by ring
  rw [h0, zmod2_two_mul, zero_add]

private lemma codeWordWeight_allOnes8 :
    codeWordWeight (fun _ : Fin 8 => (1 : ZMod 2)) = 8 := by decide

private lemma turynMap_decomp (t : Fin 12 → ZMod 2) :
    ∃ a b x : Fin 8 → ZMod 2,
      a ∈ extCyclicHamming8 g1Bin ∧ b ∈ extCyclicHamming8 g1Bin ∧
      x ∈ extCyclicHamming8 g2Bin ∧
      turynMap t = join3 (a + x) (b + x) (a + b + x) := by
  refine ⟨hamMap g1Bin (fun j => t ⟨j.val, by omega⟩),
    hamMap g1Bin (fun j => t ⟨4 + j.val, by omega⟩),
    hamMap g2Bin (fun j => t ⟨8 + j.val, by omega⟩), ?_, ?_, ?_, rfl⟩
  · rw [← range_hamMap]; exact ⟨_, rfl⟩
  · rw [← range_hamMap]; exact ⟨_, rfl⟩
  · rw [← range_hamMap]; exact ⟨_, rfl⟩

private lemma join3_mem_extBinaryGolay24 {u v z : Fin 8 → ZMod 2}
    (h1 : v + z ∈ extCyclicHamming8 g1Bin) (h2 : u + z ∈ extCyclicHamming8 g1Bin)
    (h3 : u + v + z ∈ extCyclicHamming8 g2Bin) :
    join3 u v z ∈ extBinaryGolay24 := by
  change slice1 (join3 u v z) + slice2 (join3 u v z) ∈ extCyclicHamming8 g1Bin ∧
    slice0 (join3 u v z) + slice2 (join3 u v z) ∈ extCyclicHamming8 g1Bin ∧
    slice0 (join3 u v z) + slice1 (join3 u v z) + slice2 (join3 u v z) ∈
      extCyclicHamming8 g2Bin
  simpa [slice_join3] using ⟨h1, h2, h3⟩

private lemma extBinaryGolay24_finrank_and_dual :
    Module.finrank (ZMod 2) extBinaryGolay24 = 12 ∧
    (∀ y : Fin 24 → ZMod 2,
      (∀ c ∈ extBinaryGolay24, dotProduct c y = 0) ↔ y ∈ extBinaryGolay24) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfr : Module.finrank (ZMod 2) extBinaryGolay24 = 12 := by
    rw [← range_turynMap, LinearMap.finrank_range_of_inj turynMap_injective,
      Module.finrank_fin_fun]
  have hH1 := extCyclicHamming8_g1_props
  have hH2 := extCyclicHamming8_g2_props
  have horth_t : ∀ t₁ t₂ : Fin 12 → ZMod 2, dotProduct (turynMap t₁) (turynMap t₂) = 0 := by
    intro t₁ t₂
    obtain ⟨a₁, b₁, x₁, ha₁, hb₁, hx₁, ht₁⟩ := turynMap_decomp t₁
    obtain ⟨a₂, b₂, x₂, ha₂, hb₂, hx₂, ht₂⟩ := turynMap_decomp t₂
    rw [ht₁, ht₂, join3_dotProduct, zmod2_turyn_dot_eq, hH1.right.left a₁ ha₁ b₂ hb₂,
      hH1.right.left b₁ hb₁ a₂ ha₂, hH2.right.left x₁ hx₁ x₂ hx₂, add_zero, add_zero]
  have hdual : ∀ y : Fin 24 → ZMod 2,
      (∀ c ∈ extBinaryGolay24, dotProduct c y = 0) ↔ y ∈ extBinaryGolay24 := by
    rw [← range_turynMap]
    exact selfDual_of_range_injective turynMap turynMap_injective rfl horth_t
  exact ⟨hfr, hdual⟩

private lemma extBinaryGolay24_wt4 : ∀ c ∈ extBinaryGolay24, 4 ∣ codeWordWeight c := by
  have hH1 := extCyclicHamming8_g1_props
  have hH2 := extCyclicHamming8_g2_props
  have hdual := extBinaryGolay24_finrank_and_dual.right
  intro c hc
  rw [← range_turynMap] at hc
  obtain ⟨t, rfl⟩ := hc
  obtain ⟨a, b, x, ha, hb, hx, ht⟩ := turynMap_decomp t
  have hsplit : turynMap t = join3 a 0 a + join3 0 b b + join3 x x x := by
    rw [ht]
    funext i
    simp only [Pi.add_apply]
    unfold join3
    split_ifs <;> simp
  have hw1 : 4 ∣ codeWordWeight (join3 a 0 a) := by
    rw [join3_weight, codeWordWeight_zero, add_zero]
    have := hH1.right.right a ha
    omega
  have hw2 : 4 ∣ codeWordWeight (join3 0 b b) := by
    rw [join3_weight, codeWordWeight_zero, zero_add]
    have := hH1.right.right b hb
    omega
  have hw3 : 4 ∣ codeWordWeight (join3 x x x) := by
    rw [join3_weight]
    have := hH2.right.right x hx
    omega
  have ho12 : dotProduct (join3 a 0 a) (join3 0 b b) = 0 := by
    rw [join3_dotProduct, dotProduct_zero, zero_dotProduct, zero_add, zero_add]
    exact hH1.right.left a ha b hb
  have hmem12 : join3 a 0 a + join3 0 b b ∈ extBinaryGolay24 :=
    extBinaryGolay24.add_mem
      (join3_mem_extBinaryGolay24 (by simpa using ha)
        (by simp [zmod2_add_self]) (by simp [zmod2_add_self]))
      (join3_mem_extBinaryGolay24 (by simp [zmod2_add_self])
        (by simpa using hb) (by simp [zmod2_add_self]))
  have hmem3 : join3 x x x ∈ extBinaryGolay24 :=
    join3_mem_extBinaryGolay24 (by simp [zmod2_add_self]) (by simp [zmod2_add_self])
      (by simpa [zmod2_add_self] using hx)
  have ho123 : dotProduct (join3 a 0 a + join3 0 b b) (join3 x x x) = 0 :=
    (hdual _).mpr hmem3 _ hmem12
  rw [hsplit]
  exact dvd_four_codeWordWeight_add_zmod2
    (dvd_four_codeWordWeight_add_zmod2 hw1 hw2 ho12) hw3 ho123

private lemma nat_triple_even_sum4 {a b c : ℕ} (hsum : a + b + c = 4)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (hc : c % 2 = 0) :
    (a = 4 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 4 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 4) ∨
    (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 2) := by
  have ha' : a = 0 ∨ a = 2 ∨ a = 4 := by omega
  have hb' : b = 0 ∨ b = 2 ∨ b = 4 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · right; right; left; omega
  · right; right; right; right; right; omega
  · right; left; omega
  · right; right; right; right; left; omega
  · right; right; right; left; omega
  · omega
  · left; omega
  · omega
  · omega

private lemma hamming8_inter_weight_ne_four {w : Fin 8 → ZMod 2}
    (h1 : w ∈ extCyclicHamming8 g1Bin) (h2 : w ∈ extCyclicHamming8 g2Bin)
    (hw : codeWordWeight w = 4) : False := by
  rcases hamming8_inter h1 h2 with rfl | rfl
  · rw [codeWordWeight_zero] at hw; omega
  · rw [codeWordWeight_allOnes8] at hw; omega

private lemma extBinaryGolay24_min8 :
    ∀ c ∈ extBinaryGolay24, c ≠ 0 → 8 ≤ codeWordWeight c := by
  have hH1 := extCyclicHamming8_g1_props
  have hH2 := extCyclicHamming8_g2_props
  intro c hc hne
  have h4 := extBinaryGolay24_wt4 c hc
  have hpos : 0 < codeWordWeight c := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hne)
  by_contra hlt
  have hwc4 : codeWordWeight c = 4 := by omega
  set u := slice0 c
  set v := slice1 c
  set z := slice2 c
  have hcs : c = join3 u v z := (join3_slice c).symm
  have hsum : codeWordWeight u + codeWordWeight v + codeWordWeight z = 4 := by
    rw [← join3_weight, ← hcs, hwc4]
  rcases hc with ⟨hvz, huz, huvz⟩
  change v + z ∈ extCyclicHamming8 g1Bin at hvz
  change u + z ∈ extCyclicHamming8 g1Bin at huz
  change u + v + z ∈ extCyclicHamming8 g2Bin at huvz
  have h4vz : 4 ∣ codeWordWeight (v + z) := hH1.right.right _ hvz
  have h4uz : 4 ∣ codeWordWeight (u + z) := hH1.right.right _ huz
  have h4uvz : 4 ∣ codeWordWeight (u + v + z) := hH2.right.right _ huvz
  have hp1 := even_codeWordWeight_add_zmod2 v z
  have hp2 := even_codeWordWeight_add_zmod2 u z
  have hp3 := even_codeWordWeight_add_zmod2 (u + v) z
  have hp4 := even_codeWordWeight_add_zmod2 u v
  have heu : codeWordWeight u % 2 = 0 := by omega
  have hev : codeWordWeight v % 2 = 0 := by omega
  have hez : codeWordWeight z % 2 = 0 := by omega
  have hcases := nat_triple_even_sum4 hsum heu hev hez
  rcases hcases with ⟨hu4, hv0, hz0⟩ | ⟨hu0, hv4, hz0⟩ | ⟨hu0, hv0, hz4⟩ |
      ⟨hu2, hv2, hz0⟩ | ⟨hu2, hv0, hz2⟩ | ⟨hu0, hv2, hz2⟩
  · rw [codeWordWeight_eq_zero.mp hz0, add_zero] at huz
    rw [codeWordWeight_eq_zero.mp hv0, codeWordWeight_eq_zero.mp hz0, add_zero, add_zero] at huvz
    exact hamming8_inter_weight_ne_four huz huvz hu4
  · rw [codeWordWeight_eq_zero.mp hz0, add_zero] at hvz
    rw [codeWordWeight_eq_zero.mp hu0, codeWordWeight_eq_zero.mp hz0, zero_add, add_zero] at huvz
    exact hamming8_inter_weight_ne_four hvz huvz hv4
  · rw [codeWordWeight_eq_zero.mp hv0, zero_add] at hvz
    rw [codeWordWeight_eq_zero.mp hu0, codeWordWeight_eq_zero.mp hv0, zero_add, zero_add] at huvz
    exact hamming8_inter_weight_ne_four hvz huvz hz4
  · rw [codeWordWeight_eq_zero.mp hz0, add_zero] at h4vz
    omega
  · rw [codeWordWeight_eq_zero.mp hv0, zero_add] at h4vz
    omega
  · rw [codeWordWeight_eq_zero.mp hu0, zero_add] at h4uz
    omega

private lemma extBinaryGolay24_core :
    Module.finrank (ZMod 2) extBinaryGolay24 = 12 ∧
    (∀ y : Fin 24 → ZMod 2,
      (∀ c ∈ extBinaryGolay24, dotProduct c y = 0) ↔ y ∈ extBinaryGolay24) ∧
    (∀ c ∈ extBinaryGolay24, 4 ∣ codeWordWeight c) ∧
    (∀ c ∈ extBinaryGolay24, c ≠ 0 → 8 ≤ codeWordWeight c) ∧
    (fun _ : Fin 24 => (1 : ZMod 2)) ∈ extBinaryGolay24 := by
  have hones : (fun _ : Fin 24 => (1 : ZMod 2)) ∈ extBinaryGolay24 := by
    change slice1 (fun _ => 1) + slice2 (fun _ => 1) ∈ extCyclicHamming8 g1Bin ∧
      slice0 (fun _ => 1) + slice2 (fun _ => 1) ∈ extCyclicHamming8 g1Bin ∧
      slice0 (fun _ => 1) + slice1 (fun _ => 1) + slice2 (fun _ => 1) ∈ extCyclicHamming8 g2Bin
    have h11 : (fun _ : Fin 8 => (1 : ZMod 2)) + (fun _ => 1) = 0 := zmod2_add_self _
    refine ⟨?_, ?_, ?_⟩
    · change (fun _ : Fin 8 => (1 : ZMod 2)) + (fun _ => 1) ∈ extCyclicHamming8 g1Bin
      rw [h11]; exact (extCyclicHamming8 g1Bin).zero_mem
    · change (fun _ : Fin 8 => (1 : ZMod 2)) + (fun _ => 1) ∈ extCyclicHamming8 g1Bin
      rw [h11]; exact (extCyclicHamming8 g1Bin).zero_mem
    · change (fun _ : Fin 8 => (1 : ZMod 2)) + (fun _ => 1) + (fun _ => 1) ∈
        extCyclicHamming8 g2Bin
      rw [h11, zero_add]; exact allOnes8_mem_g2
  exact ⟨extBinaryGolay24_finrank_and_dual.left, extBinaryGolay24_finrank_and_dual.right,
    extBinaryGolay24_wt4, extBinaryGolay24_min8, hones⟩

private def punctureLin (F : Type u) [Semiring F] {m : ℕ} (p : Fin (m + 1)) :
    (Fin (m + 1) → F) →ₗ[F] (Fin m → F) where
  toFun c i := c (p.succAbove i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma codeWordWeight_puncture_add_one {α : Type u} [Zero α] [DecidableEq α] {m : ℕ}
    (p : Fin (m + 1)) (c : Fin (m + 1) → α) :
    codeWordWeight c =
      codeWordWeight (fun i : Fin m => c (p.succAbove i)) + (if c p ≠ 0 then 1 else 0) := by
  unfold codeWordWeight
  simp_rw [Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ p, add_comm]

private lemma codeWordDist_zmod2_eq_weight_add {m : ℕ} (x y : Fin m → ZMod 2) :
    codeWordDist x y = codeWordWeight (x + y) := by
  rw [codeWordDist_sub]; congr 1; funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  rcases zmod2_cases (x i) with ha | ha <;> rcases zmod2_cases (y i) with hb | hb <;>
    rw [ha, hb] <;> decide

private lemma puncture_perfectCode_at {p m k e : ℕ} [Fact (Nat.Prime p)]
    (C : Submodule (ZMod p) (Fin (m + 1) → ZMod p))
    (hfrC : Module.finrank (ZMod p) C = k)
    (hminC : ∀ c ∈ C, c ≠ 0 → 2 * e + 2 ≤ codeWordWeight c)
    (hvol : p ^ k * (∑ j ∈ range (e + 1), m.choose j * (p - 1) ^ j) = p ^ m)
    (pt : Fin (m + 1)) :
    let C' := C.map (punctureLin (ZMod p) pt)
    Module.finrank (ZMod p) C' = k ∧
    (∀ c ∈ C', c ≠ 0 → 2 * e + 1 ≤ codeWordWeight c) ∧
    ∀ [DecidablePred (· ∈ C')],
      (univ.filter fun x : Fin m → ZMod p => x ∈ C').card = p ^ k ∧
      IsPerfectCode e (univ.filter fun x : Fin m → ZMod p => x ∈ C') := by
  set f := punctureLin (ZMod p) pt
  have hinj : Function.Injective (f.domRestrict C) := by
    intro c₁ c₂ h
    ext1
    by_contra hne
    have hsub : c₁.val - c₂.val ∈ C := C.sub_mem c₁.property c₂.property
    have hmin := hminC _ hsub (sub_ne_zero.mpr hne)
    have hp0 : (fun i : Fin m => (c₁.val - c₂.val) (pt.succAbove i)) = 0 := by
      funext i
      exact sub_eq_zero.mpr (congr_fun h i)
    have hwp := codeWordWeight_puncture_add_one pt (c₁.val - c₂.val)
    rw [hp0, codeWordWeight_zero] at hwp
    split_ifs at hwp <;> omega
  have hfr : Module.finrank (ZMod p) (C.map f) = k := by
    have hrg : LinearMap.range (f.domRestrict C) = C.map f := by
      ext x; simp [Submodule.mem_map]
    rw [← hrg, LinearMap.finrank_range_of_inj hinj, hfrC]
  have hmin' : ∀ c ∈ C.map f, c ≠ 0 → 2 * e + 1 ≤ codeWordWeight c := by
    rintro c ⟨w, hw, rfl⟩ hne
    have hw_ne : w ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have hw_min := hminC w hw hw_ne
    have hwp := codeWordWeight_puncture_add_one pt w
    change codeWordWeight w = codeWordWeight (f w) + (if w pt ≠ 0 then 1 else 0) at hwp
    split_ifs at hwp <;> omega
  refine ⟨hfr, hmin', ?_⟩
  intro instDec
  have hcard : (univ.filter fun x : Fin m → ZMod p => x ∈ C.map f).card = p ^ k := by
    rw [card_finset_of_submodule, hfr, ZMod.card]
  refine ⟨hcard, ?_⟩
  apply isPerfectCode_of_minDist_of_card
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [codeWordDist_sub]
    exact hmin' (c₁ - c₂) ((C.map f).sub_mem (Finset.mem_filter.mp hc₁).right
      (Finset.mem_filter.mp hc₂).right) (sub_ne_zero.mpr hne)
  · rw [hcard, ZMod.card]
    exact hvol

private lemma exists_linear_perfectCode_of_at {p m k d e : ℕ} [NeZero p]
    {C : Submodule (ZMod p) (Fin m → ZMod p)}
    (h : Module.finrank (ZMod p) C = k ∧
      (∀ c ∈ C, c ≠ 0 → d ≤ codeWordWeight c) ∧
      ∀ [DecidablePred (· ∈ C)],
        (univ.filter fun x : Fin m → ZMod p => x ∈ C).card = p ^ k ∧
        IsPerfectCode e (univ.filter fun x : Fin m → ZMod p => x ∈ C)) :
    ∃ (C₀ : Submodule (ZMod p) (Fin m → ZMod p)) (Cfin : Finset (Fin m → ZMod p)),
      (∀ x : Fin m → ZMod p, x ∈ Cfin ↔ x ∈ C₀) ∧
      Module.finrank (ZMod p) C₀ = k ∧
      (∀ c ∈ C₀, c ≠ 0 → d ≤ codeWordWeight c) ∧
      Cfin.card = p ^ k ∧
      IsPerfectCode e Cfin := by
  classical
  exact ⟨C, univ.filter (· ∈ C), fun _ => by simp, h.left, h.right.left,
    (h.right.right).left, (h.right.right).right⟩

private lemma card_filter_succAbove_mem {m : ℕ} (p : Fin (m + 1)) (T : Finset (Fin (m + 1)))
    (hp : p ∉ T) :
    (univ.filter fun i : Fin m => p.succAbove i ∈ T).card = T.card := by
  refine Finset.card_bij (fun i _ => p.succAbove i) ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.mp hi).right
  · intro i₁ _ i₂ _ heq; exact Fin.succAbove_right_injective heq
  · intro q hq
    have hqp : q ≠ p := fun h => hp (h ▸ hq)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hq⟩, rfl⟩

private lemma exists_puncture_closest_codeword {F : Type u} [Ring F] [Fintype F] [DecidableEq F]
    {m d e wz : ℕ} (C : Submodule F (Fin (m + 1) → F)) (p : Fin (m + 1))
    [DecidablePred (· ∈ C.map (punctureLin F p))]
    (hperf : IsPerfectCode e (univ.filter fun x : Fin m → F => x ∈ C.map (punctureLin F p)))
    {z : Fin m → F} (hwt_z : codeWordWeight z = wz) (he : e < wz)
    (hmin : ∀ c ∈ C, c ≠ 0 → d ≤ codeWordWeight c) :
    ∃ c ∈ C, codeWordDist z (punctureLin F p c) ≤ e ∧ c ≠ 0 ∧ d ≤ codeWordWeight c ∧
      codeWordWeight (punctureLin F p c) ≤ wz + e ∧
      codeWordWeight c =
        codeWordWeight (punctureLin F p c) + (if c p ≠ 0 then 1 else 0) := by
  obtain ⟨c', ⟨hc'C, hdist⟩, _⟩ := hperf z
  obtain ⟨c, hcC, rfl⟩ := (Finset.mem_filter.mp hc'C).right
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, map_zero, codeWordDist_zero, hwt_z] at hdist
    omega
  have hfc_le : codeWordWeight (punctureLin F p c) ≤ wz + e := by
    have htri := codeWordDist_triangle (punctureLin F p c) z 0
    rw [codeWordDist_zero, codeWordDist_zero, codeWordDist_comm _ z] at htri
    omega
  exact ⟨c, hcC, hdist, hc_ne, hmin c hcC hc_ne, hfc_le, codeWordWeight_puncture_add_one p c⟩

private lemma isSteinerSystem_codeword_supports {F : Type u} [Semiring F] [Fintype F]
    [DecidableEq F] {t k v : ℕ} (C : Submodule F (Fin v → F)) [DecidablePred (· ∈ C)]
    (hex : ∀ T : Finset (Fin v), T.card = t →
      ∃ c ∈ C, codeWordWeight c = k ∧ T ⊆ univ.filter fun i => c i ≠ 0)
    (huniq : ∀ T : Finset (Fin v), T.card = t → ∀ c₁ c₂ : Fin v → F,
      c₁ ∈ C → codeWordWeight c₁ = k → c₂ ∈ C → codeWordWeight c₂ = k →
      T ⊆ (univ.filter fun i => c₁ i ≠ 0) → T ⊆ (univ.filter fun i => c₂ i ≠ 0) →
      (univ.filter fun i => c₁ i ≠ 0) = (univ.filter fun i => c₂ i ≠ 0)) :
    IsSteinerSystem t k v
      ((univ.filter fun c : Fin v → F => c ∈ C ∧ codeWordWeight c = k).image
        fun c => univ.filter fun i : Fin v => c i ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Finset.mem_filter.mp hc).right.right
  · intro T hTcard
    obtain ⟨c, hcC, hwc, hTsub⟩ := hex T hTcard
    refine ⟨univ.filter fun i => c i ≠ 0,
      ⟨Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨mem_univ c, hcC, hwc⟩, rfl⟩, hTsub⟩, ?_⟩
    rintro B ⟨hB, hTB⟩
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hB
    rcases (Finset.mem_filter.mp hc₂).right with ⟨hc₂C, hwc₂⟩
    exact huniq T hTcard c₂ c hc₂C hwc₂ hcC hwc hTB hTsub

private lemma weight_zero_or_ge_of_minWeight {F : Type u} [Zero F] [DecidableEq F] {m d : ℕ}
    {c : Fin m → F} (hmin : c ≠ 0 → d ≤ codeWordWeight c) :
    codeWordWeight c = 0 ∨ d ≤ codeWordWeight c := by
  by_cases h0 : c = 0
  · left; rw [h0, codeWordWeight_zero]
  · right; exact hmin h0

private lemma card_of_isSteinerSystem_eq {t k v b : ℕ} {ℬ : Finset (Finset (Fin v))}
    (hS : IsSteinerSystem t k v ℬ) (hpos : 0 < k.choose t) (heq : b * k.choose t = v.choose t) :
    ℬ.card = b :=
  Nat.eq_of_mul_eq_mul_right hpos ((card_mul_choose_of_isSteinerSystem hS).trans heq.symm)

private lemma card_submodule_weight_zero {F : Type u} [Semiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} (C : Submodule F (Fin m → F)) [DecidablePred (· ∈ C)] :
    (univ.filter fun c : Fin m → F => c ∈ C ∧ codeWordWeight c = 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton, codeWordWeight_eq_zero]
  exact ⟨fun h => h.right, fun h => ⟨h ▸ C.zero_mem, h⟩⟩

private lemma submodule_card_and_weightSum_eq {F : Type u} [Semiring F] [Fintype F]
    [DecidableEq F] {m : ℕ} (C : Submodule F (Fin m → F)) [DecidablePred (· ∈ C)]
    (ws : Finset ℕ) (hws : ∀ c ∈ C, codeWordWeight c ∈ ws) :
    (univ.filter fun c : Fin m → F => c ∈ C).card =
      ∑ w ∈ ws, (univ.filter fun c : Fin m → F => c ∈ C ∧ codeWordWeight c = w).card ∧
    ∑ c ∈ univ.filter (fun c : Fin m → F => c ∈ C), codeWordWeight c =
      ∑ w ∈ ws, (univ.filter fun c : Fin m → F => c ∈ C ∧ codeWordWeight c = w).card * w := by
  have hfilt : ∀ w, (univ.filter fun c : Fin m → F => c ∈ C ∧ codeWordWeight c = w) =
      (univ.filter fun c : Fin m → F => c ∈ C).filter fun c => codeWordWeight c = w := by
    intro w; ext c; simp
  have hpart : (univ.filter fun c : Fin m → F => c ∈ C) =
      ws.biUnion fun w =>
        (univ.filter fun c : Fin m → F => c ∈ C).filter fun c => codeWordWeight c = w := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun hc => ⟨codeWordWeight c, hws c hc, hc, rfl⟩, fun ⟨_, _, hc, _⟩ => hc⟩
  have hdisj := pairwiseDisjoint_filter_eq (univ.filter fun c : Fin m → F => c ∈ C) ws
    codeWordWeight
  simp_rw [hfilt]
  refine ⟨by conv_lhs => rw [hpart, Finset.card_biUnion hdisj], ?_⟩
  conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).right,
    Finset.sum_const, smul_eq_mul]

private lemma binaryGolay23_at (p : Fin 24) :
    let C := extBinaryGolay24.map (punctureLin (ZMod 2) p)
    Module.finrank (ZMod 2) C = 12 ∧
    (∀ c ∈ C, c ≠ 0 → 7 ≤ codeWordWeight c) ∧
    ∀ [DecidablePred (· ∈ C)],
      (univ.filter fun x : Fin 23 → ZMod 2 => x ∈ C).card = 2 ^ 12 ∧
      IsPerfectCode 3 (univ.filter fun x : Fin 23 → ZMod 2 => x ∈ C) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcore := extBinaryGolay24_core
  exact puncture_perfectCode_at (e := 3) extBinaryGolay24 hcore.left hcore.right.right.right.left
    (by decide) p

/-- Perfect binary Golay `[23, 12, 7]_2` code obtained by puncturing `extBinaryGolay24`. -/
theorem exists_binaryGolay23_perfect :
    ∃ (C : Submodule (ZMod 2) (Fin 23 → ZMod 2)) (Cfin : Finset (Fin 23 → ZMod 2)),
      (∀ x : Fin 23 → ZMod 2, x ∈ Cfin ↔ x ∈ C) ∧
      Module.finrank (ZMod 2) C = 12 ∧
      (∀ c ∈ C, c ≠ 0 → 7 ≤ codeWordWeight c) ∧
      Cfin.card = 2 ^ 12 ∧
      IsPerfectCode 3 Cfin :=
  exists_linear_perfectCode_of_at (binaryGolay23_at (Fin.last 23))

private lemma octads_isSteinerSystem [DecidablePred (· ∈ extBinaryGolay24)] :
    let ℬ : Finset (Finset (Fin 24)) :=
      (univ.filter fun c : Fin 24 → ZMod 2 =>
        c ∈ extBinaryGolay24 ∧ codeWordWeight c = 8).image
        (fun c => univ.filter fun i : Fin 24 => c i ≠ 0)
    ℬ.card = 759 ∧ IsSteinerSystem 5 8 24 ℬ := by
  classical
  have hcore := extBinaryGolay24_core
  have hS : IsSteinerSystem 5 8 24
      ((univ.filter fun c : Fin 24 → ZMod 2 =>
        c ∈ extBinaryGolay24 ∧ codeWordWeight c = 8).image
        (fun c => univ.filter fun i : Fin 24 => c i ≠ 0)) := by
    apply isSteinerSystem_codeword_supports extBinaryGolay24
    · intro T hTcard
      obtain ⟨p, hpT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      let z : Fin 23 → ZMod 2 := fun i => if p.succAbove i ∈ T then 1 else 0
      have hwt_z : codeWordWeight z = 4 := by
        have hfilt : (univ.filter fun i : Fin 23 => z i ≠ 0) =
            (univ.filter fun i : Fin 23 => p.succAbove i ∈ T.erase p) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_erase, z]
          by_cases h : p.succAbove i ∈ T <;> simp [h]
        change (univ.filter fun i : Fin 23 => z i ≠ 0).card = 4
        rw [hfilt, card_filter_succAbove_mem p (T.erase p) (Finset.notMem_erase p T),
          Finset.card_erase_of_mem hpT, hTcard]
      obtain ⟨c, hcG, hdist, _, hc_ge8, hfc_le7, hwp⟩ := exists_puncture_closest_codeword
        extBinaryGolay24 p ((binaryGolay23_at p).right.right).right hwt_z (by omega)
        hcore.right.right.right.left
      set f := punctureLin (ZMod 2) p
      have hcp : c p ≠ 0 := by
        intro h0
        simp only [h0, ne_eq, not_true_eq_false, ite_false, add_zero] at hwp
        omega
      have hwc8 : codeWordWeight c = 8 := by
        simp only [hcp, ne_eq, not_false_eq_true, ite_true] at hwp; omega
      have hwfc7 : codeWordWeight (f c) = 7 := by
        simp only [hcp, ne_eq, not_false_eq_true, ite_true] at hwp; omega
      refine ⟨c, hcG, hwc8, ?_⟩
      have hadd := codeWordWeight_add_zmod2 z (f c)
      have hdz := codeWordDist_zmod2_eq_weight_add z (f c)
      have hinter_eq :
          (univ.filter fun i : Fin 23 => z i ≠ 0 ∧ f c i ≠ 0) =
            (univ.filter fun i : Fin 23 => z i ≠ 0) :=
        Finset.eq_of_subset_of_card_le
          (fun i hi => Finset.mem_filter.mpr ⟨mem_univ i, (Finset.mem_filter.mp hi).right.left⟩)
          (by change codeWordWeight z ≤ _; omega)
      intro q hqT
      simp only [mem_filter, mem_univ, true_and]
      by_cases hqp : q = p
      · exact hqp ▸ hcp
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
        have hi : i ∈ univ.filter fun k : Fin 23 => z k ≠ 0 := by simp [z, hqT]
        rw [← hinter_eq] at hi
        exact (Finset.mem_filter.mp hi).right.right
    · intro T hTcard c₂ c hc₂G hwc₂8 hcG hwc8 hTB hTsub
      by_contra hne
      have hcne : c₂ ≠ c := fun heq => hne (by rw [heq])
      have hdiff_ne : c₂ + c ≠ 0 := by
        intro h0
        apply hcne
        funext i
        have hi : c₂ i + c i = 0 := congr_fun h0 i
        rcases zmod2_cases (c₂ i) with ha | ha <;> rcases zmod2_cases (c i) with hb | hb
        · rw [ha, hb]
        · rw [ha, hb] at hi; exact absurd hi (by decide)
        · rw [ha, hb] at hi; exact absurd hi (by decide)
        · rw [ha, hb]
      have hdiff8 : 8 ≤ codeWordWeight (c₂ + c) :=
        hcore.right.right.right.left (c₂ + c) (extBinaryGolay24.add_mem hc₂G hcG) hdiff_ne
      have hadd := codeWordWeight_add_zmod2 c₂ c
      have h5 : 5 ≤ (univ.filter fun i : Fin 24 => c₂ i ≠ 0 ∧ c i ≠ 0).card := by
        rw [← hTcard]
        exact Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨mem_univ i,
            (Finset.mem_filter.mp (hTB hi)).right, (Finset.mem_filter.mp (hTsub hi)).right⟩
      omega
  exact ⟨card_of_isSteinerSystem_eq hS (by decide) (by decide), hS⟩

/-- Witt–Golay Steiner system `S(5, 8, 24)` formed by the `759` octads of `extBinaryGolay24`. -/
theorem exists_steinerSystem_5_8_24 :
    ∃ ℬ : Finset (Finset (Fin 24)), ℬ.card = 759 ∧ IsSteinerSystem 5 8 24 ℬ := by
  classical
  exact ⟨_, octads_isSteinerSystem⟩

private lemma zmod2_one_add_ind (x : ZMod 2) :
    (if x + 1 ≠ 0 then 1 else 0) + (if x ≠ 0 then 1 else 0) = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

/-- Extended binary Golay `[24, 12, 8]_2` properties: dimension `12`, self-duality, doubly-even
weights, minimum weight `8`, and exact weight distribution `(1, 759, 2576, 759, 1)`. -/
theorem extBinaryGolay24_properties [DecidablePred (· ∈ extBinaryGolay24)] :
    Module.finrank (ZMod 2) extBinaryGolay24 = 12 ∧
    (∀ y : Fin 24 → ZMod 2,
      (∀ c ∈ extBinaryGolay24, dotProduct c y = 0) ↔ y ∈ extBinaryGolay24) ∧
    (∀ c ∈ extBinaryGolay24, 4 ∣ codeWordWeight c) ∧
    (∀ c ∈ extBinaryGolay24, c ≠ 0 → 8 ≤ codeWordWeight c) ∧
    (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 8).card = 759 ∧
    (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 12).card = 2576 ∧
    (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 16).card = 759 ∧
    (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 24).card = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcore := extBinaryGolay24_core
  have hA8 : (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 8).card = 759 := by
    have ho := octads_isSteinerSystem.left
    rw [Finset.card_image_of_injOn] at ho
    · exact ho
    · intro c₁ _ c₂ _ heq
      funext i
      have hiff : c₁ i ≠ 0 ↔ c₂ i ≠ 0 := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      rcases zmod2_cases (c₁ i) with ha | ha <;> rcases zmod2_cases (c₂ i) with hb | hb <;>
        simp [ha, hb] at hiff ⊢
  let ones : Fin 24 → ZMod 2 := fun _ => 1
  have hones : ones ∈ extBinaryGolay24 := hcore.right.right.right.right
  have hones_add : ones + ones = 0 := by
    funext i
    exact zmod2_add_self_elem 1
  have hwt_add_ones : ∀ c : Fin 24 → ZMod 2, codeWordWeight (c + ones) = 24 - codeWordWeight c := by
    intro c
    have hsum : codeWordWeight (c + ones) + codeWordWeight c = 24 := by
      unfold codeWordWeight
      simp_rw [Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin 24,
          (if (c + ones) i ≠ 0 then 1 else 0) + (if c i ≠ 0 then 1 else 0) = 1 :=
        fun i => zmod2_one_add_ind (c i)
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      simp
    omega
  have hsymm : ∀ w : ℕ, w ≤ 24 →
      (univ.filter fun c : Fin 24 → ZMod 2 =>
        c ∈ extBinaryGolay24 ∧ codeWordWeight c = 24 - w).card =
      (univ.filter fun c : Fin 24 → ZMod 2 =>
        c ∈ extBinaryGolay24 ∧ codeWordWeight c = w).card := by
    intro w hw
    refine Finset.card_bij (fun c _ => c + ones) ?_ ?_ ?_
    · intro c hc
      rcases (Finset.mem_filter.mp hc).right with ⟨hcG, hwc⟩
      exact Finset.mem_filter.mpr ⟨mem_univ _, extBinaryGolay24.add_mem hcG hones, by
        rw [hwt_add_ones, hwc]; omega⟩
    · intro c₁ _ c₂ _ heq
      have : (c₁ + ones) + ones = (c₂ + ones) + ones := congr_arg (· + ones) heq
      simpa [add_assoc, hones_add] using this
    · intro c hc
      rcases (Finset.mem_filter.mp hc).right with ⟨hcG, hwc⟩
      refine ⟨c + ones, Finset.mem_filter.mpr ⟨mem_univ _, extBinaryGolay24.add_mem hcG hones, by
        rw [hwt_add_ones, hwc]⟩, ?_⟩
      simp [add_assoc, hones_add]
  have hA0 := card_submodule_weight_zero extBinaryGolay24
  have hA24 : (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 24).card = 1 := by
    simpa using (hsymm 0 (by omega)).trans hA0
  have hA16 : (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 16).card = 759 := by
    simpa using (hsymm 8 (by omega)).trans hA8
  have hA12 : (univ.filter fun c : Fin 24 → ZMod 2 =>
      c ∈ extBinaryGolay24 ∧ codeWordWeight c = 12).card = 2576 := by
    have htot : (univ.filter fun c : Fin 24 → ZMod 2 => c ∈ extBinaryGolay24).card = 4096 := by
      rw [card_finset_of_submodule, hcore.left, ZMod.card]
      rfl
    have hws : ∀ c ∈ extBinaryGolay24, codeWordWeight c ∈ ({0, 8, 12, 16, 24} : Finset ℕ) := by
      intro c hcG
      have h4 := hcore.right.right.left c hcG
      have hle24 : codeWordWeight c ≤ 24 := codeWordDist_le_length c 0
      have hge8 := weight_zero_or_ge_of_minWeight (hcore.right.right.right.left c hcG)
      have hge8' := weight_zero_or_ge_of_minWeight
        (hcore.right.right.right.left (c + ones) (extBinaryGolay24.add_mem hcG hones))
      rw [hwt_add_ones] at hge8'
      simp only [mem_insert, mem_singleton]; omega
    have hcard_eq := (submodule_card_and_weightSum_eq extBinaryGolay24 {0, 8, 12, 16, 24} hws).left
    rw [htot] at hcard_eq
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true] at hcard_eq
    rw [hA0, hA8, hA16, hA24] at hcard_eq
    omega
  exact ⟨hcore.left, hcore.right.left, hcore.right.right.left, hcore.right.right.right.left,
    hA8, hA12, hA16, hA24⟩

/-- Symmetric `6 × 6` Paley-5 conference matrix entry over `ZMod 3` (`A^T = A`, `A^2 = -I_6`). -/
@[expose] def paley5Entry (r c : Fin 6) : ZMod 3 :=
  if r = c then 0
  else if r.val = 0 ∨ c.val = 0 then 1
  else if (c.val + 5 - r.val) % 5 = 1 ∨ (c.val + 5 - r.val) % 5 = 4 then 1
  else 2

/-- Extended ternary Golay `[12, 6, 6]_3` symmetry code `rowSpace [I_6 | A_5]`. -/
@[expose] def extTernaryGolay12 : Submodule (ZMod 3) (Fin 12 → ZMod 3) :=
  Submodule.span (ZMod 3)
    (Set.range fun r : Fin 6 => fun j : Fin 12 =>
      if hj : j.val < 6 then (if j.val = r.val then 1 else 0)
      else paley5Entry r ⟨j.val - 6, by omega⟩)

private def paleyGen (r : Fin 6) : Fin 12 → ZMod 3 :=
  fun j =>
    if hj : j.val < 6 then (if j.val = r.val then 1 else 0)
    else paley5Entry r ⟨j.val - 6, by omega⟩

private def golay12Map : (Fin 6 → ZMod 3) →ₗ[ZMod 3] (Fin 12 → ZMod 3) where
  toFun u := ∑ r : Fin 6, u r • paleyGen r
  map_add' u v := by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' s u := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma range_golay12Map : LinearMap.range golay12Map = extTernaryGolay12 := by
  unfold extTernaryGolay12
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    change ∑ r : Fin 6, u r • paleyGen r ∈ _
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (show paleyGen r ∈ Set.range paleyGen from ⟨r, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    refine ⟨(Pi.single r (1 : ZMod 3) : Fin 6 → ZMod 3), ?_⟩
    change ∑ s : Fin 6, (Pi.single r (1 : ZMod 3) : Fin 6 → ZMod 3) s • paleyGen s = paleyGen r
    simp [Pi.single_apply]

private lemma golay12Map_left (u : Fin 6 → ZMod 3) (i : Fin 6) :
    golay12Map u ⟨i.val, by omega⟩ = u i := by
  change ∑ r : Fin 6, u r * paleyGen r ⟨i.val, by omega⟩ = u i
  rw [Finset.sum_eq_single i]
  · simp [paleyGen, i.isLt]
  · intro r _ hne
    have hval : i.val ≠ r.val := fun h => hne (Fin.ext h.symm)
    simp [paleyGen, i.isLt, hval]
  · intro h; exact absurd (mem_univ i) h

private lemma golay12Map_right (u : Fin 6 → ZMod 3) (k : Fin 6) :
    golay12Map u ⟨6 + k.val, by omega⟩ = ∑ r : Fin 6, u r * paley5Entry r k := by
  change ∑ r : Fin 6, u r * paleyGen r ⟨6 + k.val, by omega⟩ = _
  refine Finset.sum_congr rfl fun r _ => ?_
  have h6 : ¬ (6 + k.val < 6) := by omega
  simp [paleyGen, h6]

private lemma golay12Map_injective : Function.Injective golay12Map := by
  intro u v h
  funext i
  rw [← golay12Map_left u i, ← golay12Map_left v i, h]

private lemma paley5Entry_symm (r c : Fin 6) : paley5Entry r c = paley5Entry c r := by
  fin_cases r <;> fin_cases c <;> decide

private lemma paley5Entry_dot (r c : Fin 6) :
    ∑ k : Fin 6, paley5Entry r k * paley5Entry c k = if r = c then 2 else 0 := by
  fin_cases r <;> fin_cases c <;> decide

private lemma paley5Entry_eq_zero_iff (r c : Fin 6) : paley5Entry r c = 0 ↔ r = c := by
  fin_cases r <;> fin_cases c <;> decide

private lemma sum_fin12_split {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    (∑ i : Fin 12, f i) =
      (∑ i : Fin 6, f ⟨i.val, by omega⟩) + (∑ i : Fin 6, f ⟨6 + i.val, by omega⟩) := by
  have h := Fin.sum_univ_add (f := fun i : Fin (6 + 6) => f ⟨i.val, by omega⟩)
  simpa [Fin.natAdd, Fin.castAdd, Nat.add_comm] using h

private lemma paleyGen_orth (r c : Fin 6) : dotProduct (paleyGen r) (paleyGen c) = 0 := by
  unfold dotProduct
  rw [sum_fin12_split]
  have hleft : ∑ i : Fin 6, paleyGen r ⟨i.val, by omega⟩ * paleyGen c ⟨i.val, by omega⟩ =
      if r = c then 1 else 0 := by
    by_cases hrc : r = c
    · subst hrc
      simp only [ite_true]
      rw [Finset.sum_eq_single r]
      · simp [paleyGen, r.isLt]
      · intro i _ hne
        have : i.val ≠ r.val := fun h => hne (Fin.ext h)
        simp [paleyGen, i.isLt, this]
      · intro h; exact absurd (mem_univ r) h
    · simp only [hrc, ite_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hir : i.val = r.val
      · have hrc' : r.val ≠ c.val := fun h => hrc (Fin.ext h)
        simp [paleyGen, hir, hrc']
      · simp [paleyGen, hir]
  have hright : ∑ i : Fin 6, paleyGen r ⟨6 + i.val, by omega⟩ * paleyGen c ⟨6 + i.val, by omega⟩ =
      if r = c then 2 else 0 := by
    have h6 : ∀ i : Fin 6, ¬ (6 + i.val < 6) := fun i => by omega
    simpa [paleyGen, h6] using paley5Entry_dot r c
  rw [hleft, hright]
  split_ifs <;> decide

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide
private lemma zmod3_mul_two_eq_zero {a : ZMod 3} (h : 2 * a = 0) : a = 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
private lemma zmod3_mul_two_ne_zero_iff (a : ZMod 3) : (2 : ZMod 3) * a ≠ 0 ↔ a ≠ 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide
private lemma zmod3_eq_or_eq_neg {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) : a = b ∨ a = -b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    first | exact absurd rfl ha | exact absurd rfl hb | decide
private lemma zmod3_eq_zero_of_eq_neg {a : ZMod 3} (h : a = -a) : a = 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
private lemma paleyGen1_at6_ne_zero : paleyGen 1 ⟨6, by omega⟩ ≠ 0 := by decide

private lemma zmod3_dotProduct_self {m : ℕ} (c : Fin m → ZMod 3) :
    dotProduct c c = (codeWordWeight c : ZMod 3) := by
  unfold dotProduct codeWordWeight
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod3_cases (c i) with hx | hx | hx <;> rw [hx] <;> decide

private lemma extTernaryGolay12_core :
    Module.finrank (ZMod 3) extTernaryGolay12 = 6 ∧
    (∀ y : Fin 12 → ZMod 3,
      (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12) ∧
    (∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c) ∧
    (∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfr : Module.finrank (ZMod 3) extTernaryGolay12 = 6 := by
    rw [← range_golay12Map, LinearMap.finrank_range_of_inj golay12Map_injective,
      Module.finrank_fin_fun]
  have horth : ∀ u v : Fin 6 → ZMod 3, dotProduct (golay12Map u) (golay12Map v) = 0 := by
    intro u v
    change dotProduct (∑ r : Fin 6, u r • paleyGen r) (∑ c : Fin 6, v c • paleyGen c) = 0
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [smul_dotProduct, dotProduct_sum]
    rw [Finset.sum_eq_zero fun c _ => by rw [dotProduct_smul, paleyGen_orth, smul_zero], smul_zero]
  have hdual : ∀ y : Fin 12 → ZMod 3,
      (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12 := by
    rw [← range_golay12Map]
    exact selfDual_of_range_injective golay12Map golay12Map_injective rfl horth
  have hwt3 : ∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c := by
    intro c hc
    have h0 : dotProduct c c = 0 := (hdual c).mpr hc c hc
    rw [zmod3_dotProduct_self, ZMod.natCast_eq_zero_iff] at h0
    exact h0
  have hwt_split : ∀ u : Fin 6 → ZMod 3,
      codeWordWeight (golay12Map u) =
        codeWordWeight u +
        codeWordWeight (fun k : Fin 6 => ∑ r : Fin 6, u r * paley5Entry r k) := by
    intro u
    unfold codeWordWeight
    simp_rw [Finset.card_filter]
    rw [sum_fin12_split]
    have hL : ∑ i : Fin 6, (if golay12Map u ⟨i.val, by omega⟩ ≠ 0 then 1 else 0) =
        ∑ i : Fin 6, if u i ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [golay12Map_left]
    have hR : ∑ k : Fin 6, (if golay12Map u ⟨6 + k.val, by omega⟩ ≠ 0 then 1 else 0) =
        ∑ k : Fin 6, if (∑ r : Fin 6, u r * paley5Entry r k) ≠ 0 then 1 else 0 :=
      Finset.sum_congr rfl fun k _ => by rw [golay12Map_right]
    rw [hL, hR]
  have hwt_one : ∀ u : Fin 6 → ZMod 3, codeWordWeight u = 1 →
      codeWordWeight (golay12Map u) = 6 := by
    intro u hu1
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hu1
    have hur0 : u r₀ ≠ 0 := by
      have : r₀ ∈ univ.filter fun i => u i ≠ 0 := by rw [hr₀]; exact mem_singleton_self r₀
      exact (Finset.mem_filter.mp this).right
    have hu_other : ∀ r : Fin 6, r ≠ r₀ → u r = 0 := by
      intro r hne
      by_contra hnz
      have : r ∈ univ.filter fun i => u i ≠ 0 := Finset.mem_filter.mpr ⟨mem_univ r, hnz⟩
      rw [hr₀, mem_singleton] at this
      exact hne this
    rw [hwt_split, hu1]
    have hv5 : codeWordWeight (fun k : Fin 6 => ∑ r : Fin 6, u r * paley5Entry r k) = 5 := by
      have hfilt : (univ.filter fun k : Fin 6 =>
          (∑ r : Fin 6, u r * paley5Entry r k) ≠ 0) = univ.erase r₀ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        rw [Finset.sum_eq_single r₀ (fun r _ hne => by rw [hu_other r hne, zero_mul])
          (fun h => absurd (mem_univ r₀) h)]
        rw [mul_ne_zero_iff]
        simp [hur0, paley5Entry_eq_zero_iff, ne_comm]
      unfold codeWordWeight
      rw [hfilt, Finset.card_erase_of_mem (mem_univ r₀)]
      decide
    rw [hv5]
  have hmin6 : ∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c := by
    intro c hc hne
    have h3 := hwt3 c hc
    have hpos : 0 < codeWordWeight c := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hne)
    by_contra hlt
    have hwc3 : codeWordWeight c = 3 := by omega
    rw [← range_golay12Map] at hc
    obtain ⟨u, rfl⟩ := hc
    set v : Fin 6 → ZMod 3 := fun k => ∑ r : Fin 6, u r * paley5Entry r k
    have hsum : codeWordWeight u + codeWordWeight v = 3 := by rw [← hwt_split u, hwc3]
    by_cases hu : codeWordWeight u ≤ 1
    · have hu1 : codeWordWeight u = 1 := by
        by_contra hne1
        have hu0 : u = 0 := codeWordWeight_eq_zero.mp (by omega)
        exact hne (by rw [hu0, map_zero])
      have := hwt_one u hu1
      omega
    · have hswap : (fun i : Fin 6 => ∑ k : Fin 6, v k * paley5Entry k i) =
          fun i => 2 * u i := by
        funext i
        simp only [v, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc ∑ r : Fin 6, ∑ k : Fin 6, u r * paley5Entry r k * paley5Entry k i
            = ∑ r : Fin 6, u r * ∑ k : Fin 6, paley5Entry r k * paley5Entry i k := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [paley5Entry_symm k i, mul_assoc]
          _ = ∑ r : Fin 6, u r * (if r = i then 2 else 0) := by
              refine Finset.sum_congr rfl fun r _ => by rw [paley5Entry_dot]
          _ = 2 * u i := by simp [mul_comm]
      have hv1 : codeWordWeight v = 1 := by
        by_contra hne1
        have hv0 : v = 0 := codeWordWeight_eq_zero.mp (by omega)
        have hu0 : u = 0 := by
          funext i
          have h0 : 2 * u i = 0 := by simpa [hv0] using (congr_fun hswap i).symm
          exact zmod3_mul_two_eq_zero h0
        exact hne (by rw [hu0, map_zero])
      have hwt2u : codeWordWeight (fun i : Fin 6 => (2 : ZMod 3) * u i) = codeWordWeight u := by
        unfold codeWordWeight
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact zmod3_mul_two_ne_zero_iff (u i)
      have hv6 := hwt_one v hv1
      rw [hwt_split v, hswap, hwt2u] at hv6
      omega
  exact ⟨hfr, hdual, hwt3, hmin6⟩

private lemma ternaryGolay11_at (p : Fin 12) :
    let C := extTernaryGolay12.map (punctureLin (ZMod 3) p)
    Module.finrank (ZMod 3) C = 6 ∧
    (∀ c ∈ C, c ≠ 0 → 5 ≤ codeWordWeight c) ∧
    ∀ [DecidablePred (· ∈ C)],
      (univ.filter fun x : Fin 11 → ZMod 3 => x ∈ C).card = 3 ^ 6 ∧
      IsPerfectCode 2 (univ.filter fun x : Fin 11 → ZMod 3 => x ∈ C) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcore := extTernaryGolay12_core
  exact puncture_perfectCode_at (e := 2) extTernaryGolay12 hcore.left hcore.right.right.right
    (by decide) p

/-- Perfect ternary Golay `[11, 6, 5]_3` code obtained by puncturing `extTernaryGolay12`. -/
theorem exists_ternaryGolay11_perfect :
    ∃ (C : Submodule (ZMod 3) (Fin 11 → ZMod 3)) (Cfin : Finset (Fin 11 → ZMod 3)),
      (∀ x : Fin 11 → ZMod 3, x ∈ Cfin ↔ x ∈ C) ∧
      Module.finrank (ZMod 3) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 5 ≤ codeWordWeight c) ∧
      Cfin.card = 3 ^ 6 ∧
      IsPerfectCode 2 Cfin :=
  exists_linear_perfectCode_of_at (ternaryGolay11_at (Fin.last 11))

private lemma codeWordWeight_add_le_dist_add_two_inter {α : Type u} [Zero α] [DecidableEq α]
    {m : ℕ} (x y : Fin m → α) :
    codeWordWeight x + codeWordWeight y ≤
      codeWordDist x y + 2 * (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card := by
  unfold codeWordWeight codeWordDist
  simp_rw [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x i = 0 <;> by_cases hy : y i = 0
  · simp [hx, hy]
  · simp [hx, hy, Ne.symm hy]
  · simp [hx, hy]
  · by_cases hxy : x i = y i <;> simp [hx, hy, hxy]

private def supp12 (c : Fin 12 → ZMod 3) : Finset (Fin 12) :=
  univ.filter fun i => c i ≠ 0

private lemma ternaryGolay12_same_supp {c₁ c₂ : Fin 12 → ZMod 3}
    (h1G : c₁ ∈ extTernaryGolay12) (hw1 : codeWordWeight c₁ = 6)
    (h2G : c₂ ∈ extTernaryGolay12) (hseq : supp12 c₁ = supp12 c₂) :
    c₁ = c₂ ∨ c₁ = -c₂ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcore := extTernaryGolay12_core
  have hne : (supp12 c₁).Nonempty := Finset.card_pos.mp (by change codeWordWeight c₁ > 0; omega)
  obtain ⟨i₀, hi₀⟩ := hne
  have h1i : c₁ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).right
  have hi₀2 : i₀ ∈ supp12 c₂ := hseq ▸ hi₀
  have h2i : c₂ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀2).right
  let lam : ZMod 3 := c₁ i₀ * (c₂ i₀)⁻¹
  have hdiff_mem : c₁ - lam • c₂ ∈ extTernaryGolay12 :=
    extTernaryGolay12.sub_mem h1G (extTernaryGolay12.smul_mem lam h2G)
  have hdiff_i0 : (c₁ - lam • c₂) i₀ = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lam]
    rw [mul_assoc, inv_mul_cancel₀ h2i, mul_one, sub_self]
  have hdiff_sub : supp12 (c₁ - lam • c₂) ⊆ (supp12 c₁).erase i₀ := by
    intro i hi
    have hnz := (Finset.mem_filter.mp hi).right
    refine Finset.mem_erase.mpr ⟨fun heq => hnz (heq ▸ hdiff_i0), ?_⟩
    by_contra hnot
    have h10 : c₁ i = 0 := by
      simp only [supp12, mem_filter, mem_univ, true_and, not_not] at hnot; exact hnot
    have h20 : c₂ i = 0 := by
      rw [hseq] at hnot
      simp only [supp12, mem_filter, mem_univ, true_and, not_not] at hnot; exact hnot
    apply hnz
    simp [h10, h20]
  have hwt_le5 : codeWordWeight (c₁ - lam • c₂) ≤ 5 := by
    calc codeWordWeight (c₁ - lam • c₂)
        ≤ ((supp12 c₁).erase i₀).card := Finset.card_le_card hdiff_sub
      _ = (supp12 c₁).card - 1 := Finset.card_erase_of_mem hi₀
      _ = 5 := by change codeWordWeight c₁ - 1 = 5; omega
  have hdiff0 : c₁ - lam • c₂ = 0 := by
    by_contra hne0
    have := hcore.right.right.right _ hdiff_mem hne0
    omega
  have hcl : c₁ = lam • c₂ := sub_eq_zero.mp hdiff0
  have hlam : lam = 1 ∨ lam = 2 := by
    have hlam_ne : lam ≠ 0 := mul_ne_zero h1i (inv_ne_zero h2i)
    rcases zmod3_cases lam with h | h | h
    · exact absurd h hlam_ne
    · exact Or.inl h
    · exact Or.inr h
  rcases hlam with hlam | hlam
  · left; simpa [hlam] using hcl
  · right
    rw [hcl, hlam]
    funext i
    simp [zmod3_two_eq_neg_one]

private lemma ternaryGolay12_uniq5 {T : Finset (Fin 12)} (hTcard : T.card = 5)
    {c₁ c₂ : Fin 12 → ZMod 3}
    (h1G : c₁ ∈ extTernaryGolay12) (hw1 : codeWordWeight c₁ = 6)
    (h2G : c₂ ∈ extTernaryGolay12) (hw2 : codeWordWeight c₂ = 6)
    (hT1 : T ⊆ supp12 c₁) (hT2 : T ⊆ supp12 c₂) :
    supp12 c₁ = supp12 c₂ := by
  have hcore := extTernaryGolay12_core
  let T1 : Finset (Fin 12) := T.filter fun i => c₁ i = c₂ i
  let T2 : Finset (Fin 12) := T.filter fun i => c₁ i = -c₂ i
  have hTpart : T1.card + T2.card = 5 := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : T1 ∪ T2 = T := by
        ext i
        simp only [mem_union, T1, T2, mem_filter]
        constructor
        · rintro (h | h) <;> exact h.left
        · intro hiT
          have h1i : c₁ i ≠ 0 := (Finset.mem_filter.mp (hT1 hiT)).right
          have h2i : c₂ i ≠ 0 := (Finset.mem_filter.mp (hT2 hiT)).right
          rcases zmod3_eq_or_eq_neg h1i h2i with h | h
          · exact Or.inl ⟨hiT, h⟩
          · exact Or.inr ⟨hiT, h⟩
      rw [hun, hTcard]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1i : c₁ i ≠ 0 := (Finset.mem_filter.mp (hT1 (Finset.mem_filter.mp hi1).left)).right
      have heq1 := (Finset.mem_filter.mp hi1).right
      have heq2 := (Finset.mem_filter.mp hi2).right
      have h20 : c₂ i = 0 := zmod3_eq_zero_of_eq_neg (heq1.symm.trans heq2)
      exact h1i (heq1.trans h20)
  have hkill : ∀ (s : ZMod 3) (Ts : Finset (Fin 12)),
      s ≠ 0 → Ts ⊆ T → 3 ≤ Ts.card → (∀ i ∈ Ts, c₁ i = s * c₂ i) →
        supp12 c₁ = supp12 c₂ := by
    intro s Ts hs hTsT hTs3 hmatch
    have hdiff_sub : supp12 (c₁ - s • c₂) ⊆ (supp12 c₁ ∪ supp12 c₂) \ Ts := by
      intro i hi
      have hnz := (Finset.mem_filter.mp hi).right
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · by_contra hnot
        simp only [mem_union, supp12, mem_filter, mem_univ, true_and, not_or, not_not] at hnot
        apply hnz; simp [hnot.left, hnot.right]
      · intro hiTs
        apply hnz
        simp [hmatch i hiTs]
    have hunion_le : (supp12 c₁ ∪ supp12 c₂).card ≤ 7 := by
      have hinc := Finset.card_union_add_card_inter (supp12 c₁) (supp12 c₂)
      have hinter5 : 5 ≤ (supp12 c₁ ∩ supp12 c₂).card := by
        rw [← hTcard]
        exact Finset.card_le_card (Finset.subset_inter hT1 hT2)
      have hc1 : (supp12 c₁).card = 6 := hw1
      have hc2 : (supp12 c₂).card = 6 := hw2
      omega
    have hwt_le4 : codeWordWeight (c₁ - s • c₂) ≤ 4 := by
      have hsub_u : Ts ⊆ supp12 c₁ ∪ supp12 c₂ :=
        hTsT.trans (hT1.trans Finset.subset_union_left)
      calc codeWordWeight (c₁ - s • c₂)
          ≤ ((supp12 c₁ ∪ supp12 c₂) \ Ts).card := Finset.card_le_card hdiff_sub
        _ = (supp12 c₁ ∪ supp12 c₂).card - Ts.card := Finset.card_sdiff_of_subset hsub_u
        _ ≤ 4 := by omega
    have hdiff0 : c₁ - s • c₂ = 0 := by
      by_contra hne0
      have := hcore.right.right.right _ (extTernaryGolay12.sub_mem h1G
        (extTernaryGolay12.smul_mem s h2G)) hne0
      omega
    have hcl : c₁ = s • c₂ := sub_eq_zero.mp hdiff0
    ext i
    simp only [supp12, mem_filter, mem_univ, true_and, hcl, Pi.smul_apply, smul_eq_mul,
      mul_ne_zero_iff]
    exact ⟨fun h => h.right, fun h => ⟨hs, h⟩⟩
  by_cases h3 : 3 ≤ T1.card
  · exact hkill 1 T1 one_ne_zero (Finset.filter_subset _ _) h3 fun i hi => by
      simpa using (Finset.mem_filter.mp hi).right
  · exact hkill 2 T2 zmod3_two_ne_zero (Finset.filter_subset _ _) (by omega) fun i hi => by
      simpa [zmod3_two_eq_neg_one] using (Finset.mem_filter.mp hi).right

private lemma ternaryGolay12_exists5
    {T : Finset (Fin 12)} (hTcard : T.card = 5) :
    ∃ c : Fin 12 → ZMod 3, c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6 ∧ T ⊆ supp12 c := by
  classical
  have hcore := extTernaryGolay12_core
  let W6 : Finset (Fin 12 → ZMod 3) :=
    univ.filter fun c : Fin 12 → ZMod 3 => c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6
  let ℬ : Finset (Finset (Fin 12)) := W6.image supp12
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpT⟩ := hTne
  let T' : Finset (Fin 12) := T.erase p
  have hT'card : T'.card = 4 := by rw [Finset.card_erase_of_mem hpT, hTcard]
  let ℋ : Finset (Finset (Fin 12)) := ℬ.filter fun B => T' ⊆ B ∧ p ∉ B
  have hℋ_le3 : ℋ.card ≤ 3 := by
    have hdisj : Set.PairwiseDisjoint (ℋ : Set (Finset (Fin 12))) (fun B => B \ T') := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_sdiff.mp hx₁ with ⟨hxB₁, hxT'⟩
      rcases Finset.mem_sdiff.mp hx₂ with ⟨hxB₂, _⟩
      have hT5 : (insert x T').card = 5 := by
        rw [Finset.card_insert_of_notMem hxT', hT'card]
      have h1 := Finset.mem_filter.mp hB₁
      have h2 := Finset.mem_filter.mp hB₂
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h1.left
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h2.left
      rcases (Finset.mem_filter.mp hc₁).right with ⟨h1G, hw1⟩
      rcases (Finset.mem_filter.mp hc₂).right with ⟨h2G, hw2⟩
      exact hne (ternaryGolay12_uniq5 hT5 h1G hw1 h2G hw2
        (Finset.insert_subset hxB₁ h1.right.left)
        (Finset.insert_subset hxB₂ h2.right.left))
    have hsub : (ℋ.biUnion fun B => B \ T') ⊆ univ \ T := by
      intro x hx
      obtain ⟨B, hBℋ, hxBT'⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_filter.mp hBℋ with ⟨_, _, hpB⟩
      rcases Finset.mem_sdiff.mp hxBT' with ⟨hxB, hxT'⟩
      refine Finset.mem_sdiff.mpr ⟨mem_univ x, fun hxT => ?_⟩
      by_cases hxp : x = p
      · exact hpB (hxp ▸ hxB)
      · exact hxT' (Finset.mem_erase.mpr ⟨hxp, hxT⟩)
    have hcard_bi : (ℋ.biUnion fun B => B \ T').card = 2 * ℋ.card := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ B ∈ ℋ, (B \ T').card = 2 := by
        intro B hBℋ
        rcases Finset.mem_filter.mp hBℋ with ⟨hBℬ, hT'B, _⟩
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hBℬ
        have hw6 : (supp12 c).card = 6 := (Finset.mem_filter.mp hc).right.right
        rw [Finset.card_sdiff_of_subset hT'B, hw6, hT'card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_u : (univ \ T).card = 7 := by
      rw [Finset.card_sdiff_of_subset (subset_univ T), Finset.card_univ,
        Fintype.card_fin, hTcard]
    have hle := Finset.card_le_card hsub
    rw [hcard_bi, hcard_u] at hle
    omega
  let Z : Finset (Fin 11 → ZMod 3) :=
    univ.filter fun z : Fin 11 → ZMod 3 =>
      ∀ i : Fin 11, (z i ≠ 0 ↔ p.succAbove i ∈ T')
  have hZcard : Z.card = 16 := by
    let S' : Finset (Fin 11) := univ.filter fun i : Fin 11 => p.succAbove i ∈ T'
    have hS'card : S'.card = 4 := by
      rw [card_filter_succAbove_mem p T' (Finset.notMem_erase p T), hT'card]
    have e : {z : Fin 11 → ZMod 3 // z ∈ Z} ≃ (S' → {a : ZMod 3 // a ≠ 0}) :=
      { toFun := fun z i => ⟨z.val i.val,
          ((Finset.mem_filter.mp z.property).right i.val).mpr
            (Finset.mem_filter.mp i.property).right⟩
        invFun := fun g => ⟨fun i => if hi : i ∈ S' then (g ⟨i, hi⟩).val else 0, by
          refine Finset.mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
          by_cases hi : i ∈ S'
          · simp [hi, (g ⟨i, hi⟩).property, (Finset.mem_filter.mp hi).right]
          · have hnot : p.succAbove i ∉ T' := fun h =>
              hi (Finset.mem_filter.mpr ⟨mem_univ i, h⟩)
            simp [hi, hnot]⟩
        left_inv := fun z => by
          ext i
          by_cases hi : i ∈ S'
          · simp [hi]
          · simp only [hi, dite_false]
            have hnot : p.succAbove i ∉ T' := fun h =>
              hi (Finset.mem_filter.mpr ⟨mem_univ i, h⟩)
            by_contra hnz
            exact hnot (((Finset.mem_filter.mp z.property).right i).mp (Ne.symm hnz))
        right_inv := fun g => by ext i; simp [i.property] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
    simp [hS'card]
  let badC : Finset (Fin 12 → ZMod 3) := W6.filter fun c => supp12 c ∈ ℋ
  have hbad_le6 : badC.card ≤ 6 := by
    have hpart : badC = ℋ.biUnion fun B => W6.filter fun c => supp12 c = B := by
      ext c
      simp only [badC, mem_filter, mem_biUnion]
      exact ⟨fun h => ⟨supp12 c, h.right, h.left, rfl⟩,
        fun ⟨B, hB, hcW, hEq⟩ => ⟨hcW, hEq ▸ hB⟩⟩
    rw [hpart, Finset.card_biUnion (pairwiseDisjoint_filter_eq W6 ℋ supp12)]
    have hterm : ∀ B ∈ ℋ, (W6.filter fun c => supp12 c = B).card ≤ 2 := by
      intro B _
      by_cases hne : (W6.filter fun c => supp12 c = B).Nonempty
      · obtain ⟨c₀, hc₀⟩ := hne
        have hc₀W := (Finset.mem_filter.mp hc₀).left
        have hc₀B := (Finset.mem_filter.mp hc₀).right
        rcases (Finset.mem_filter.mp hc₀W).right with ⟨h0G, _⟩
        have hsub2 : (W6.filter fun c => supp12 c = B) ⊆ ({c₀, -c₀} : Finset _) := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hcW, hcB⟩
          rcases (Finset.mem_filter.mp hcW).right with ⟨hG, hw6⟩
          simp only [mem_insert, mem_singleton]
          exact ternaryGolay12_same_supp hG hw6 h0G (hcB.trans hc₀B.symm)
        calc (W6.filter fun c => supp12 c = B).card ≤ ({c₀, -c₀} : Finset _).card :=
              Finset.card_le_card hsub2
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    calc ∑ B ∈ ℋ, (W6.filter fun c => supp12 c = B).card
        ≤ ∑ _B ∈ ℋ, 2 := Finset.sum_le_sum hterm
      _ = ℋ.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 6 := by omega
  let restrictT' : (Fin 12 → ZMod 3) → (Fin 11 → ZMod 3) :=
    fun c i => if p.succAbove i ∈ T' then c (p.succAbove i) else 0
  have hbadImg_le6 : (badC.image restrictT').card ≤ 6 :=
    Finset.card_image_le.trans hbad_le6
  have hex_good : ∃ z ∈ Z, z ∉ badC.image restrictT' := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (s := Z) (t := badC.image restrictT') hall
    omega
  obtain ⟨z, hzZ, hz_notbad⟩ := hex_good
  have hwt_z : codeWordWeight z = 4 := by
    have hfilt : (univ.filter fun i : Fin 11 => z i ≠ 0) =
        (univ.filter fun i : Fin 11 => p.succAbove i ∈ T') := by
      ext i; simp only [mem_filter, mem_univ, true_and]
      exact (Finset.mem_filter.mp hzZ).right i
    change (univ.filter fun i : Fin 11 => z i ≠ 0).card = 4
    rw [hfilt, card_filter_succAbove_mem p T' (Finset.notMem_erase p T), hT'card]
  obtain ⟨c, hcG, hdist, _, hc_ge6, hfc_le6, hwp⟩ := exists_puncture_closest_codeword
    extTernaryGolay12 p ((ternaryGolay11_at p).right.right).right hwt_z (by omega)
    hcore.right.right.right
  set f := punctureLin (ZMod 3) p
  have h3 := hcore.right.right.left c hcG
  have hwc6 : codeWordWeight c = 6 := by
    split_ifs at hwp <;> omega
  have hcW6 : c ∈ W6 := Finset.mem_filter.mpr ⟨mem_univ c, hcG, hwc6⟩
  have hcp : c p ≠ 0 := by
    intro hcp0
    simp only [hcp0, ne_eq, not_true_eq_false, ite_false, add_zero] at hwp
    have hwfc6 : codeWordWeight (f c) = 6 := by omega
    have hinter_le4 : (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ f c i ≠ 0).card ≤ 4 := by
      rw [← hwt_z]
      exact Finset.card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.left
    let D1 : Finset (Fin 11) := univ.filter fun i => f c i ≠ 0 ∧ z i = 0
    let D2 : Finset (Fin 11) := univ.filter fun i => z i ≠ 0 ∧ z i ≠ f c i
    have hD_disj : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).right.left (Finset.mem_filter.mp h1).right.right
    have hD_sub : D1 ∪ D2 ⊆ univ.filter fun i => z i ≠ f c i := by
      intro i hi
      simp only [mem_union, D1, D2, mem_filter, mem_univ, true_and] at hi ⊢
      rcases hi with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact h2.symm ▸ Ne.symm h1
      · exact h2
    have hdist_lb : D1.card + D2.card ≤ codeWordDist z (f c) := by
      rw [← Finset.card_union_of_disjoint hD_disj]
      exact Finset.card_le_card hD_sub
    have hD1_ge2 : 2 ≤ D1.card := by
      have hsplit : D1.card + (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ f c i ≠ 0).card =
          codeWordWeight (f c) := by
        rw [← Finset.card_union_of_disjoint]
        · unfold codeWordWeight
          congr 1; ext i
          simp only [mem_union, D1, mem_filter, mem_univ, true_and]
          by_cases hz : z i = 0 <;> simp [hz]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_filter.mp h2).right.left (Finset.mem_filter.mp h1).right.right
      omega
    have hD2_zero : D2.card = 0 := by omega
    have hmatch_z : ∀ i : Fin 11, z i ≠ 0 → z i = f c i := by
      intro i hzi
      by_contra hne
      have hiD2 : i ∈ D2 := Finset.mem_filter.mpr ⟨mem_univ i, hzi, hne⟩
      have hpos := Finset.card_pos.mpr ⟨i, hiD2⟩
      omega
    have hT'sub : T' ⊆ supp12 c := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqp, _⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
      have hzi : z i ≠ 0 := ((Finset.mem_filter.mp hzZ).right i).mpr hq
      have heq : z i = c (p.succAbove i) := hmatch_z i hzi
      exact Finset.mem_filter.mpr ⟨mem_univ _, heq ▸ hzi⟩
    have hcbad : c ∈ badC := by
      refine Finset.mem_filter.mpr ⟨hcW6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨c, hcW6, rfl⟩, hT'sub, ?_⟩⟩
      simp [supp12, hcp0]
    have hres : restrictT' c = z := by
      funext i
      by_cases hi : p.succAbove i ∈ T'
      · have hzi : z i ≠ 0 := ((Finset.mem_filter.mp hzZ).right i).mpr hi
        have heq : z i = c (p.succAbove i) := hmatch_z i hzi
        simp [restrictT', hi, heq.symm]
      · have hzi : z i = 0 := by
          by_contra hnz
          exact hi (((Finset.mem_filter.mp hzZ).right i).mp hnz)
        simp [restrictT', hi, hzi]
    exact hz_notbad (Finset.mem_image.mpr ⟨c, hcbad, hres⟩)
  have hwfc5 : codeWordWeight (f c) = 5 := by
    simp only [hcp, ne_eq, not_false_eq_true, ite_true] at hwp
    omega
  have hinter_eq :
      (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ f c i ≠ 0) =
        (univ.filter fun i : Fin 11 => z i ≠ 0) := by
    have hbound := codeWordWeight_add_le_dist_add_two_inter z (f c)
    exact Finset.eq_of_subset_of_card_le
      (fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.left)
      (by change codeWordWeight z ≤ _; omega)
  have hTsub : T ⊆ supp12 c := by
    intro q hqT
    simp only [supp12, mem_filter, mem_univ, true_and]
    by_cases hqp : q = p
    · exact hqp ▸ hcp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
      have hi : i ∈ univ.filter fun k : Fin 11 => z k ≠ 0 :=
        Finset.mem_filter.mpr ⟨mem_univ i,
          ((Finset.mem_filter.mp hzZ).right i).mpr (Finset.mem_erase.mpr ⟨hqp, hqT⟩)⟩
      rw [← hinter_eq] at hi
      exact (Finset.mem_filter.mp hi).right.right
  exact ⟨c, hcG, hwc6, hTsub⟩

private lemma hexads_isSteinerSystem [DecidablePred (· ∈ extTernaryGolay12)] :
    let ℬ : Finset (Finset (Fin 12)) :=
      (univ.filter fun c : Fin 12 → ZMod 3 =>
        c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6).image supp12
    ℬ.card = 132 ∧
    (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6).card = 264 ∧
    IsSteinerSystem 5 6 12 ℬ := by
  let W6 : Finset (Fin 12 → ZMod 3) :=
    univ.filter fun c : Fin 12 → ZMod 3 => c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6
  let ℬ : Finset (Finset (Fin 12)) := W6.image supp12
  have hS : IsSteinerSystem 5 6 12 ℬ :=
    isSteinerSystem_codeword_supports extTernaryGolay12
      (fun _ hT => ternaryGolay12_exists5 hT)
      (fun _ hT _ _ h1G hw1 h2G hw2 hT1 hT2 => ternaryGolay12_uniq5 hT h1G hw1 h2G hw2 hT1 hT2)
  have hℬcard : ℬ.card = 132 := card_of_isSteinerSystem_eq hS (by decide) (by decide)
  have hW6card : W6.card = 264 := by
    have hpart : W6 = ℬ.biUnion fun B => W6.filter fun c => supp12 c = B := by
      ext c
      simp only [mem_biUnion, mem_filter]
      exact ⟨fun hc => ⟨supp12 c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hc, rfl⟩,
        fun ⟨_, _, hc, _⟩ => hc⟩
    rw [hpart, Finset.card_biUnion (pairwiseDisjoint_filter_eq W6 ℬ supp12)]
    have hterm : ∀ B ∈ ℬ, (W6.filter fun c => supp12 c = B).card = 2 := by
      intro B hB
      obtain ⟨c₀, hc₀W, rfl⟩ := Finset.mem_image.mp hB
      rcases (Finset.mem_filter.mp hc₀W).right with ⟨h0G, hw0⟩
      have hc₀ne : c₀ ≠ -c₀ := by
        intro hneg
        have h0 : c₀ = 0 := by
          funext i
          exact zmod3_eq_zero_of_eq_neg (congr_fun hneg i)
        rw [h0, codeWordWeight_zero] at hw0
        omega
      have hpair : (W6.filter fun c => supp12 c = supp12 c₀) = {c₀, -c₀} := by
        ext c
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hcW, hseq⟩
          rcases (Finset.mem_filter.mp hcW).right with ⟨hG, hw6⟩
          exact ternaryGolay12_same_supp hG hw6 h0G hseq
        · rintro (rfl | rfl)
          · exact ⟨hc₀W, rfl⟩
          · have hsupp_neg : supp12 (-c₀) = supp12 c₀ := by
              ext i; simp [supp12]
            refine ⟨Finset.mem_filter.mpr ⟨mem_univ _, extTernaryGolay12.neg_mem h0G, ?_⟩,
              hsupp_neg⟩
            change (supp12 (-c₀)).card = 6
            rw [hsupp_neg]; exact hw0
      rw [hpair, Finset.card_pair hc₀ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hℬcard]
  exact ⟨hℬcard, hW6card, hS⟩

/-- Witt–Golay Steiner system `S(5, 6, 12)` formed by the `132` hexads of `extTernaryGolay12`. -/
theorem exists_steinerSystem_5_6_12 :
    ∃ ℬ : Finset (Finset (Fin 12)), ℬ.card = 132 ∧ IsSteinerSystem 5 6 12 ℬ := by
  classical
  have h := hexads_isSteinerSystem
  exact ⟨_, h.left, h.right.right⟩

/-- Extended ternary Golay `[12, 6, 6]_3` properties: dimension `6`, self-duality, weights
divisible by `3`, minimum weight `6`, and exact weight distribution `(1, 264, 440, 24)`. -/
theorem extTernaryGolay12_properties [DecidablePred (· ∈ extTernaryGolay12)] :
    Module.finrank (ZMod 3) extTernaryGolay12 = 6 ∧
    (∀ y : Fin 12 → ZMod 3,
      (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12) ∧
    (∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c) ∧
    (∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c) ∧
    (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6).card = 264 ∧
    (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 9).card = 440 ∧
    (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 12).card = 24 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcore := extTernaryGolay12_core
  have hA6 : (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6).card = 264 :=
    hexads_isSteinerSystem.right.left
  have hA0 := card_submodule_weight_zero extTernaryGolay12
  let Gfin : Finset (Fin 12 → ZMod 3) := univ.filter fun c => c ∈ extTernaryGolay12
  have hGcard : Gfin.card = 729 := by
    rw [card_finset_of_submodule, hcore.left, ZMod.card]
    rfl
  have hsum_wt : ∑ c ∈ Gfin, codeWordWeight c = 5832 := by
    have hswap : ∑ c ∈ Gfin, codeWordWeight c =
        ∑ i : Fin 12, (Gfin.filter fun c => c i ≠ 0).card := by
      calc ∑ c ∈ Gfin, codeWordWeight c
          = ∑ c ∈ Gfin, ∑ i : Fin 12, if c i ≠ 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ => by unfold codeWordWeight; rw [Finset.card_filter]
        _ = ∑ i : Fin 12, ∑ c ∈ Gfin, if c i ≠ 0 then 1 else 0 := Finset.sum_comm
        _ = ∑ i : Fin 12, (Gfin.filter fun c => c i ≠ 0).card := by
            refine Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
    rw [hswap]
    have hcoord : ∀ i : Fin 12, (Gfin.filter fun c => c i ≠ 0).card = 486 := by
      intro i
      let ev : extTernaryGolay12 →ₗ[ZMod 3] ZMod 3 :=
        { toFun := fun c => c.val i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsurj : Function.Surjective ev := by
        have hex : ∃ c ∈ extTernaryGolay12, c i ≠ 0 := by
          by_cases hi6 : i.val < 6
          · refine ⟨paleyGen ⟨i.val, hi6⟩, Submodule.subset_span ⟨⟨i.val, hi6⟩, rfl⟩, ?_⟩
            simp [paleyGen, hi6]
          · by_cases hi6eq : i.val = 6
            · refine ⟨paleyGen 1, Submodule.subset_span ⟨1, rfl⟩, ?_⟩
              have hi_eq : i = ⟨6, by omega⟩ := Fin.ext hi6eq
              rw [hi_eq]; exact paleyGen1_at6_ne_zero
            · refine ⟨paleyGen 0, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
              simp only [paleyGen, hi6, dite_false, paley5Entry]
              have hne : (0 : Fin 6) ≠ ⟨i.val - 6, by omega⟩ := by
                intro h; have := congr_arg Fin.val h; dsimp at this; omega
              simp [hne]
        obtain ⟨c, hcG, hci⟩ := hex
        intro y
        refine ⟨(y * (c i)⁻¹) • ⟨c, hcG⟩, ?_⟩
        change y * (c i)⁻¹ * c i = y
        rw [mul_assoc, inv_mul_cancel₀ hci, mul_one]
      have hker_fr : Module.finrank (ZMod 3) (LinearMap.ker ev) = 5 := by
        have hs := LinearMap.finrank_range_add_finrank_ker ev
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hcore.left] at hs
        omega
      have hker_card : (Gfin.filter fun c => c i = 0).card = 243 := by
        classical
        have hbij : (Gfin.filter fun c => c i = 0).card = Fintype.card (LinearMap.ker ev) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp
                (Finset.mem_filter.mp x.property).left).right⟩,
                LinearMap.mem_ker.mpr (Finset.mem_filter.mp x.property).right⟩
              invFun := fun y => ⟨y.val.val, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨mem_univ _, y.val.property⟩,
                  LinearMap.mem_ker.mp y.property⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hbij, Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker ev),
          hker_fr, ZMod.card]
        rfl
      have hcomp := Finset.card_filter_add_card_filter_not (s := Gfin) (p := fun c => c i = 0)
      have hne_eq : (Gfin.filter fun c => ¬ c i = 0) = (Gfin.filter fun c => c i ≠ 0) := rfl
      rw [hne_eq, hker_card, hGcard] at hcomp
      omega
    rw [Finset.sum_congr rfl fun i _ => hcoord i, Finset.sum_const, smul_eq_mul]
    rfl
  have hws : ∀ c ∈ extTernaryGolay12, codeWordWeight c ∈ ({0, 6, 9, 12} : Finset ℕ) := by
    intro c hcG
    have h3 := hcore.right.right.left c hcG
    have hle12 : codeWordWeight c ≤ 12 := codeWordDist_le_length c 0
    have hge6 := weight_zero_or_ge_of_minWeight (hcore.right.right.right c hcG)
    simp only [mem_insert, mem_singleton]; omega
  obtain ⟨hcard_eq, hwt_eq⟩ := submodule_card_and_weightSum_eq extTernaryGolay12 {0, 6, 9, 12} hws
  change Gfin.card = _ at hcard_eq
  change ∑ c ∈ Gfin, codeWordWeight c = _ at hwt_eq
  rw [hGcard] at hcard_eq
  rw [hsum_wt] at hwt_eq
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true] at hcard_eq hwt_eq
  rw [hA0, hA6] at hcard_eq hwt_eq
  have hA9 : (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 9).card = 440 := by omega
  have hA12 : (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 12).card = 24 := by omega
  exact ⟨hcore.left, hcore.right.left, hcore.right.right.left, hcore.right.right.right,
    hA6, hA9, hA12⟩

/-! ### Lloyd's theorem (1957 / Lenstra 1972) & Tietäväinen–van Lint perfect-code classification -/

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma chooseRatPoly_zero (P : Polynomial ℚ) : chooseRatPoly P 0 = 1 := by
  simp [chooseRatPoly]

private lemma chooseRatPoly_succ (P : Polynomial ℚ) (r : ℕ) :
    chooseRatPoly P (r + 1) =
      Polynomial.C ((r + 1 : ℚ)⁻¹) * chooseRatPoly P r * (P - Polynomial.C (r : ℚ)) := by
  unfold chooseRatPoly
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  rw [mul_inv, map_mul]
  ring

private lemma chooseRatPoly_comp (P Q : Polynomial ℚ) (r : ℕ) :
    (chooseRatPoly P r).comp Q = chooseRatPoly (P.comp Q) r := by
  unfold chooseRatPoly
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.sub_comp, Polynomial.C_comp]

private lemma chooseRatPoly_eval_nat (m r : ℕ) :
    (chooseRatPoly Polynomial.X r).eval (m : ℚ) = (m.choose r : ℚ) := by
  induction r with
  | zero => simp [chooseRatPoly_zero]
  | succ r ih =>
    rw [chooseRatPoly_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      ih, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hmul : ((m.choose (r + 1) : ℚ)) * ((r + 1 : ℚ)) =
        (m.choose r : ℚ) * ((m : ℚ) - (r : ℚ)) := by
      by_cases hrm : r ≤ m
      · have hnat : m.choose (r + 1) * (r + 1) = m.choose r * (m - r) := by
          have := Nat.choose_succ_right_eq m r
          linarith
        have hq : ((m.choose (r + 1) * (r + 1) : ℕ) : ℚ) =
            ((m.choose r * (m - r) : ℕ) : ℚ) := congr_arg Nat.cast hnat
        push_cast [Nat.cast_sub hrm] at hq
        exact hq
      · have h1 : m.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : m.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
    have hne : (r + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hne]
    linarith

private lemma chooseRatPoly_add_one (P : Polynomial ℚ) (r : ℕ) :
    chooseRatPoly (P + 1) (r + 1) = chooseRatPoly P (r + 1) + chooseRatPoly P r := by
  unfold chooseRatPoly
  have hprod : ∏ i ∈ range (r + 1), (P + 1 - Polynomial.C (i : ℚ)) =
      (P + 1) * ∏ i ∈ range r, (P - Polynomial.C (i : ℚ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, sub_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    rw [map_add, map_one]
    ring
  rw [hprod, Finset.prod_range_succ]
  have hsplit : P + 1 = (P - Polynomial.C (r : ℚ)) + Polynomial.C ((r + 1 : ℚ)) := by
    rw [map_add, map_one]; ring
  rw [hsplit]
  have hfac : ((r + 1).factorial : ℚ)⁻¹ * (r + 1 : ℚ) = (r.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    have hr1 : (r + 1 : ℚ) ≠ 0 := by positivity
    have hrf : (r.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hr1, hrf]
  calc
    Polynomial.C (((r + 1).factorial : ℚ)⁻¹) *
        (((P - Polynomial.C (r : ℚ)) + Polynomial.C (r + 1 : ℚ)) *
          ∏ i ∈ range r, (P - Polynomial.C (i : ℚ)))
        = Polynomial.C (((r + 1).factorial : ℚ)⁻¹) *
            ((∏ i ∈ range r, (P - Polynomial.C (i : ℚ))) * (P - Polynomial.C (r : ℚ))) +
          Polynomial.C (((r + 1).factorial : ℚ)⁻¹ * (r + 1 : ℚ)) *
            ∏ i ∈ range r, (P - Polynomial.C (i : ℚ)) := by
          rw [map_mul]; ring
    _ = Polynomial.C (((r + 1).factorial : ℚ)⁻¹) *
            ((∏ i ∈ range r, (P - Polynomial.C (i : ℚ))) * (P - Polynomial.C (r : ℚ))) +
          Polynomial.C ((r.factorial : ℚ)⁻¹) *
            ∏ i ∈ range r, (P - Polynomial.C (i : ℚ)) := by rw [hfac]

private lemma chooseRatPoly_linear_natDegree_le (a b : ℚ) (r : ℕ) :
    (chooseRatPoly (Polynomial.C a + Polynomial.C b * Polynomial.X) r).natDegree ≤ r := by
  induction r with
  | zero => simp [chooseRatPoly_zero]
  | succ r ih =>
    rw [chooseRatPoly_succ]
    have h1 : (Polynomial.C ((r + 1 : ℚ)⁻¹) *
        chooseRatPoly (Polynomial.C a + Polynomial.C b * Polynomial.X) r).natDegree ≤ r :=
      (Polynomial.natDegree_C_mul_le _ _).trans ih
    have h2 : (Polynomial.C a + Polynomial.C b * Polynomial.X - Polynomial.C (r : ℚ)).natDegree ≤
        1 := by
      have hsub : Polynomial.C a + Polynomial.C b * Polynomial.X - Polynomial.C (r : ℚ) =
          Polynomial.C (a - r) + Polynomial.C b * Polynomial.X := by rw [map_sub]; ring
      rw [hsub]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)

private lemma coeff_mul_of_natDegree_le_aux (P Q : Polynomial ℚ) {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = m + n := Finset.mem_antidiagonal.mp hab
    by_cases ha : m < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP ha), zero_mul]
    · have hb : n < b := by
        by_contra hnb
        apply hne
        ext <;> dsimp <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hb), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr rfl : (m, n) ∈ Finset.antidiagonal (m + n)) h

private lemma chooseRatPoly_linear_coeff_top (a b : ℚ) (r : ℕ) :
    (chooseRatPoly (Polynomial.C a + Polynomial.C b * Polynomial.X) r).coeff r =
      b ^ r * (r.factorial : ℚ)⁻¹ := by
  induction r with
  | zero => simp [chooseRatPoly_zero]
  | succ r ih =>
    rw [chooseRatPoly_succ]
    have h1 : (Polynomial.C ((r + 1 : ℚ)⁻¹) *
        chooseRatPoly (Polynomial.C a + Polynomial.C b * Polynomial.X) r).natDegree ≤ r :=
      (Polynomial.natDegree_C_mul_le _ _).trans (chooseRatPoly_linear_natDegree_le a b r)
    have hlin : Polynomial.C a + Polynomial.C b * Polynomial.X - Polynomial.C (r : ℚ) =
        Polynomial.C (a - r) + Polynomial.C b * Polynomial.X := by rw [map_sub]; ring
    have h2 : (Polynomial.C a + Polynomial.C b * Polynomial.X - Polynomial.C (r : ℚ)).natDegree ≤
        1 := by
      rw [hlin]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    rw [coeff_mul_of_natDegree_le_aux _ _ h1 h2, Polynomial.coeff_C_mul, ih, hlin]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    rw [mul_inv]
    ring

private lemma krawtchoukPoly_zero (q n : ℕ) : krawtchoukPoly q n 0 = 1 := by
  simp [krawtchoukPoly, chooseRatPoly_zero]

private lemma krawtchoukPoly_natDegree_le (q n k : ℕ) :
    (krawtchoukPoly q n k).natDegree ≤ k := by
  unfold krawtchoukPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h1 : (Polynomial.C ((-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (k - j)) *
      chooseRatPoly Polynomial.X j).natDegree ≤ j := by
    have hX : Polynomial.X = Polynomial.C (0 : ℚ) + Polynomial.C (1 : ℚ) * Polynomial.X := by
      simp
    rw [hX]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (chooseRatPoly_linear_natDegree_le 0 1 j)
  have h2 : (chooseRatPoly (Polynomial.C (n : ℚ) - Polynomial.X) (k - j)).natDegree ≤ k - j := by
    have hsub : Polynomial.C (n : ℚ) - Polynomial.X =
        Polynomial.C (n : ℚ) + Polynomial.C (-1 : ℚ) * Polynomial.X := by simp [sub_eq_add_neg]
    rw [hsub]
    exact chooseRatPoly_linear_natDegree_le n (-1) (k - j)
  calc
    (Polynomial.C ((-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (k - j)) * chooseRatPoly Polynomial.X j *
        chooseRatPoly (Polynomial.C (n : ℚ) - Polynomial.X) (k - j)).natDegree
        ≤ j + (k - j) := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
    _ = k := Nat.add_sub_cancel' hjk

private lemma krawtchoukPoly_coeff_top (q n k : ℕ) :
    (krawtchoukPoly q n k).coeff k = (-(q : ℚ)) ^ k * (k.factorial : ℚ)⁻¹ := by
  unfold krawtchoukPoly
  rw [poly_coeff_sum]
  have hterm : ∀ j ∈ range (k + 1),
      (Polynomial.C ((-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (k - j)) * chooseRatPoly Polynomial.X j *
        chooseRatPoly (Polynomial.C (n : ℚ) - Polynomial.X) (k - j)).coeff k =
      (-1 : ℚ) ^ k * (k.factorial : ℚ)⁻¹ *
        ((k.choose j : ℚ) * ((q : ℚ) - 1) ^ (k - j)) := by
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hX : Polynomial.X = Polynomial.C (0 : ℚ) + Polynomial.C (1 : ℚ) * Polynomial.X := by
      simp
    have hsub : Polynomial.C (n : ℚ) - Polynomial.X =
        Polynomial.C (n : ℚ) + Polynomial.C (-1 : ℚ) * Polynomial.X := by simp [sub_eq_add_neg]
    have h1 : (Polynomial.C ((-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (k - j)) *
        chooseRatPoly Polynomial.X j).natDegree ≤ j := by
      rw [hX]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (chooseRatPoly_linear_natDegree_le 0 1 j)
    have h2 : (chooseRatPoly (Polynomial.C (n : ℚ) - Polynomial.X) (k - j)).natDegree ≤ k - j := by
      rw [hsub]
      exact chooseRatPoly_linear_natDegree_le n (-1) (k - j)
    have hjk_eq : j + (k - j) = k := Nat.add_sub_cancel' hjk
    have hcm := coeff_mul_of_natDegree_le_aux _ _ h1 h2
    rw [hjk_eq] at hcm
    rw [hcm, Polynomial.coeff_C_mul]
    rw [hsub, chooseRatPoly_linear_coeff_top n (-1) (k - j), hX,
      chooseRatPoly_linear_coeff_top 0 1 j]
    have hch : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
        (k.factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hjk
      exact_mod_cast hnat
    have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
    have hkjf : ((k - j).factorial : ℚ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
    have hpow : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j) = (-1 : ℚ) ^ k := by
      rw [← pow_add, hjk_eq]
    have hinv : (j.factorial : ℚ)⁻¹ * ((k - j).factorial : ℚ)⁻¹ =
        (k.factorial : ℚ)⁻¹ * (k.choose j : ℚ) := by
      field_simp [hjf, hkjf, hkf]
      linarith [hch]
    calc
      (-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (k - j) * (1 ^ j * (j.factorial : ℚ)⁻¹) *
          ((-1 : ℚ) ^ (k - j) * ((k - j).factorial : ℚ)⁻¹)
          = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j)) * ((q : ℚ) - 1) ^ (k - j) *
            ((j.factorial : ℚ)⁻¹ * ((k - j).factorial : ℚ)⁻¹) := by ring
      _ = (-1 : ℚ) ^ k * ((q : ℚ) - 1) ^ (k - j) *
            ((k.factorial : ℚ)⁻¹ * (k.choose j : ℚ)) := by rw [hpow, hinv]
      _ = (-1 : ℚ) ^ k * (k.factorial : ℚ)⁻¹ *
            ((k.choose j : ℚ) * ((q : ℚ) - 1) ^ (k - j)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ j ∈ range (k + 1), (k.choose j : ℚ) * ((q : ℚ) - 1) ^ (k - j) =
      (q : ℚ) ^ k := by
    have h := add_pow (1 : ℚ) ((q : ℚ) - 1) k
    have h1q : (1 : ℚ) + ((q : ℚ) - 1) = (q : ℚ) := by ring
    rw [h1q] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hbin]
  calc (-1 : ℚ) ^ k * (k.factorial : ℚ)⁻¹ * (q : ℚ) ^ k
      = ((-1 : ℚ) * (q : ℚ)) ^ k * (k.factorial : ℚ)⁻¹ := by rw [mul_pow]; ring
    _ = (-(q : ℚ)) ^ k * (k.factorial : ℚ)⁻¹ := by ring

private lemma krawtchoukPoly_natDegree {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    (krawtchoukPoly q n k).natDegree = k := by
  apply le_antisymm (krawtchoukPoly_natDegree_le q n k)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [krawtchoukPoly_coeff_top]
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
  exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq0)) (inv_ne_zero hkf)

private lemma krawtchoukPoly_succ_sub (q m k : ℕ) :
    krawtchoukPoly q (m + 1) (k + 1) =
      (krawtchoukPoly q m (k + 1)).comp (Polynomial.X - 1) -
      (krawtchoukPoly q m k).comp (Polynomial.X - 1) := by
  have hcomp_eq : ∀ r : ℕ, (krawtchoukPoly q m r).comp (Polynomial.X - 1) =
      ∑ j ∈ range (r + 1),
        Polynomial.C ((-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (r - j)) *
          chooseRatPoly (Polynomial.X - 1) j *
          chooseRatPoly (Polynomial.C ((m + 1 : ℕ) : ℚ) - Polynomial.X) (r - j) := by
    intro r
    unfold krawtchoukPoly
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
      chooseRatPoly_comp, chooseRatPoly_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    congr 2
    push_cast
    rw [map_add, map_one]
    ring
  rw [hcomp_eq (k + 1), hcomp_eq k]
  unfold krawtchoukPoly
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have hsplit :
      ∑ x ∈ range (k + 1),
        Polynomial.C ((-1 : ℚ) ^ (x + 1) * ((q : ℚ) - 1) ^ (k + 1 - (x + 1))) *
          chooseRatPoly Polynomial.X (x + 1) *
          chooseRatPoly (Polynomial.C ((m + 1 : ℕ) : ℚ) - Polynomial.X) (k + 1 - (x + 1)) =
      (∑ x ∈ range (k + 1),
        Polynomial.C ((-1 : ℚ) ^ (x + 1) * ((q : ℚ) - 1) ^ (k + 1 - (x + 1))) *
          chooseRatPoly (Polynomial.X - 1) (x + 1) *
          chooseRatPoly (Polynomial.C ((m + 1 : ℕ) : ℚ) - Polynomial.X) (k + 1 - (x + 1))) -
      (∑ x ∈ range (k + 1),
        Polynomial.C ((-1 : ℚ) ^ x * ((q : ℚ) - 1) ^ (k - x)) *
          chooseRatPoly (Polynomial.X - 1) x *
          chooseRatPoly (Polynomial.C ((m + 1 : ℕ) : ℚ) - Polynomial.X) (k - x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hX : (Polynomial.X : Polynomial ℚ) = (Polynomial.X - 1) + 1 := by ring
    have hadd : chooseRatPoly Polynomial.X (x + 1) =
        chooseRatPoly (Polynomial.X - 1) (x + 1) + chooseRatPoly (Polynomial.X - 1) x := by
      conv_lhs => rw [hX]
      exact chooseRatPoly_add_one (Polynomial.X - 1) x
    rw [hadd]
    have hsub1 : k + 1 - (x + 1) = k - x := by omega
    rw [hsub1, pow_succ]
    simp only [map_mul, map_neg, map_one]
    ring
  rw [hsplit]
  simp only [chooseRatPoly_zero]
  ring

private lemma lloydPoly_eq_krawtchouk_comp (q m e : ℕ) :
    lloydPoly q (m + 1) e = (krawtchoukPoly q m e).comp (Polynomial.X - 1) := by
  induction e with
  | zero => simp [lloydPoly, krawtchoukPoly_zero]
  | succ e ih =>
    unfold lloydPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, krawtchoukPoly_succ_sub]
    ring

private lemma lloydPoly_natDegree {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    (lloydPoly q (m + 1) e).natDegree = e := by
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.natDegree_comp,
    krawtchoukPoly_natDegree hq m e]
  have h1 : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 := by
    change (Polynomial.X - Polynomial.C (1 : ℚ)).natDegree = 1
    exact Polynomial.natDegree_X_sub_C 1
  rw [h1, mul_one]

private lemma lloydPoly_leadingCoeff {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    (lloydPoly q (m + 1) e).leadingCoeff = (-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ := by
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.leadingCoeff_comp]
  · have hmon : (Polynomial.X - 1 : Polynomial ℚ).leadingCoeff = 1 :=
      Polynomial.monic_X_sub_C 1
    rw [hmon, one_pow, mul_one, Polynomial.leadingCoeff,
      krawtchoukPoly_natDegree hq m e, krawtchoukPoly_coeff_top]
  · change (Polynomial.X - Polynomial.C (1 : ℚ)).natDegree ≠ 0
    rw [Polynomial.natDegree_X_sub_C]; norm_num

private lemma krawtchoukPoly_eval_nat (q n k w : ℕ) (hw : w ≤ n) :
    (krawtchoukPoly q n k).eval (w : ℚ) =
      ∑ j ∈ range (k + 1),
        (-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (k - j) *
          (w.choose j : ℚ) * ((n - w).choose (k - j) : ℚ) := by
  unfold krawtchoukPoly
  rw [poly_eval_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    chooseRatPoly_eval_nat w j]
  have hsub : (chooseRatPoly (Polynomial.C (n : ℚ) - Polynomial.X) (k - j)).eval (w : ℚ) =
      ((n - w).choose (k - j) : ℚ) := by
    have hcomp : chooseRatPoly (Polynomial.C (n : ℚ) - Polynomial.X) (k - j) =
        (chooseRatPoly Polynomial.X (k - j)).comp (Polynomial.C (n : ℚ) - Polynomial.X) := by
      rw [chooseRatPoly_comp, Polynomial.X_comp]
    rw [hcomp, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      ← Nat.cast_sub hw, chooseRatPoly_eval_nat]
  rw [hsub]

private lemma krawtchoukPoly_eval_zero (q n k : ℕ) :
    (krawtchoukPoly q n k).eval 0 = (n.choose k : ℚ) * ((q : ℚ) - 1) ^ k := by
  have h := krawtchoukPoly_eval_nat q n k 0 (Nat.zero_le n)
  rw [Nat.cast_zero] at h
  rw [h, Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro j _ hne
    have h0 : (0 : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)
    simp [h0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0

private lemma lloydPoly_eval_zero (q n e : ℕ) :
    (lloydPoly q n e).eval 0 = ∑ j ∈ range (e + 1), (n.choose j : ℚ) * ((q : ℚ) - 1) ^ j := by
  unfold lloydPoly
  rw [poly_eval_sum]
  exact Finset.sum_congr rfl fun j _ => krawtchoukPoly_eval_zero q n j

private lemma lloydPoly_eval_one (q m e : ℕ) :
    (lloydPoly q (m + 1) e).eval 1 = (m.choose e : ℚ) * ((q : ℚ) - 1) ^ e := by
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, krawtchoukPoly_eval_zero]

private lemma krawtchoukPoly_genfun (q n w : ℕ) (hw : w ≤ n) (A B : Polynomial ℚ) :
    ∑ k ∈ range (n + 1),
        Polynomial.C ((krawtchoukPoly q n k).eval (w : ℚ)) * A ^ (n - k) * B ^ k =
      (A + Polynomial.C ((q : ℚ) - 1) * B) ^ (n - w) * (A - B) ^ w := by
  have h1 : (A + Polynomial.C ((q : ℚ) - 1) * B) ^ (n - w) =
      ∑ a ∈ range (n - w + 1),
        Polynomial.C (((n - w).choose a : ℚ) * ((q : ℚ) - 1) ^ a) *
          A ^ (n - w - a) * B ^ a := by
    rw [add_comm A, add_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, map_mul, map_pow, map_natCast]
    ring
  have h2 : (A - B) ^ w =
      ∑ b ∈ range (w + 1),
        Polynomial.C ((-1 : ℚ) ^ b * (w.choose b : ℚ)) * A ^ (w - b) * B ^ b := by
    rw [sub_eq_add_neg, add_comm A, add_pow]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hneg : (-B) ^ b = Polynomial.C ((-1 : ℚ) ^ b) * B ^ b := by
      rw [show -B = Polynomial.C (-1 : ℚ) * B by simp, mul_pow, map_pow]
    rw [hneg, map_mul, map_natCast]
    ring
  rw [h1, h2, Finset.sum_mul_sum]
  let P := range (n - w + 1) ×ˢ range (w + 1)
  have hmaps : ∀ p ∈ P, p.fst + p.snd ∈ range (n + 1) := by
    rintro ⟨a, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hb' := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    exact Finset.mem_range.mpr (by omega)
  symm
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := range (n + 1)) hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [krawtchoukPoly_eval_nat q n k w hw, map_sum, Finset.sum_mul, Finset.sum_mul]
  let good : Finset ℕ := (range (k + 1)).filter fun b => b ≤ w ∧ k - b ≤ n - w
  have hdrop : ∑ b ∈ range (k + 1),
      Polynomial.C ((-1 : ℚ) ^ b * ((q : ℚ) - 1) ^ (k - b) *
        (w.choose b : ℚ) * ((n - w).choose (k - b) : ℚ)) * A ^ (n - k) * B ^ k =
      ∑ b ∈ good,
        Polynomial.C ((-1 : ℚ) ^ b * ((q : ℚ) - 1) ^ (k - b) *
          (w.choose b : ℚ) * ((n - w).choose (k - b) : ℚ)) * A ^ (n - k) * B ^ k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
    simp only [good, mem_filter, hb, true_and, not_and_or, not_le] at hnot
    rcases hnot with hbw | hkb
    · simp [Nat.choose_eq_zero_of_lt hbw]
    · simp [Nat.choose_eq_zero_of_lt hkb]
  rw [hdrop]
  refine Finset.sum_bij (fun p _ => p.snd) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hsum⟩
    rcases Finset.mem_product.mp hpP with ⟨ha, hb⟩
    have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hb' := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb', by omega⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    have hs₁ := (Finset.mem_filter.mp hp₁).right
    have hs₂ := (Finset.mem_filter.mp hp₂).right
    dsimp at hs₁ hs₂ heq
    ext <;> dsimp <;> omega
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbk, hbw, hkb⟩
    have hbk' := Nat.le_of_lt_succ (Finset.mem_range.mp hbk)
    refine ⟨(k - b, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by dsimp; omega⟩, rfl⟩
  · rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hsum⟩
    rcases Finset.mem_product.mp hpP with ⟨ha, hb⟩
    have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    have hb' := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    dsimp at hsum ⊢
    have hak : a = k - b := by omega
    have hexpA : (n - w - a) + (w - b) = n - k := by omega
    have hexpB : a + b = k := hsum
    subst hak
    calc
      Polynomial.C (((n - w).choose (k - b) : ℚ) * ((q : ℚ) - 1) ^ (k - b)) *
          A ^ (n - w - (k - b)) * B ^ (k - b) *
          (Polynomial.C ((-1 : ℚ) ^ b * (w.choose b : ℚ)) * A ^ (w - b) * B ^ b)
          = Polynomial.C (((-1 : ℚ) ^ b * ((q : ℚ) - 1) ^ (k - b) *
              (w.choose b : ℚ) * ((n - w).choose (k - b) : ℚ))) *
            (A ^ (n - w - (k - b)) * A ^ (w - b)) * (B ^ (k - b) * B ^ b) := by
            simp only [map_mul]; ring
      _ = Polynomial.C ((-1 : ℚ) ^ b * ((q : ℚ) - 1) ^ (k - b) *
              (w.choose b : ℚ) * ((n - w).choose (k - b) : ℚ)) *
            A ^ (n - k) * B ^ k := by
            rw [← pow_add, ← pow_add, hexpA, hexpB]

private lemma krawtchoukPoly_genfun_X (q n w : ℕ) (hw : w ≤ n) :
    ∑ k ∈ range (n + 1), Polynomial.C ((krawtchoukPoly q n k).eval (w : ℚ)) * Polynomial.X ^ k =
      (1 + Polynomial.C ((q : ℚ) - 1) * Polynomial.X) ^ (n - w) * (1 - Polynomial.X) ^ w := by
  simpa using krawtchoukPoly_genfun q n w hw 1 Polynomial.X

private lemma krawtchoukPoly_orth (q n j d : ℕ) (hj : j ≤ n) (hd : d ≤ n) :
    ∑ k ∈ range (n + 1),
        (krawtchoukPoly q n j).eval (k : ℚ) * (krawtchoukPoly q n k).eval (d : ℚ) =
      if j = d then (q : ℚ) ^ n else 0 := by
  let A : Polynomial ℚ := 1 + Polynomial.C ((q : ℚ) - 1) * Polynomial.X
  let B : Polynomial ℚ := 1 - Polynomial.X
  have hAB1 : A + Polynomial.C ((q : ℚ) - 1) * B = Polynomial.C (q : ℚ) := by
    simp only [A, B, map_sub, map_one]; ring
  have hAB2 : A - B = Polynomial.C (q : ℚ) * Polynomial.X := by
    simp only [A, B, map_sub, map_one]; ring
  have hgf := krawtchoukPoly_genfun q n d hd A B
  rw [hAB1, hAB2, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd, ← map_pow] at hgf
  have hcoeff := congr_arg (fun P : Polynomial ℚ => P.coeff j) hgf
  rw [poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  have hlhs :
      ∑ k ∈ range (n + 1),
        (Polynomial.C ((krawtchoukPoly q n k).eval (d : ℚ)) * A ^ (n - k) * B ^ k).coeff j =
      ∑ k ∈ range (n + 1),
        (krawtchoukPoly q n j).eval (k : ℚ) * (krawtchoukPoly q n k).eval (d : ℚ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [mul_assoc, Polynomial.coeff_C_mul]
    have hABk : A ^ (n - k) * B ^ k =
        ∑ r ∈ range (n + 1),
          Polynomial.C ((krawtchoukPoly q n r).eval (k : ℚ)) * Polynomial.X ^ r :=
      (krawtchoukPoly_genfun_X q n k hkn).symm
    rw [hABk, poly_coeff_sum, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, mul_comm]
    · intro r _ hrne
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hrne, ite_false, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  rw [hlhs] at hcoeff
  simpa [mul_ite, mul_one, mul_zero] using hcoeff

private lemma poly_prod_X_sub_C_dvd {S : Finset ℚ} {P : Polynomial ℚ}
    (hroots : ∀ r ∈ S, P.eval r = 0) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)) ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ r ∈ S, P.eval r = 0 := fun r hr => hroots r (Finset.mem_insert_of_mem hr)
    obtain ⟨Q, hQ⟩ := ih hS
    have ha0 : P.eval a = 0 := hroots a (Finset.mem_insert_self a S)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
    have hprod_ne : (∏ r ∈ S, (Polynomial.X - Polynomial.C r).eval a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro har
      exact ha (har ▸ hr)
    have hQa : Q.eval a = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    rw [Finset.prod_insert ha]
    refine ⟨R, ?_⟩
    rw [hQ, hR]
    ring

private lemma poly_monic_prod_X_sub_C (S : Finset ℚ) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).Monic ∧
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).natDegree = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hm1 : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    refine ⟨hm1.mul ih.left, ?_⟩
    rw [Polynomial.natDegree_mul hm1.ne_zero ih.left.ne_zero,
      Polynomial.natDegree_X_sub_C, ih.right, add_comm]

private lemma poly_eq_C_leadingCoeff_mul_prod {S : Finset ℚ} {P : Polynomial ℚ}
    (hP : P ≠ 0) (hroots : ∀ r ∈ S, P.eval r = 0) (hcard : S.card = P.natDegree) :
    P = Polynomial.C P.leadingCoeff * ∏ r ∈ S, (Polynomial.X - Polynomial.C r) := by
  obtain ⟨Q, hQ⟩ := poly_prod_X_sub_C_dvd hroots
  have hmon := poly_monic_prod_X_sub_C S
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hP hQ
  have hdeg : P.natDegree = S.card + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hmon.left.ne_zero hQne, hmon.right]
  have hQdeg : Q.natDegree = 0 := by omega
  have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
  have hlc : P.leadingCoeff = Q.coeff 0 := by
    conv_lhs => rw [hQ, hQc]
    rw [Polynomial.leadingCoeff_mul, hmon.left.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C]
  conv_lhs => rw [hQ, hQc, ← hlc, mul_comm]

private lemma card_powersetCard_filter_inter {n : ℕ} (T : Finset (Fin n)) (j r : ℕ) (hr : r ≤ j) :
    ((univ : Finset (Fin n)).powersetCard j |>.filter fun Δ => (T ∩ Δ).card = r).card =
      T.card.choose r * (n - T.card).choose (j - r) := by
  let L := ((univ : Finset (Fin n)).powersetCard j).filter fun Δ => (T ∩ Δ).card = r
  let R := (T.powersetCard r) ×ˢ ((univ \ T).powersetCard (j - r))
  have hbij : L.card = R.card := by
    refine Finset.card_bij (fun Δ _ => (T ∩ Δ, Δ \ T)) ?_ ?_ ?_
    · intro Δ hΔ
      rcases Finset.mem_filter.mp hΔ with ⟨hΔp, hΔr⟩
      have hΔj : Δ.card = j := (Finset.mem_powersetCard.mp hΔp).right
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hΔr⟩,
        Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro i hi
        exact Finset.mem_sdiff.mpr ⟨mem_univ i, (Finset.mem_sdiff.mp hi).right⟩
      · dsimp only
        have hsplit := Finset.card_sdiff_add_card_inter Δ T
        rw [Finset.inter_comm Δ T, hΔr, hΔj] at hsplit
        omega
    · intro Δ₁ _ Δ₂ _ heq
      have h1 : T ∩ Δ₁ = T ∩ Δ₂ := congr_arg Prod.fst heq
      have h2 : Δ₁ \ T = Δ₂ \ T := congr_arg Prod.snd heq
      ext i
      by_cases hiT : i ∈ T
      · have := Finset.ext_iff.mp h1 i
        simpa [hiT] using this
      · have := Finset.ext_iff.mp h2 i
        simpa [hiT] using this
    · rintro ⟨A, B⟩ hAB
      rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAT, hAr⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBT, hBjr⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        exact (Finset.mem_sdiff.mp (hBT hiB)).right (hAT hiA)
      have hTA : T ∩ (A ∪ B) = A := by
        ext i
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hiT, hiA | hiB⟩
          · exact hiA
          · exact absurd hiT (Finset.mem_sdiff.mp (hBT hiB)).right
        · intro hiA
          exact ⟨hAT hiA, Or.inl hiA⟩
      have hTB : (A ∪ B) \ T = B := by
        ext i
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hiA | hiB, hiT⟩
          · exact absurd (hAT hiA) hiT
          · exact hiB
        · intro hiB
          exact ⟨Or.inr hiB, (Finset.mem_sdiff.mp (hBT hiB)).right⟩
      refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩,
        Prod.ext hTA hTB⟩
      · rw [Finset.card_union_of_disjoint hdisj, hAr, hBjr]
        omega
      · rw [hTA, hAr]
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (subset_univ T), Finset.card_univ, Fintype.card_fin]

private lemma sum_powersetCard_of_inter {n : ℕ} (T : Finset (Fin n)) (j : ℕ) (g : ℕ → ℚ) :
    ∑ Δ ∈ (univ : Finset (Fin n)).powersetCard j, g (T ∩ Δ).card =
      ∑ r ∈ range (j + 1),
        (T.card.choose r : ℚ) * ((n - T.card).choose (j - r) : ℚ) * g r := by
  have hmaps : ∀ Δ ∈ (univ : Finset (Fin n)).powersetCard j, (T ∩ Δ).card ∈ range (j + 1) := by
    intro Δ hΔ
    have hΔj : Δ.card = j := (Finset.mem_powersetCard.mp hΔ).right
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card Finset.inter_subset_right).trans hΔj.le))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have hconst : ∑ Δ ∈ ((univ : Finset (Fin n)).powersetCard j).filter
      (fun Δ => (T ∩ Δ).card = r), g (T ∩ Δ).card =
      (((univ : Finset (Fin n)).powersetCard j).filter fun Δ => (T ∩ Δ).card = r).card • g r := by
    rw [Finset.sum_congr rfl fun Δ hΔ => by rw [(Finset.mem_filter.mp hΔ).right],
      Finset.sum_const]
  rw [hconst, nsmul_eq_mul, card_powersetCard_filter_inter T j r hrj, Nat.cast_mul]

private def charKer {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (z : Fin n → α) (T : Finset (Fin n)) (f : T → α) : ℚ :=
  ∏ i : T, if f i = z i.val then (Fintype.card α : ℚ) - 1 else -1

private lemma sum_charKer_single {α : Type u} [Fintype α] [DecidableEq α] (a : α) :
    ∑ b : α, (if a = b then (Fintype.card α : ℚ) - 1 else -1) = 0 := by
  have hsplit : (univ : Finset α) = insert a (univ.erase a) :=
    (Finset.insert_erase (mem_univ a)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase a univ)]
  simp only [ite_true]
  have hrest : ∑ b ∈ univ.erase a, (if a = b then (Fintype.card α : ℚ) - 1 else -1) =
      -((Fintype.card α : ℚ) - 1) := by
    have hneg : ∀ b ∈ univ.erase a,
        (if a = b then (Fintype.card α : ℚ) - 1 else -1) = (-1 : ℚ) := by
      intro b hb
      have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).left
      simp [hne]
    rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (mem_univ a), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
    ring
  rw [hrest, add_neg_cancel]

private lemma sum_charKer_erase {α : Type u} [Fintype α] [DecidableEq α] (a c : α) :
    ∑ b ∈ univ.erase c, (if a = b then (Fintype.card α : ℚ) - 1 else -1) =
      -(if a = c then (Fintype.card α : ℚ) - 1 else -1) := by
  have h0 := sum_charKer_single a
  have hsplit : (univ : Finset α) = insert c (univ.erase c) :=
    (Finset.insert_erase (mem_univ c)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase c univ)] at h0
  linarith

private def charKerFactor {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (T : Finset (Fin n)) (f : T → α) (i : Fin n) (a : α) : ℚ :=
  if hi : i ∈ T then (if f ⟨i, hi⟩ = a then (Fintype.card α : ℚ) - 1 else -1) else 1

private lemma charKer_eq_prod_univ {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (z : Fin n → α) (T : Finset (Fin n)) (f : T → α) :
    charKer z T f = ∏ i : Fin n, charKerFactor T f i (z i) := by
  unfold charKer charKerFactor
  symm
  rw [← Finset.prod_subset (subset_univ T)]
  · rw [← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun i _ => by simp [i.property]
  · intro i _ hiT; simp [hiT]

private lemma sum_charKer_univ {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    {T : Finset (Fin n)} (hT : 1 ≤ T.card) (f : T → α) :
    ∑ z : Fin n → α, charKer z T f = 0 := by
  simp_rw [charKer_eq_prod_univ]
  rw [← Fintype.prod_sum]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hT
  refine Finset.prod_eq_zero (mem_univ i₀) ?_
  simp only [charKerFactor, hi₀, dite_true]
  exact sum_charKer_single (f ⟨i₀, hi₀⟩)

private lemma sum_charKer_sphere {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : Fin n → α) (T : Finset (Fin n)) (f : T → α) (j : ℕ) :
    ∑ z ∈ univ.filter (fun z : Fin n → α => codeWordDist z c = j), charKer z T f =
      (krawtchoukPoly (Fintype.card α) n j).eval (T.card : ℚ) * charKer c T f := by
  rw [sphere_eq_biUnion_fibers c j, Finset.sum_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  have hfiber : ∀ Δ ∈ (univ : Finset (Fin n)).powersetCard j,
      ∑ z ∈ (univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ),
        charKer z T f =
      (-1 : ℚ) ^ (T ∩ Δ).card * ((Fintype.card α : ℚ) - 1) ^ (j - (T ∩ Δ).card) *
        charKer c T f := by
    intro Δ hΔ
    have hΔj : Δ.card = j := (Finset.mem_powersetCard.mp hΔ).right
    let F : Finset (Fin n → α) :=
      univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ
    have hsum_eq : ∑ z ∈ F, charKer z T f =
        ∑ g : (∀ i : Δ, {a : α // a ≠ c i.val}),
          (∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
            ∏ i : Δ, charKerFactor T f i.val (g i).val := by
      rw [← Finset.sum_coe_sort F]
      refine Fintype.sum_equiv (sphereFiberEquiv c Δ) _ _ fun z => ?_
      rw [charKer_eq_prod_univ]
      have hsplit_u : (univ : Finset (Fin n)) = (univ \ Δ) ∪ Δ := by
        ext i; simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]; tauto
      conv_lhs => rw [hsplit_u, Finset.prod_union Finset.sdiff_disjoint]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiΔ : i ∉ Δ := (Finset.mem_sdiff.mp hi).right
        have hzc : z.val i = c i := by
          by_contra hne
          have : i ∈ univ.filter fun k => z.val k ≠ c k :=
            Finset.mem_filter.mpr ⟨mem_univ i, hne⟩
          rw [(Finset.mem_filter.mp z.property).right] at this
          exact hiΔ this
        rw [hzc]
      · rw [← Finset.prod_coe_sort Δ]
        refine Finset.prod_congr rfl fun i _ => rfl
    change ∑ z ∈ F, charKer z T f = _
    rw [hsum_eq, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (i : Δ) (a : {a : α // a ≠ c i.val}) =>
        charKerFactor T f i.val a.val)]
    have hinner : ∀ i : Δ,
        (∑ a : {a : α // a ≠ c i.val}, charKerFactor T f i.val a.val) =
          (if i.val ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) *
            charKerFactor T f i.val (c i.val) := by
      intro i
      have hsum_er : ∑ a : {a : α // a ≠ c i.val}, charKerFactor T f i.val a.val =
          ∑ b ∈ univ.erase (c i.val), charKerFactor T f i.val b := by
        rw [← Finset.sum_coe_sort (univ.erase (c i.val))]
        refine Fintype.sum_equiv
          { toFun := fun a => ⟨a.val, Finset.mem_erase.mpr ⟨a.property, mem_univ _⟩⟩
            invFun := fun b => ⟨b.val, (Finset.mem_erase.mp b.property).left⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun _ => rfl
      rw [hsum_er]
      by_cases hiT : i.val ∈ T
      · simp only [charKerFactor, hiT, dite_true, ite_true]
        rw [sum_charKer_erase, neg_one_mul]
      · simp only [charKerFactor, hiT, dite_false, ite_false, mul_one, Finset.sum_const,
          nsmul_eq_mul, Finset.card_erase_of_mem (mem_univ (c i.val)), Finset.card_univ]
        have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨c i.val⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib,
      Finset.prod_coe_sort Δ (fun i => if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1),
      Finset.prod_coe_sort Δ (fun i => charKerFactor T f i (c i))]
    have hfac1 : (∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
        (∏ i ∈ Δ, charKerFactor T f i (c i)) = charKer c T f := by
      rw [← Finset.prod_union Finset.sdiff_disjoint]
      have hu : (univ \ Δ) ∪ Δ = univ := by
        ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and, iff_true]; tauto
      rw [hu, charKer_eq_prod_univ]
    have hfac2 : ∏ i ∈ Δ, (if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) =
        (-1 : ℚ) ^ (T ∩ Δ).card * ((Fintype.card α : ℚ) - 1) ^ (j - (T ∩ Δ).card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : (Δ.filter fun i => i ∈ T) = T ∩ Δ := by
        ext i; simp only [mem_filter, mem_inter]; tauto
      have h2 : (Δ.filter fun i => i ∉ T).card = j - (T ∩ Δ).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := Δ) (p := fun i => i ∈ T)
        rw [h1, hΔj] at hs
        omega
      rw [h1, h2]
    calc (∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
          ((∏ i ∈ Δ, if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) *
            ∏ i ∈ Δ, charKerFactor T f i (c i))
        = (∏ i ∈ Δ, if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) *
            ((∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
              ∏ i ∈ Δ, charKerFactor T f i (c i)) := by ring
      _ = (-1 : ℚ) ^ (T ∩ Δ).card * ((Fintype.card α : ℚ) - 1) ^ (j - (T ∩ Δ).card) *
            charKer c T f := by rw [hfac1, hfac2]
  rw [Finset.sum_congr rfl hfiber, ← Finset.sum_mul]
  congr 1
  rw [sum_powersetCard_of_inter T j
    (fun r => (-1 : ℚ) ^ r * ((Fintype.card α : ℚ) - 1) ^ (j - r))]
  rw [krawtchoukPoly_eval_nat (Fintype.card α) n j T.card
    (by simpa using Finset.card_le_univ T)]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma sum_charKer_gram_single {α : Type u} [Fintype α] [DecidableEq α] (a b : α) :
    ∑ x : α, (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
        (if x = b then (Fintype.card α : ℚ) - 1 else -1) =
      (Fintype.card α : ℚ) * (if a = b then (Fintype.card α : ℚ) - 1 else -1) := by
  have hpos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have hsplit : (univ : Finset α) = insert a (univ.erase a) :=
      (Finset.insert_erase (mem_univ a)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase a univ)]
    simp only [ite_true]
    have hrest : ∑ x ∈ univ.erase a,
        (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
          (if x = a then (Fintype.card α : ℚ) - 1 else -1) =
        (Fintype.card α : ℚ) - 1 := by
      have h1 : ∀ x ∈ univ.erase a,
          (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
            (if x = a then (Fintype.card α : ℚ) - 1 else -1) = 1 := by
        intro x hx; simp [(Finset.mem_erase.mp hx).left]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, Nat.cast_sub hpos, Nat.cast_one]
    rw [hrest]; ring
  · simp only [hab, ite_false]
    have hge2 : 2 ≤ Fintype.card α := by
      have hpair : ({a, b} : Finset α).card ≤ (univ : Finset α).card :=
        Finset.card_le_univ _
      rw [Finset.card_pair hab, Finset.card_univ] at hpair
      exact hpair
    have hsplit1 : (univ : Finset α) = insert a (univ.erase a) :=
      (Finset.insert_erase (mem_univ a)).symm
    have hb_er : b ∈ univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩
    have hsplit2 : univ.erase a = insert b ((univ.erase a).erase b) :=
      (Finset.insert_erase hb_er).symm
    rw [hsplit1, Finset.sum_insert (Finset.notMem_erase a univ),
      hsplit2, Finset.sum_insert (Finset.notMem_erase b _)]
    simp only [ite_true, hab, ite_false, Ne.symm hab]
    have hrest : ∑ x ∈ (univ.erase a).erase b,
        (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
          (if x = b then (Fintype.card α : ℚ) - 1 else -1) =
        (Fintype.card α : ℚ) - 2 := by
      have h1 : ∀ x ∈ (univ.erase a).erase b,
          (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
            (if x = b then (Fintype.card α : ℚ) - 1 else -1) = 1 := by
        intro x hx
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).left
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).right).left
        simp [hxa, hxb]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem (mem_univ a),
        Finset.card_univ]
      have hsub : ((Fintype.card α - 1 - 1 : ℕ) : ℚ) = (Fintype.card α : ℚ) - 2 := by
        have h2 : Fintype.card α - 1 - 1 = Fintype.card α - 2 := by omega
        rw [h2, Nat.cast_sub hge2]
        norm_num
      exact hsub
    rw [hrest]; ring

private lemma sum_charKer_gram {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
    (z c : Fin n → α) (k : ℕ) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, charKer z T f * charKer c T f =
      (Fintype.card α : ℚ) ^ k *
        (krawtchoukPoly (Fintype.card α) n k).eval (codeWordDist z c : ℚ) := by
  let D : Finset (Fin n) := univ.filter fun i => z i ≠ c i
  have hinner : ∀ T ∈ (univ : Finset (Fin n)).powersetCard k,
      ∑ f : T → α, charKer z T f * charKer c T f =
        (Fintype.card α : ℚ) ^ k *
          (-1 : ℚ) ^ (D ∩ T).card * ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) := by
    intro T hT
    have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).right
    have hprod : ∀ f : T → α, charKer z T f * charKer c T f =
        ∏ i : T, (if f i = z i.val then (Fintype.card α : ℚ) - 1 else -1) *
          (if f i = c i.val then (Fintype.card α : ℚ) - 1 else -1) := fun f => by
      unfold charKer; rw [Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (i : T) (x : α) =>
      (if x = z i.val then (Fintype.card α : ℚ) - 1 else -1) *
        (if x = c i.val then (Fintype.card α : ℚ) - 1 else -1))]
    simp_rw [sum_charKer_gram_single]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hTk,
      Finset.prod_coe_sort T (fun i => if z i = c i then (Fintype.card α : ℚ) - 1 else -1)]
    have hfac : ∏ i ∈ T, (if z i = c i then (Fintype.card α : ℚ) - 1 else -1) =
        (-1 : ℚ) ^ (D ∩ T).card * ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
      have hne : (T.filter fun i => ¬ z i = c i) = D ∩ T := by
        ext i; simp only [D, mem_filter, mem_inter, mem_univ, true_and]; tauto
      have heq : (T.filter fun i => z i = c i).card = k - (D ∩ T).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := T) (p := fun i => z i = c i)
        rw [hne, hTk] at hs
        omega
      rw [hne, heq]
    rw [hfac]; ring
  rw [Finset.sum_congr rfl hinner]
  have hpull : ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
      (Fintype.card α : ℚ) ^ k * (-1 : ℚ) ^ (D ∩ T).card *
        ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) =
      (Fintype.card α : ℚ) ^ k * ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        (-1 : ℚ) ^ (D ∩ T).card * ((Fintype.card α : ℚ) - 1) ^ (k - (D ∩ T).card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hpull]
  congr 1
  rw [sum_powersetCard_of_inter D k
    (fun r => (-1 : ℚ) ^ r * ((Fintype.card α : ℚ) - 1) ^ (k - r))]
  rw [krawtchoukPoly_eval_nat (Fintype.card α) n k (codeWordDist z c)
    (codeWordDist_le_length z c)]
  have hDc : D.card = codeWordDist z c := rfl
  rw [hDc]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma poly_eq_sum_krawtchouk {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    ∀ g : Polynomial ℚ, g.natDegree ≤ d →
      ∃ lam : ℕ → ℚ, g = ∑ j ∈ range (d + 1), Polynomial.C (lam j) * krawtchoukPoly q n j := by
  induction d with
  | zero =>
    intro g hg
    refine ⟨fun _ => g.coeff 0, ?_⟩
    rw [Finset.sum_range_one, krawtchoukPoly_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hg)
  | succ d ih =>
    intro g hg
    let lc : ℚ := (krawtchoukPoly q n (d + 1)).coeff (d + 1)
    have hlc_ne : lc ≠ 0 := by
      simp only [lc, krawtchoukPoly_coeff_top]
      have hq0 : (q : ℚ) ≠ 0 := by positivity
      have hfac : ((d + 1).factorial : ℚ) ≠ 0 := by positivity
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hq0)) (inv_ne_zero hfac)
    let ctop : ℚ := g.coeff (d + 1) * lc⁻¹
    let g' : Polynomial ℚ := g - Polynomial.C ctop * krawtchoukPoly q n (d + 1)
    have hg'_deg : g'.natDegree ≤ d := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      simp only [g', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmd : m = d + 1
      · subst hmd
        simp only [ctop, lc]
        rw [mul_assoc, inv_mul_cancel₀ hlc_ne, mul_one, sub_self]
      · have hgt : d + 1 < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (krawtchoukPoly_natDegree_le q n (d + 1)) hgt),
          mul_zero, sub_zero]
    obtain ⟨lam', hlam'⟩ := ih g' hg'_deg
    refine ⟨fun j => if j = d + 1 then ctop else lam' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [ite_true]
    have hsum_eq : ∑ j ∈ range (d + 1),
        Polynomial.C (if j = d + 1 then ctop else lam' j) * krawtchoukPoly q n j = g' := by
      rw [hlam']
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ d + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
      simp [hne]
    rw [hsum_eq]
    simp only [g', sub_add_cancel]

/-- General `q`-ary nonlinear Lloyd's theorem (Lloyd 1957; Lenstra 1972): for every finite
alphabet `α` of size `q ≥ 2`, every `1 ≤ e ≤ n`, and every `e`-perfect code `C`, Lloyd's polynomial
`lloydPoly q n e` has `e` distinct integer roots in `{1, …, n}` and splits completely over them. -/
theorem lloyd_theorem {α : Type u} [Fintype α] [DecidableEq α] {n e : ℕ}
    (hq : 2 ≤ Fintype.card α) (he1 : 1 ≤ e) (hen : e ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    ∃ x : Fin e → ℕ,
      StrictMono x ∧
      (∀ i : Fin e, 1 ≤ x i ∧ x i ≤ n) ∧
      (∀ i : Fin e, (lloydPoly (Fintype.card α) n e).eval (x i : ℚ) = 0) ∧
      Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (Fintype.card α) n e =
        Polynomial.C ((Fintype.card α : ℚ) ^ e) *
          ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)) := by
  classical
  set q := Fintype.card α
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hball_sum : ∀ (T : Finset (Fin (m + 1))) (f : T → α) (c : Fin (m + 1) → α),
      ∑ z ∈ univ.filter (fun z => codeWordDist z c ≤ e), charKer z T f =
        (lloydPoly q (m + 1) e).eval (T.card : ℚ) * charKer c T f := by
    intro T f c
    have hpart : (univ.filter fun z : Fin (m + 1) → α => codeWordDist z c ≤ e) =
        (range (e + 1)).biUnion fun j =>
          univ.filter fun z : Fin (m + 1) → α => codeWordDist z c = j := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
      exact ⟨fun hz => ⟨codeWordDist z c, Nat.lt_succ_of_le hz, rfl⟩,
        fun ⟨_, hj, rfl⟩ => Nat.le_of_lt_succ hj⟩
    rw [hpart, Finset.sum_biUnion]
    · simp_rw [sum_charKer_sphere, ← Finset.sum_mul]
      unfold lloydPoly
      rw [poly_eval_sum]
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      exact hne ((Finset.mem_filter.mp hz₁).right.symm.trans (Finset.mem_filter.mp hz₂).right)
  have hlloyd_ann : ∀ (k : ℕ), 1 ≤ k → ∀ (T : Finset (Fin (m + 1))), T.card = k →
      ∀ (f : T → α),
      (lloydPoly q (m + 1) e).eval (k : ℚ) * (∑ c ∈ C, charKer c T f) = 0 := by
    intro k hk T hTk f
    have huniv : (univ : Finset (Fin (m + 1) → α)) =
        C.biUnion fun c => univ.filter fun z => codeWordDist z c ≤ e := by
      ext z
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      obtain ⟨c, ⟨hcC, hdz⟩, _⟩ := hC z
      exact ⟨c, hcC, hdz⟩
    have hdisj : Set.PairwiseDisjoint (C : Set (Fin (m + 1) → α))
        (fun c => univ.filter fun z => codeWordDist z c ≤ e) := by
      intro c₁ hc₁ c₂ hc₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨c, _, huniq⟩ := hC z
      exact hne ((huniq c₁ ⟨hc₁, (Finset.mem_filter.mp hz₁).right⟩).trans
        (huniq c₂ ⟨hc₂, (Finset.mem_filter.mp hz₂).right⟩).symm)
    have h0 : ∑ z : Fin (m + 1) → α, charKer z T f = 0 :=
      sum_charKer_univ (hTk ▸ hk) f
    calc
      (lloydPoly q (m + 1) e).eval (k : ℚ) * (∑ c ∈ C, charKer c T f)
          = ∑ c ∈ C, (lloydPoly q (m + 1) e).eval (T.card : ℚ) * charKer c T f := by
            rw [hTk, Finset.mul_sum]
      _ = ∑ c ∈ C, ∑ z ∈ univ.filter (fun z => codeWordDist z c ≤ e), charKer z T f :=
            Finset.sum_congr rfl fun c _ => (hball_sum T f c).symm
      _ = ∑ z ∈ C.biUnion (fun c => univ.filter fun z => codeWordDist z c ≤ e),
            charKer z T f := (Finset.sum_biUnion hdisj).symm
      _ = ∑ z : Fin (m + 1) → α, charKer z T f := by rw [← huniv]
      _ = 0 := h0
  let S : Finset ℕ := (Icc 1 (m + 1)).filter fun k =>
    ∃ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
      ∃ f : T → α, ∑ c ∈ C, charKer c T f ≠ 0
  have hS_roots : ∀ k ∈ S, (lloydPoly q (m + 1) e).eval (k : ℚ) = 0 := by
    intro k hkS
    rcases Finset.mem_filter.mp hkS with ⟨hkIcc, T, hT, f, hne⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).left
    have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).right
    exact (mul_eq_zero.mp (hlloyd_ann k hk1 T hTk f)).resolve_right hne
  have hS_ge_e : e ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hα_ne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a₀⟩ := hα_ne
    have hCne : C.Nonempty := by
      obtain ⟨c, ⟨hcC, _⟩, _⟩ := hC (fun _ => a₀)
      exact ⟨c, hcC⟩
    obtain ⟨c₀, hc₀C⟩ := hCne
    have hex_diff : ∀ i : Fin (m + 1), ∃ b : α, b ≠ c₀ i := by
      intro i
      have hcard_er : (univ.erase (c₀ i)).card = q - 1 := by
        rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (univ.erase (c₀ i)).card)
      exact ⟨b, (Finset.mem_erase.mp hb).left⟩
    choose diff hdiff using hex_diff
    let z : Fin (m + 1) → α := fun i => if i.val < e then diff i else c₀ i
    have hdzc0 : codeWordDist z c₀ = e := by
      unfold codeWordDist
      have hfilt : (univ.filter fun i : Fin (m + 1) => z i ≠ c₀ i) =
          univ.filter fun i : Fin (m + 1) => i.val < e := by
        ext i
        simp only [mem_filter, mem_univ, true_and, z]
        by_cases hi : i.val < e
        · simp [hi, hdiff i]
        · simp [hi]
      rw [hfilt]
      have hbij : (univ.filter fun i : Fin (m + 1) => i.val < e).card = (range e).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).right
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hke : k < e := Finset.mem_range.mp hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, hke⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hN_zero : ∀ j ≤ S.card,
        (C.filter fun c => codeWordDist z c = j).card = 0 := by
      intro j hj
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hcC hdzc
      have hle : codeWordDist z c ≤ e := by omega
      obtain ⟨c', _, huniq⟩ := hC z
      have hcc0 : c = c₀ := (huniq c ⟨hcC, hle⟩).trans (huniq c₀ ⟨hc₀C, hdzc0.le⟩).symm
      rw [hcc0, hdzc0] at hdzc
      omega
    let g : Polynomial ℚ := ∏ k ∈ S, (Polynomial.X - Polynomial.C (k : ℚ))
    have hg_deg : g.natDegree ≤ S.card := by
      have hS_inj : (S.image (Nat.cast : ℕ → ℚ)).card = S.card :=
        Finset.card_image_of_injective S Nat.cast_injective
      have hg_eq : g = ∏ r ∈ S.image (Nat.cast : ℕ → ℚ), (Polynomial.X - Polynomial.C r) := by
        unfold g
        rw [Finset.prod_image (fun a _ b _ h => Nat.cast_injective h)]
      rw [hg_eq, (poly_monic_prod_X_sub_C _).right, hS_inj]
    obtain ⟨lam, hlam⟩ := poly_eq_sum_krawtchouk hq1 (m + 1) S.card g hg_deg
    let A : ℕ → ℚ := fun k =>
      (q : ℚ)⁻¹ ^ k * ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
        ∑ f : T → α, charKer z T f * ∑ c ∈ C, charKer c T f
    have hA_eq : ∀ k : ℕ,
        A k = ∑ c ∈ C, (krawtchoukPoly q (m + 1) k).eval (codeWordDist z c : ℚ) := by
      intro k
      simp only [A]
      have hswap : ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
          ∑ f : T → α, charKer z T f * ∑ c ∈ C, charKer c T f =
          ∑ c ∈ C, ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
            ∑ f : T → α, charKer z T f * charKer c T f := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_comm
      rw [hswap]
      simp_rw [sum_charKer_gram, ← Finset.mul_sum]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq_ne, one_pow, one_mul]
    have hA_zero : ∀ k ∈ Icc 1 (m + 1), k ∉ S → A k = 0 := by
      intro k hkIcc hkS
      simp only [A]
      suffices h0 : ∑ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
          ∑ f : T → α, charKer z T f * ∑ c ∈ C, charKer c T f = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun f _ => ?_
      have hsum0 : ∑ c ∈ C, charKer c T f = 0 := by
        by_contra hne
        exact hkS (Finset.mem_filter.mpr ⟨hkIcc, T, hT, f, hne⟩)
      rw [hsum0, mul_zero]
    have hA0 : A 0 = (C.card : ℚ) := by
      rw [hA_eq 0]
      simp [krawtchoukPoly_zero]
    have hinv : ∀ j ≤ S.card,
        ∑ k ∈ range (m + 2), (krawtchoukPoly q (m + 1) j).eval (k : ℚ) * A k = 0 := by
      intro j hj
      have hj_le : j ≤ m + 1 := by omega
      simp_rw [hA_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ c ∈ C,
          ∑ k ∈ range (m + 2), (krawtchoukPoly q (m + 1) j).eval (k : ℚ) *
            (krawtchoukPoly q (m + 1) k).eval (codeWordDist z c : ℚ) = 0 := by
        intro c hcC
        rw [krawtchoukPoly_orth q (m + 1) j (codeWordDist z c) hj_le
          (codeWordDist_le_length z c)]
        have hne : j ≠ codeWordDist z c := by
          intro heq
          have hmem : c ∈ C.filter fun c => codeWordDist z c = j :=
            Finset.mem_filter.mpr ⟨hcC, heq.symm⟩
          have hpos := Finset.card_pos.mpr ⟨c, hmem⟩
          have h0 := hN_zero j hj
          omega
        simp [hne]
      exact Finset.sum_eq_zero hterm
    have htot0 : ∑ k ∈ range (m + 2), g.eval (k : ℚ) * A k = 0 := by
      have hg_eval : ∀ k : ℕ, g.eval (k : ℚ) =
          ∑ j ∈ range (S.card + 1), lam j * (krawtchoukPoly q (m + 1) j).eval (k : ℚ) := by
        intro k
        conv_lhs => rw [hlam]
        rw [poly_eval_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      simp_rw [hg_eval, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ S.card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show (∑ k ∈ range (m + 2),
          lam j * (krawtchoukPoly q (m + 1) j).eval (k : ℚ) * A k) =
          lam j * ∑ k ∈ range (m + 2), (krawtchoukPoly q (m + 1) j).eval (k : ℚ) * A k by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring]
      rw [hinv j hj_le, mul_zero]
    have htot_eq : ∑ k ∈ range (m + 2), g.eval (k : ℚ) * A k = g.eval 0 * (C.card : ℚ) := by
      rw [Finset.sum_eq_single 0]
      · rw [Nat.cast_zero, hA0]
      · intro k hk hne
        have hkIcc : k ∈ Icc 1 (m + 1) := by
          rw [Finset.mem_Icc]
          have := Finset.mem_range.mp hk
          omega
        by_cases hkS : k ∈ S
        · have hgk0 : g.eval (k : ℚ) = 0 := by
            unfold g
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero hkS (by simp)
          rw [hgk0, zero_mul]
        · rw [hA_zero k hkIcc hkS, mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
    rw [htot_eq] at htot0
    have hCpos : (C.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨c₀, hc₀C⟩)
    have hg0_ne : g.eval 0 ≠ 0 := by
      unfold g
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro k hkS
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).left).left
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hg0_ne hCpos htot0
  have hPne : lloydPoly q (m + 1) e ≠ 0 := by
    intro h0
    have hlc := lloydPoly_leadingCoeff hq1 m e
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    have hne : (-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero e (neg_ne_zero.mpr hq_ne)) (inv_ne_zero (by positivity))
    exact hne hlc.symm
  let SQ : Finset ℚ := S.image (Nat.cast : ℕ → ℚ)
  have hSQ_card : SQ.card = S.card := Finset.card_image_of_injective S Nat.cast_injective
  have hSQ_roots : ∀ r ∈ SQ, (lloydPoly q (m + 1) e).eval r = 0 := by
    intro r hr
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hr
    exact hS_roots k hkS
  have hS_le_e : S.card ≤ e := by
    obtain ⟨Q, hQ⟩ := poly_prod_X_sub_C_dvd hSQ_roots
    have hmon := poly_monic_prod_X_sub_C SQ
    have hQne : Q ≠ 0 := fun h0 => hPne (by rw [hQ, h0, mul_zero])
    have hdeg := lloydPoly_natDegree hq1 m e
    rw [hQ, Polynomial.natDegree_mul hmon.left.ne_zero hQne, hmon.right, hSQ_card] at hdeg
    omega
  have hS_eq : S.card = e := le_antisymm hS_le_e hS_ge_e
  let emb : Fin e ↪o ℕ := S.orderEmbOfFin hS_eq
  refine ⟨emb, emb.strictMono, ?_, ?_, ?_⟩
  · intro i
    have hmem : emb i ∈ S := Finset.orderEmbOfFin_mem S hS_eq i
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).left
  · intro i
    exact hS_roots (emb i) (Finset.orderEmbOfFin_mem S hS_eq i)
  · have hsplit := poly_eq_C_leadingCoeff_mul_prod hPne hSQ_roots
      (by rw [hSQ_card, hS_eq, lloydPoly_natDegree hq1 m e])
    have hprod_eq : ∏ r ∈ SQ, (Polynomial.X - Polynomial.C r) =
        ∏ i : Fin e, (Polynomial.X - Polynomial.C (emb i : ℚ)) := by
      simp only [SQ]
      rw [Finset.prod_image (fun a _ b _ h => Nat.cast_injective h)]
      symm
      refine Finset.prod_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.orderEmbOfFin_mem S hS_eq i
      · intro i₁ _ i₂ _ h; exact emb.injective h
      · intro k hkS
        have hrange := Finset.range_orderEmbOfFin S hS_eq
        have : k ∈ Set.range emb := by rw [hrange]; exact hkS
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, mem_univ i, rfl⟩
      · intro i _; rfl
    rw [hsplit, hprod_eq, lloydPoly_leadingCoeff hq1 m e, ← mul_assoc, ← map_mul]
    congr 1
    congr 1
    have hfac : (e.factorial : ℚ) ≠ 0 := by positivity
    calc
      (-1 : ℚ) ^ e * (e.factorial : ℚ) * ((-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹)
          = ((-1 : ℚ) * -(q : ℚ)) ^ e * ((e.factorial : ℚ) * (e.factorial : ℚ)⁻¹) := by
            rw [mul_pow]; ring
      _ = (q : ℚ) ^ e := by rw [mul_inv_cancel₀ hfac, mul_one, neg_mul_neg, one_mul]

/-! ### Section D: Tietäväinen–van Lint–Zinoviev–Leontiev prime-power classification -/

private def sphereVol (q n e : ℕ) : ℕ :=
  ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j

private lemma isPerfectCode_equiv_alphabet {α : Type u} {β : Type*}
    [DecidableEq α] [DecidableEq β] {n e : ℕ} (eqv : α ≃ β)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    let f : (Fin n → α) → (Fin n → β) := fun c i => eqv (c i)
    (C.image f).card = C.card ∧ IsPerfectCode e (C.image f) := by
  let f : (Fin n → α) → (Fin n → β) := fun c i => eqv (c i)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    funext i
    exact eqv.injective (congr_fun h i)
  have hdist : ∀ x y : Fin n → α, codeWordDist (f x) (f y) = codeWordDist x y := by
    intro x y
    unfold codeWordDist
    congr 1; ext i
    simp [f, eqv.injective.ne_iff]
  refine ⟨Finset.card_image_of_injective C hf_inj, ?_⟩
  intro z
  let z' : Fin n → α := fun i => eqv.symm (z i)
  have hfz' : f z' = z := by funext i; simp [f, z']
  obtain ⟨c, ⟨hcC, hdzc⟩, huniq⟩ := hC z'
  refine ⟨f c, ⟨Finset.mem_image_of_mem f hcC, by rw [← hfz', hdist]; exact hdzc⟩, ?_⟩
  rintro y ⟨hy, hzy⟩
  obtain ⟨c', hc'C, rfl⟩ := Finset.mem_image.mp hy
  rw [← hfz', hdist] at hzy
  rw [huniq c' ⟨hc'C, hzy⟩]

private lemma binary_half_choose_sum (e : ℕ) :
    2 * ∑ j ∈ range (e + 1), (2 * e + 1).choose j = 2 ^ (2 * e + 1) := by
  have htot : ∑ j ∈ range (2 * e + 2), (2 * e + 1).choose j = 2 ^ (2 * e + 1) :=
    Nat.sum_range_choose (2 * e + 1)
  have hsplit : ∑ j ∈ range (2 * e + 2), (2 * e + 1).choose j =
      (∑ j ∈ range (e + 1), (2 * e + 1).choose j) +
      (∑ j ∈ range (e + 1), (2 * e + 1).choose (e + 1 + j)) := by
    rw [show 2 * e + 2 = (e + 1) + (e + 1) by omega, Finset.sum_range_add]
  have hsym : ∑ j ∈ range (e + 1), (2 * e + 1).choose (e + 1 + j) =
      ∑ j ∈ range (e + 1), (2 * e + 1).choose j := by
    refine Finset.sum_bij (fun j _ => e - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨e - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : 2 * e + 1 - (e - j) = e + 1 + j := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
  rw [hsplit, hsym] at htot
  omega

private lemma exists_binaryRepetition_perfect {α : Type u} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 2) (e : ℕ) :
    ∃ C : Finset (Fin (2 * e + 1) → α), C.card = 2 ∧ IsPerfectCode e C := by
  let C2 : Finset (Fin (2 * e + 1) → ZMod 2) := {0, fun _ => 1}
  have hne : (0 : Fin (2 * e + 1) → ZMod 2) ≠ (fun _ => 1) := by
    intro h
    have h01 : (0 : ZMod 2) = 1 := congr_fun h ⟨0, by omega⟩
    have h01_ne : (0 : ZMod 2) ≠ 1 := by decide
    exact h01_ne h01
  have hC2card : C2.card = 2 := Finset.card_pair hne
  have hC2perf : IsPerfectCode e C2 := by
    apply isPerfectCode_of_minDist_of_card
    · intro c₁ hc₁ c₂ hc₂ hcne
      have hdist01 : codeWordDist (0 : Fin (2 * e + 1) → ZMod 2) (fun _ => 1) = 2 * e + 1 := by
        unfold codeWordDist
        have hall : (univ.filter fun i : Fin (2 * e + 1) => (0 : ZMod 2) ≠ 1) = univ := by
          ext i; simp
        change (univ.filter fun i : Fin (2 * e + 1) => (0 : ZMod 2) ≠ 1).card = 2 * e + 1
        rw [hall, Finset.card_univ, Fintype.card_fin]
      simp only [C2, mem_insert, mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact absurd rfl hcne
      · omega
      · rw [codeWordDist_comm]; omega
      · exact absurd rfl hcne
    · rw [hC2card, ZMod.card]
      simpa using binary_half_choose_sum e
  have eqv : ZMod 2 ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hq])
  obtain ⟨hcard, hperf⟩ := isPerfectCode_equiv_alphabet eqv hC2perf
  exact ⟨_, hcard.trans hC2card, hperf⟩

private lemma exists_hamming_perfect {α : Type u} [Fintype α] [DecidableEq α]
    {p f r : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f) :
    ∃ C : Finset (Fin ((p ^ (f * r) - 1) / (p ^ f - 1)) → α),
      C.card = (p ^ f) ^ ((p ^ (f * r) - 1) / (p ^ f - 1) - r) ∧
      IsPerfectCode 1 C := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fintype (GaloisField p f) := Fintype.ofFinite (GaloisField p f)
  have hFcard : Fintype.card (GaloisField p f) = p ^ f :=
    (Nat.card_eq_fintype_card (α := GaloisField p f)).symm.trans (GaloisField.card p f (by omega))
  have hq_ge2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  let cols : Finset (Fin r → GaloisField p f) :=
    univ.filter fun v : Fin r → GaloisField p f =>
      ∃ k : Fin r, v k = 1 ∧ ∀ j : Fin r, j < k → v j = 0
  have hcols_mul : cols.card * (p ^ f - 1) = p ^ (f * r) - 1 := by
    let P := cols ×ˢ (univ.erase (0 : GaloisField p f))
    let U := (univ : Finset (Fin r → GaloisField p f)).erase 0
    have hbij : P.card = U.card := by
      refine Finset.card_bij (fun vc _ => vc.snd • vc.fst) ?_ ?_ ?_
      · rintro ⟨v, c⟩ hvc
        rcases Finset.mem_product.mp hvc with ⟨hv, hc⟩
        dsimp only at hv hc
        rcases (Finset.mem_filter.mp hv).right with ⟨k, hvk, _⟩
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).left
        refine Finset.mem_erase.mpr ⟨fun h0 => ?_, mem_univ _⟩
        have hk0 : c * v k = 0 := congr_fun h0 k
        rw [hvk, mul_one] at hk0
        exact hc0 hk0
      · rintro ⟨v₁, c₁⟩ h1 ⟨v₂, c₂⟩ h2 heq
        rcases Finset.mem_product.mp h1 with ⟨hv₁, hc₁⟩
        rcases Finset.mem_product.mp h2 with ⟨hv₂, hc₂⟩
        dsimp only at hv₁ hc₁ hv₂ hc₂ heq
        rcases (Finset.mem_filter.mp hv₁).right with ⟨k₁, hvk₁, hlt₁⟩
        rcases (Finset.mem_filter.mp hv₂).right with ⟨k₂, hvk₂, hlt₂⟩
        have hc₁0 : c₁ ≠ 0 := (Finset.mem_erase.mp hc₁).left
        have hc₂0 : c₂ ≠ 0 := (Finset.mem_erase.mp hc₂).left
        have hk : k₁ = k₂ := by
          rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
          · have hk1 : c₁ * v₁ k₁ = c₂ * v₂ k₁ := congr_fun heq k₁
            rw [hvk₁, mul_one, hlt₂ k₁ hlt, mul_zero] at hk1
            exact absurd hk1 hc₁0
          · exact heqk
          · have hk2 : c₁ * v₁ k₂ = c₂ * v₂ k₂ := congr_fun heq k₂
            rw [hvk₂, mul_one, hlt₁ k₂ hgt, mul_zero] at hk2
            exact absurd hk2.symm hc₂0
        subst hk
        have hc_eq : c₁ = c₂ := by
          have hk1 : c₁ * v₁ k₁ = c₂ * v₂ k₁ := congr_fun heq k₁
          rwa [hvk₁, hvk₂, mul_one, mul_one] at hk1
        subst hc_eq
        have hv_eq : v₁ = v₂ := by
          funext i
          exact mul_left_cancel₀ hc₁0 (congr_fun heq i)
        exact Prod.ext hv_eq rfl
      · intro w hw
        have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).left
        let suppW : Finset (Fin r) := univ.filter fun i => w i ≠ 0
        have hne : suppW.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hw0
          funext i
          by_contra hwi
          have : i ∈ suppW := Finset.mem_filter.mpr ⟨mem_univ i, hwi⟩
          rw [hempty] at this
          exact Finset.notMem_empty i this
        let k : Fin r := suppW.min' hne
        have hk_mem : k ∈ suppW := Finset.min'_mem suppW hne
        have hwk : w k ≠ 0 := (Finset.mem_filter.mp hk_mem).right
        let v : Fin r → GaloisField p f := (w k)⁻¹ • w
        have hv_mem : v ∈ cols := by
          refine Finset.mem_filter.mpr ⟨mem_univ v, k, ?_, ?_⟩
          · simp [v, inv_mul_cancel₀ hwk]
          · intro j hj
            have hwj : w j = 0 := by
              by_contra hnz
              have hj_mem : j ∈ suppW := Finset.mem_filter.mpr ⟨mem_univ j, hnz⟩
              have hle : k ≤ j := Finset.min'_le suppW j hj_mem
              exact absurd hj (not_lt.mpr hle)
            simp [v, hwj]
        refine ⟨(v, w k), Finset.mem_product.mpr ⟨hv_mem,
          Finset.mem_erase.mpr ⟨hwk, mem_univ _⟩⟩, ?_⟩
        funext i
        simp [v, mul_inv_cancel_left₀ hwk]
    rw [Finset.card_product, Finset.card_erase_of_mem (mem_univ (0 : GaloisField p f)),
      Finset.card_univ, hFcard] at hbij
    rw [Finset.card_erase_of_mem (mem_univ (0 : Fin r → GaloisField p f)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, hFcard, ← pow_mul] at hbij
    exact hbij
  set n := (p ^ (f * r) - 1) / (p ^ f - 1)
  have hcols_card : cols.card = n := by
    have hpos : 0 < p ^ f - 1 := by omega
    calc cols.card = (cols.card * (p ^ f - 1)) / (p ^ f - 1) :=
          (Nat.mul_div_cancel _ hpos).symm
      _ = n := by rw [hcols_mul]
  have hn_mul : n * (p ^ f - 1) = p ^ (f * r) - 1 := by rw [← hcols_card, hcols_mul]
  have hr_le_n : r ≤ n := by
    have hpow_ge : 1 + r * (p ^ f - 1) ≤ p ^ (f * r) := by
      rw [pow_mul]
      have hbern : ∀ m : ℕ, 1 + m * (p ^ f - 1) ≤ (p ^ f) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          have h1 : (1 + m * (p ^ f - 1)) * (p ^ f) ≤ (p ^ f) ^ m * p ^ f :=
            Nat.mul_le_mul_right _ ih
          have h2 : 1 + (m + 1) * (p ^ f - 1) ≤ (1 + m * (p ^ f - 1)) * (p ^ f) := by
            have hq1 : 1 ≤ p ^ f := by omega
            zify [hq1]
            have hnn : (0 : ℤ) ≤ (m : ℤ) * ((p : ℤ) ^ f - 1) ^ 2 := by positivity
            linarith
          exact h2.trans h1
      exact hbern r
    have h1 : r * (p ^ f - 1) ≤ n * (p ^ f - 1) := by omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  let eCol : Fin n ≃ cols := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hcols_card])).symm
  let H : (Fin n → GaloisField p f) →ₗ[GaloisField p f] (Fin r → GaloisField p f) :=
    { toFun := fun x i => ∑ j : Fin n, x j * (eCol j).val i
      map_add' := fun x y => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s x => by
        ext i; simp [mul_assoc, ← Finset.mul_sum] }
  have hH_surj : Function.Surjective H := by
    have hbasis : ∀ s : Fin r, Pi.single s (1 : GaloisField p f) ∈ cols := by
      intro s
      refine Finset.mem_filter.mpr ⟨mem_univ _, s, by simp, fun j hj => ?_⟩
      simp [ne_of_lt hj]
    intro y
    refine ⟨∑ s : Fin r, y s • Pi.single (eCol.symm ⟨Pi.single s 1, hbasis s⟩) 1, ?_⟩
    rw [map_sum]
    ext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ s : Fin r,
        H (Pi.single (eCol.symm ⟨Pi.single s 1, hbasis s⟩) 1) i =
          (Pi.single s (1 : GaloisField p f) : Fin r → GaloisField p f) i := by
      intro s
      change ∑ j : Fin n,
        (Pi.single (eCol.symm ⟨Pi.single s 1, hbasis s⟩)
          (1 : GaloisField p f) : Fin n → GaloisField p f) j * (eCol j).val i = _
      rw [Finset.sum_eq_single (eCol.symm ⟨Pi.single s 1, hbasis s⟩)]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hterm]
    simp [Pi.single_apply]
  let C : Submodule (GaloisField p f) (Fin n → GaloisField p f) := LinearMap.ker H
  have hfrC : Module.finrank (GaloisField p f) C = n - r := by
    have hs := LinearMap.finrank_range_add_finrank_ker H
    rw [LinearMap.range_eq_top.mpr hH_surj, finrank_top,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hs
    exact Nat.eq_sub_of_add_eq' hs
  let Cfin : Finset (Fin n → GaloisField p f) := univ.filter fun x => x ∈ C
  have hCcard : Cfin.card = (p ^ f) ^ (n - r) := by
    rw [card_finset_of_submodule, hfrC, hFcard]
  have hmin3 : ∀ c ∈ C, c ≠ 0 → 3 ≤ codeWordWeight c := by
    intro c hc hne
    have hHc : H c = 0 := LinearMap.mem_ker.mp hc
    have hpos : 1 ≤ codeWordWeight c := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hne)
    by_contra hlt
    have h12 : codeWordWeight c = 1 ∨ codeWordWeight c = 2 := by omega
    rcases h12 with hw1 | hw2
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hw1
      have hj₀m : j₀ ∈ univ.filter fun i => c i ≠ 0 := hj₀ ▸ mem_singleton_self j₀
      have hcj0 : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀m).right
      have hother : ∀ j : Fin n, j ≠ j₀ → c j = 0 := by
        intro j hjne
        by_contra hnz
        have : j ∈ univ.filter fun k => c k ≠ 0 := Finset.mem_filter.mpr ⟨mem_univ j, hnz⟩
        rw [hj₀, mem_singleton] at this
        exact hjne this
      rcases (Finset.mem_filter.mp (eCol j₀).property).right with ⟨k, hvk, _⟩
      have h0 := congr_fun hHc k
      change ∑ j : Fin n, c j * (eCol j).val k = 0 at h0
      rw [Finset.sum_eq_single j₀ (fun j _ h => by rw [hother j h, zero_mul])
        (fun h => absurd (mem_univ j₀) h), hvk, mul_one] at h0
      exact hcj0 h0
    · obtain ⟨j₁, j₂, hjne, hj12⟩ := Finset.card_eq_two.mp hw2
      have hj₁m : j₁ ∈ univ.filter fun i => c i ≠ 0 :=
        hj12 ▸ Finset.mem_insert_self j₁ {j₂}
      have hj₂m : j₂ ∈ univ.filter fun i => c i ≠ 0 :=
        hj12 ▸ Finset.mem_insert_of_mem (mem_singleton_self j₂)
      have hcj1 : c j₁ ≠ 0 := (Finset.mem_filter.mp hj₁m).right
      have hcj2 : c j₂ ≠ 0 := (Finset.mem_filter.mp hj₂m).right
      have hother : ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → c j = 0 := by
        intro j h1 h2
        by_contra hnz
        have : j ∈ univ.filter fun k => c k ≠ 0 := Finset.mem_filter.mpr ⟨mem_univ j, hnz⟩
        rw [hj12, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      have hrel : ∀ i : Fin r, c j₁ * (eCol j₁).val i + c j₂ * (eCol j₂).val i = 0 := by
        intro i
        have h0 := congr_fun hHc i
        change ∑ j : Fin n, c j * (eCol j).val i = 0 at h0
        have hsum2 : ∑ j : Fin n, c j * (eCol j).val i =
            ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), c j * (eCol j).val i := by
          symm
          refine Finset.sum_subset (subset_univ _) fun j _ hnot => ?_
          simp only [mem_insert, mem_singleton, not_or] at hnot
          rw [hother j hnot.left hnot.right, zero_mul]
        rw [hsum2, Finset.sum_pair hjne] at h0
        exact h0
      rcases (Finset.mem_filter.mp (eCol j₁).property).right with ⟨k₁, hvk₁, hlt₁⟩
      rcases (Finset.mem_filter.mp (eCol j₂).property).right with ⟨k₂, hvk₂, hlt₂⟩
      have hk : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
        · have := hrel k₁
          rw [hvk₁, hlt₂ k₁ hlt, mul_one, mul_zero, add_zero] at this
          exact absurd this hcj1
        · exact heqk
        · have := hrel k₂
          rw [hvk₂, hlt₁ k₂ hgt, mul_one, mul_zero, zero_add] at this
          exact absurd this hcj2
      subst hk
      have hcsum : c j₁ + c j₂ = 0 := by
        have := hrel k₁
        simpa [hvk₁, hvk₂] using this
      have hcol_eq : eCol j₁ = eCol j₂ := by
        ext i
        have hi := hrel i
        have hc2 : c j₂ = -c j₁ := eq_neg_of_add_eq_zero_right hcsum
        rw [hc2, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hi
        exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hcj1)
      exact hjne (eCol.injective hcol_eq)
  have hperfF : IsPerfectCode 1 Cfin := by
    apply isPerfectCode_of_minDist_of_card
    · intro c₁ hc₁ c₂ hc₂ hne
      rw [codeWordDist_sub]
      exact hmin3 (c₁ - c₂) (C.sub_mem (Finset.mem_filter.mp hc₁).right
        (Finset.mem_filter.mp hc₂).right) (sub_ne_zero.mpr hne)
    · rw [hCcard, hFcard]
      have hvol : ∑ j ∈ range 2, n.choose j * (p ^ f - 1) ^ j = p ^ (f * r) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
        have hpos : 1 ≤ p ^ (f * r) := Nat.one_le_pow _ _ hp.pos
        omega
      rw [hvol, pow_mul, ← pow_add, Nat.sub_add_cancel hr_le_n]
  have eqv : GaloisField p f ≃ α := Fintype.equivOfCardEq (by rw [hFcard, hq])
  obtain ⟨hcard', hperf'⟩ := isPerfectCode_equiv_alphabet eqv hperfF
  exact ⟨_, hcard'.trans hCcard, hperf'⟩

private lemma card_eq_one_of_le_of_isPerfectCode {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} (hq : 2 ≤ Fintype.card α) (hne : n ≤ e) {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) : C.card = 1 := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  obtain ⟨c₀, ⟨hc₀C, _⟩, huniq⟩ := hC (fun _ => a₀)
  rw [Finset.card_eq_one]
  refine ⟨c₀, ?_⟩
  ext c
  simp only [mem_singleton]
  exact ⟨fun hc => huniq c ⟨hc, (codeWordDist_le_length _ _).trans hne⟩, fun h => h ▸ hc₀C⟩

private lemma two_le_card_of_lt_of_isPerfectCode {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} (hq : 2 ≤ Fintype.card α) (hlt : e < n) {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) : 2 ≤ C.card := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  obtain ⟨c₀, ⟨hc₀C, _⟩, _⟩ := hC (fun _ => a₀)
  have hex_diff : ∀ i : Fin n, ∃ b : α, b ≠ c₀ i := by
    intro i
    have hcard_er : (univ.erase (c₀ i)).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (univ.erase (c₀ i)).card)
    exact ⟨b, (Finset.mem_erase.mp hb).left⟩
  choose diff hdiff using hex_diff
  let z : Fin n → α := fun i => if i.val < e + 1 then diff i else c₀ i
  have hdz : codeWordDist z c₀ = e + 1 := by
    unfold codeWordDist
    have hfilt : (univ.filter fun i : Fin n => z i ≠ c₀ i) =
        univ.filter fun i : Fin n => i.val < e + 1 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, z]
      by_cases hi : i.val < e + 1 <;> simp [hi, hdiff i]
    rw [hfilt]
    have hbij : (univ.filter fun i : Fin n => i.val < e + 1).card = (range (e + 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).right
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        have hke := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, hke⟩, rfl⟩
    rw [hbij, Finset.card_range]
  obtain ⟨c₁, ⟨hc₁C, hdz1⟩, _⟩ := hC z
  have hne : c₁ ≠ c₀ := by intro h; rw [h, hdz] at hdz1; omega
  have hsub : ({c₀, c₁} : Finset (Fin n → α)) ⊆ C := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({c₀, c₁} : Finset (Fin n → α)).card := (Finset.card_pair hne.symm).symm
    _ ≤ C.card := Finset.card_le_card hsub

private lemma sphereVol_eq_prime_pow_of_isPerfectCode {α : Type u} [Fintype α] [DecidableEq α]
    {p f n e : ℕ} (hp : Nat.Prime p) (hq : Fintype.card α = p ^ f)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    ∃ s : ℕ, s ≤ n * f ∧ sphereVol (p ^ f) n e = p ^ s ∧ C.card = p ^ (n * f - s) := by
  have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
  rw [hq, ← pow_mul, mul_comm f n] at hpack
  change C.card * sphereVol (p ^ f) n e = p ^ (n * f) at hpack
  have hdvd : sphereVol (p ^ f) n e ∣ p ^ (n * f) :=
    ⟨C.card, by rw [mul_comm (sphereVol (p ^ f) n e)]; exact hpack.symm⟩
  obtain ⟨s, hs_le, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  refine ⟨s, hs_le, hs_eq, ?_⟩
  have hpos : 0 < p ^ s := Nat.pow_pos hp.pos
  have hmul : C.card * p ^ s = p ^ (n * f - s) * p ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs_le, ← hs_eq, hpack]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma primePow_e_eq_one_classification {α : Type u} [Fintype α] [DecidableEq α]
    {p f n : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hn : 2 ≤ n) {C : Finset (Fin n → α)} (hC : IsPerfectCode 1 C) :
    ∃ r : ℕ, 2 ≤ r ∧ n = (p ^ (f * r) - 1) / (p ^ f - 1) ∧ C.card = (p ^ f) ^ (n - r) := by
  have hq2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  obtain ⟨s, hs_le, hvol, hcard⟩ := sphereVol_eq_prime_pow_of_isPerfectCode hp hq hC
  have hvol1 : sphereVol (p ^ f) n 1 = 1 + n * (p ^ f - 1) := by
    unfold sphereVol
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hvol1] at hvol
  set r := s / f
  set t := s % f
  have hst : s = f * r + t := (Nat.div_add_mod s f).symm
  have ht_lt : t < f := Nat.mod_lt s (by omega)
  have hmod_fr : p ^ (f * r) % (p ^ f - 1) = 1 % (p ^ f - 1) := by
    rw [pow_mul]
    have hq_mod : p ^ f % (p ^ f - 1) = 1 % (p ^ f - 1) := by
      have h1 : p ^ f = 1 + 1 * (p ^ f - 1) := by omega
      conv_lhs => arg 1; rw [h1]
      exact Nat.add_mul_mod_self_right 1 1 (p ^ f - 1)
    induction r with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq_mod, ← Nat.mul_mod, one_mul]
  have hps_mod : p ^ s % (p ^ f - 1) = 1 % (p ^ f - 1) := by
    rw [← hvol, Nat.add_mul_mod_self_right]
  have hpt_mod : p ^ t % (p ^ f - 1) = 1 % (p ^ f - 1) := by
    rw [hst, pow_add, Nat.mul_mod, hmod_fr, ← Nat.mul_mod, one_mul] at hps_mod
    exact hps_mod
  have hpt_lt : p ^ t < p ^ f := Nat.pow_lt_pow_right hp.one_lt ht_lt
  have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
  have ht0 : t = 0 := by
    by_contra htne
    have hq_ge3 : 3 ≤ p ^ f := by
      have hf2 : 2 ≤ f := by omega
      calc 3 ≤ 2 ^ 2 := by decide
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf2
    have h1lt : 1 < p ^ f - 1 := by omega
    have hpt_ge2 : 2 ≤ p ^ t := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
    by_cases hpt_eq : p ^ t = p ^ f - 1
    · rw [hpt_eq, Nat.mod_self, Nat.mod_eq_of_lt h1lt] at hpt_mod
      omega
    · have hpt_lt' : p ^ t < p ^ f - 1 := by omega
      rw [Nat.mod_eq_of_lt hpt_lt', Nat.mod_eq_of_lt h1lt] at hpt_mod
      omega
  have hs_eq : s = f * r := by omega
  rw [hs_eq] at hvol hs_le hcard
  have hn_eq : n = (p ^ (f * r) - 1) / (p ^ f - 1) := by
    have hpos : 0 < p ^ f - 1 := by omega
    have hmul : n * (p ^ f - 1) = p ^ (f * r) - 1 := by omega
    calc n = (n * (p ^ f - 1)) / (p ^ f - 1) := (Nat.mul_div_cancel n hpos).symm
      _ = (p ^ (f * r) - 1) / (p ^ f - 1) := by rw [hmul]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr01 : r = 0 ∨ r = 1 := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (by omega)
    rcases hr01 with hr0 | hr1
    · rw [hr0, mul_zero, pow_zero] at hvol
      have : 2 ≤ 1 + n * (p ^ f - 1) := by
        have : 1 ≤ n * (p ^ f - 1) := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    · rw [hr1, mul_one] at hvol
      have : 1 + 2 * (p ^ f - 1) ≤ 1 + n * (p ^ f - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) 1
      omega
  refine ⟨r, hr2, hn_eq, ?_⟩
  have hrn : r ≤ n := by
    have hmul : r * f ≤ n * f := by rw [mul_comm]; exact hs_le
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  rw [hcard, ← pow_mul, mul_comm f (n - r), Nat.sub_mul, mul_comm r f]

/-! ### Piece D3: 3-term Krawtchouk recurrence, Vieta sum & variance, and `p`-adic valuations -/

private lemma krawtchoukPoly_three_term_zero (q m : ℕ) :
    krawtchoukPoly q m 1 =
      Polynomial.C ((m : ℚ) * ((q : ℚ) - 1)) - Polynomial.C (q : ℚ) * Polynomial.X := by
  unfold krawtchoukPoly
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.sub_zero, one_mul, pow_one, Nat.sub_self, chooseRatPoly_zero,
    chooseRatPoly_succ, Nat.cast_zero, map_zero, sub_zero, zero_add, inv_one, map_one,
    mul_one, one_mul, map_neg]
  rw [map_mul, map_sub, map_one]
  ring

private noncomputable def kTerm (q m k r : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ r * ((q : ℚ) - 1) ^ (k - r)) *
    chooseRatPoly Polynomial.X r *
    chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r)

private lemma krawtchoukPoly_eq_sum_kTerm (q m k : ℕ) :
    krawtchoukPoly q m k = ∑ r ∈ range (k + 1), kTerm q m k r := rfl

private lemma chooseRatPoly_mul_succ (P : Polynomial ℚ) (r : ℕ) :
    Polynomial.C ((r + 1 : ℚ)) * chooseRatPoly P (r + 1) =
      chooseRatPoly P r * (P - Polynomial.C (r : ℚ)) := by
  rw [chooseRatPoly_succ, ← mul_assoc, ← mul_assoc, ← map_mul]
  have hne : (r + 1 : ℚ) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, map_one, one_mul]

private lemma krawtchoukPoly_three_term (q m j : ℕ) :
    Polynomial.C ((j + 2 : ℚ)) * krawtchoukPoly q m (j + 2) =
      (Polynomial.C (((m : ℚ) - (j + 1 : ℚ)) * ((q : ℚ) - 1) + (j + 1 : ℚ)) -
        Polynomial.C (q : ℚ) * Polynomial.X) * krawtchoukPoly q m (j + 1) -
      Polynomial.C (((q : ℚ) - 1) * ((m : ℚ) - (j : ℚ))) * krawtchoukPoly q m j := by
  let k := j + 1
  have hterm_id : ∀ r ∈ range (k + 1),
      (Polynomial.C (((m : ℚ) - (k : ℚ)) * ((q : ℚ) - 1) + (k : ℚ)) -
        Polynomial.C (q : ℚ) * Polynomial.X) * kTerm q m k r =
      Polynomial.C ((k + 1 - r : ℕ) : ℚ) * kTerm q m (k + 1) r +
      Polynomial.C ((r + 1 : ℕ) : ℚ) * kTerm q m (k + 1) (r + 1) +
      (if r < k then
        Polynomial.C ((q : ℚ) - 1) *
          (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (r : ℚ))) *
          kTerm q m j r
      else 0) +
      (if 1 ≤ r then
        Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C ((r - 1 : ℕ) : ℚ)) *
          kTerm q m j (r - 1)
      else 0) := by
    intro r hr
    have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hlin :
        Polynomial.C (((m : ℚ) - (k : ℚ)) * ((q : ℚ) - 1) + (k : ℚ)) -
          Polynomial.C (q : ℚ) * Polynomial.X =
        Polynomial.C ((q : ℚ) - 1) *
            ((Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((k - r : ℕ) : ℚ)) -
          (Polynomial.X - Polynomial.C (r : ℚ)) +
          Polynomial.C ((k - r : ℕ) : ℚ) -
          Polynomial.C (((q : ℚ) - 1) * (r : ℚ)) := by
      have hsub : ((k - r : ℕ) : ℚ) = (k : ℚ) - (r : ℚ) := Nat.cast_sub hrk
      rw [hsub]
      simp only [map_mul, map_sub, map_add, map_one]
      ring
    have hT1 : Polynomial.C ((q : ℚ) - 1) *
        ((Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((k - r : ℕ) : ℚ)) *
        kTerm q m k r =
        Polynomial.C ((k + 1 - r : ℕ) : ℚ) * kTerm q m (k + 1) r := by
      unfold kTerm
      have hsub1 : k + 1 - r = (k - r) + 1 := by omega
      rw [hsub1, pow_succ]
      have hch := chooseRatPoly_mul_succ (Polynomial.C (m : ℚ) - Polynomial.X) (k - r)
      calc
        Polynomial.C ((q : ℚ) - 1) *
            ((Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((k - r : ℕ) : ℚ)) *
            (Polynomial.C ((-1 : ℚ) ^ r * ((q : ℚ) - 1) ^ (k - r)) *
              chooseRatPoly Polynomial.X r *
              chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r))
            = Polynomial.C ((-1 : ℚ) ^ r * (((q : ℚ) - 1) ^ (k - r) * ((q : ℚ) - 1))) *
              chooseRatPoly Polynomial.X r *
              (chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r) *
                ((Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((k - r : ℕ) : ℚ))) := by
              simp only [map_mul]; ring
        _ = Polynomial.C ((-1 : ℚ) ^ r * (((q : ℚ) - 1) ^ (k - r) * ((q : ℚ) - 1))) *
              chooseRatPoly Polynomial.X r *
              (Polynomial.C (((k - r : ℕ) : ℚ) + 1) *
                chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r + 1)) := by
              rw [← hch]
        _ = Polynomial.C ((k - r + 1 : ℕ) : ℚ) *
              (Polynomial.C ((-1 : ℚ) ^ r * (((q : ℚ) - 1) ^ (k - r) * ((q : ℚ) - 1))) *
                chooseRatPoly Polynomial.X r *
                chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r + 1)) := by
              push_cast; ring
    have hT2 : -(Polynomial.X - Polynomial.C (r : ℚ)) * kTerm q m k r =
        Polynomial.C ((r + 1 : ℕ) : ℚ) * kTerm q m (k + 1) (r + 1) := by
      unfold kTerm
      have hsub1 : k + 1 - (r + 1) = k - r := by omega
      rw [hsub1, pow_succ]
      have hch := chooseRatPoly_mul_succ Polynomial.X r
      calc
        -(Polynomial.X - Polynomial.C (r : ℚ)) *
            (Polynomial.C ((-1 : ℚ) ^ r * ((q : ℚ) - 1) ^ (k - r)) *
              chooseRatPoly Polynomial.X r *
              chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r))
            = Polynomial.C ((-1 : ℚ) ^ r * (-1) * ((q : ℚ) - 1) ^ (k - r)) *
              (chooseRatPoly Polynomial.X r * (Polynomial.X - Polynomial.C (r : ℚ))) *
              chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r) := by
              simp only [map_mul, map_neg, map_one]; ring
        _ = Polynomial.C ((-1 : ℚ) ^ r * (-1) * ((q : ℚ) - 1) ^ (k - r)) *
              (Polynomial.C ((r : ℚ) + 1) * chooseRatPoly Polynomial.X (r + 1)) *
              chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r) := by
              rw [← hch]
        _ = Polynomial.C ((r + 1 : ℕ) : ℚ) *
              (Polynomial.C ((-1 : ℚ) ^ r * (-1) * ((q : ℚ) - 1) ^ (k - r)) *
                chooseRatPoly Polynomial.X (r + 1) *
                chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (k - r)) := by
              push_cast; ring
    have hT3 : Polynomial.C ((k - r : ℕ) : ℚ) * kTerm q m k r =
        if r < k then
          Polynomial.C ((q : ℚ) - 1) *
            (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (r : ℚ))) *
            kTerm q m j r
        else 0 := by
      by_cases hlt : r < k
      · simp only [hlt, ite_true]
        unfold kTerm
        have hsub1 : k - r = (j - r) + 1 := by omega
        rw [hsub1, pow_succ]
        have hch := chooseRatPoly_mul_succ (Polynomial.C (m : ℚ) - Polynomial.X) (j - r)
        have hmid : (Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((j - r : ℕ) : ℚ) =
            Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (r : ℚ)) := by
          have hjr : ((j - r : ℕ) : ℚ) = (j : ℚ) - (r : ℚ) := Nat.cast_sub (by omega)
          rw [hjr]
          simp only [k, Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one]
          ring
        calc
          Polynomial.C ((j - r + 1 : ℕ) : ℚ) *
              (Polynomial.C ((-1 : ℚ) ^ r * (((q : ℚ) - 1) ^ (j - r) * ((q : ℚ) - 1))) *
                chooseRatPoly Polynomial.X r *
                chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r + 1))
              = Polynomial.C ((q : ℚ) - 1) *
                (Polynomial.C ((-1 : ℚ) ^ r * ((q : ℚ) - 1) ^ (j - r)) *
                  chooseRatPoly Polynomial.X r *
                  (Polynomial.C (((j - r : ℕ) : ℚ) + 1) *
                    chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r + 1))) := by
                push_cast; simp only [map_mul]; ring
          _ = Polynomial.C ((q : ℚ) - 1) *
                (Polynomial.C ((-1 : ℚ) ^ r * ((q : ℚ) - 1) ^ (j - r)) *
                  chooseRatPoly Polynomial.X r *
                  (chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r) *
                    ((Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((j - r : ℕ) : ℚ)))) := by
                rw [hch]
          _ = Polynomial.C ((q : ℚ) - 1) *
                (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (r : ℚ))) *
                (Polynomial.C ((-1 : ℚ) ^ r * ((q : ℚ) - 1) ^ (j - r)) *
                  chooseRatPoly Polynomial.X r *
                  chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r)) := by
                rw [hmid]; ring
      · have heq : r = k := by omega
        simp [heq]
    have hT4 : -Polynomial.C (((q : ℚ) - 1) * (r : ℚ)) * kTerm q m k r =
        if 1 ≤ r then
          Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C ((r - 1 : ℕ) : ℚ)) *
            kTerm q m j (r - 1)
        else 0 := by
      by_cases h1 : 1 ≤ r
      · simp only [h1, ite_true]
        unfold kTerm
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hsub1 : k - (r' + 1) = j - r' := by omega
        have hsub2 : r' + 1 - 1 = r' := by omega
        rw [hsub1, hsub2, pow_succ]
        have hch := chooseRatPoly_mul_succ Polynomial.X r'
        calc
          -Polynomial.C (((q : ℚ) - 1) * ((r' + 1 : ℕ) : ℚ)) *
              (Polynomial.C ((-1 : ℚ) ^ r' * (-1) * ((q : ℚ) - 1) ^ (j - r')) *
                chooseRatPoly Polynomial.X (r' + 1) *
                chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r'))
              = Polynomial.C ((q : ℚ) - 1) *
                (Polynomial.C ((-1 : ℚ) ^ r' * ((q : ℚ) - 1) ^ (j - r')) *
                  (Polynomial.C ((r' : ℚ) + 1) * chooseRatPoly Polynomial.X (r' + 1)) *
                  chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r')) := by
                push_cast; simp only [map_mul, map_neg, map_one]; ring
          _ = Polynomial.C ((q : ℚ) - 1) *
                (Polynomial.C ((-1 : ℚ) ^ r' * ((q : ℚ) - 1) ^ (j - r')) *
                  (chooseRatPoly Polynomial.X r' * (Polynomial.X - Polynomial.C (r' : ℚ))) *
                  chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r')) := by
                rw [hch]
          _ = Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C (r' : ℚ)) *
                (Polynomial.C ((-1 : ℚ) ^ r' * ((q : ℚ) - 1) ^ (j - r')) *
                  chooseRatPoly Polynomial.X r' *
                  chooseRatPoly (Polynomial.C (m : ℚ) - Polynomial.X) (j - r')) := by ring
      · have hr0 : r = 0 := by omega
        simp [hr0]
    rw [hlin]
    calc
      (Polynomial.C ((q : ℚ) - 1) *
            ((Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((k - r : ℕ) : ℚ)) -
          (Polynomial.X - Polynomial.C (r : ℚ)) + Polynomial.C ((k - r : ℕ) : ℚ) -
          Polynomial.C (((q : ℚ) - 1) * (r : ℚ))) * kTerm q m k r
          = Polynomial.C ((q : ℚ) - 1) *
              ((Polynomial.C (m : ℚ) - Polynomial.X) - Polynomial.C ((k - r : ℕ) : ℚ)) *
              kTerm q m k r +
            (-(Polynomial.X - Polynomial.C (r : ℚ)) * kTerm q m k r) +
            Polynomial.C ((k - r : ℕ) : ℚ) * kTerm q m k r +
            (-Polynomial.C (((q : ℚ) - 1) * (r : ℚ)) * kTerm q m k r) := by ring
      _ = _ := by rw [hT1, hT2, hT3, hT4]
  have hsum :
      (Polynomial.C (((m : ℚ) - (k : ℚ)) * ((q : ℚ) - 1) + (k : ℚ)) -
        Polynomial.C (q : ℚ) * Polynomial.X) * krawtchoukPoly q m k =
      Polynomial.C ((k + 1 : ℚ)) * krawtchoukPoly q m (k + 1) +
      Polynomial.C (((q : ℚ) - 1) * ((m : ℚ) - (j : ℚ))) * krawtchoukPoly q m j := by
    rw [krawtchoukPoly_eq_sum_kTerm q m k, Finset.mul_sum, Finset.sum_congr rfl hterm_id]
    simp_rw [Finset.sum_add_distrib]
    have hA :
        (∑ r ∈ range (k + 1), Polynomial.C ((k + 1 - r : ℕ) : ℚ) * kTerm q m (k + 1) r) +
        (∑ r ∈ range (k + 1), Polynomial.C ((r + 1 : ℕ) : ℚ) * kTerm q m (k + 1) (r + 1)) =
        Polynomial.C ((k + 1 : ℚ)) * krawtchoukPoly q m (k + 1) := by
      rw [krawtchoukPoly_eq_sum_kTerm, Finset.mul_sum]
      have h1 : ∑ r ∈ range (k + 2), Polynomial.C ((k + 1 - r : ℕ) : ℚ) * kTerm q m (k + 1) r =
          ∑ r ∈ range (k + 1), Polynomial.C ((k + 1 - r : ℕ) : ℚ) * kTerm q m (k + 1) r := by
        rw [Finset.sum_range_succ]; simp
      have h2 : ∑ r ∈ range (k + 2), Polynomial.C (r : ℚ) * kTerm q m (k + 1) r =
          ∑ r ∈ range (k + 1), Polynomial.C ((r + 1 : ℕ) : ℚ) * kTerm q m (k + 1) (r + 1) := by
        rw [Finset.sum_range_succ']; simp
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      rw [← add_mul, ← map_add, Nat.cast_sub hrle]
      congr 2; push_cast; ring
    have hB :
        (∑ r ∈ range (k + 1),
          if r < k then
            Polynomial.C ((q : ℚ) - 1) *
              (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (r : ℚ))) *
              kTerm q m j r
          else 0) +
        (∑ r ∈ range (k + 1),
          if 1 ≤ r then
            Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C ((r - 1 : ℕ) : ℚ)) *
              kTerm q m j (r - 1)
          else 0) =
        Polynomial.C (((q : ℚ) - 1) * ((m : ℚ) - (j : ℚ))) * krawtchoukPoly q m j := by
      have h3 : (∑ r ∈ range (k + 1),
          if r < k then
            Polynomial.C ((q : ℚ) - 1) *
              (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (r : ℚ))) *
              kTerm q m j r
          else 0) =
          ∑ r ∈ range (j + 1),
            Polynomial.C ((q : ℚ) - 1) *
              (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (r : ℚ))) *
              kTerm q m j r := by
        rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ite_false, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : r < k := Finset.mem_range.mp hr
        simp only [hlt, ite_true]
      have h4 : (∑ r ∈ range (k + 1),
          if 1 ≤ r then
            Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C ((r - 1 : ℕ) : ℚ)) *
              kTerm q m j (r - 1)
          else 0) =
          ∑ r ∈ range (j + 1),
            Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C (r : ℚ)) *
              kTerm q m j r := by
        rw [Finset.sum_range_succ']
        have h0 : ¬ (1 : ℕ) ≤ 0 := by omega
        simp only [h0, ite_false, add_zero, Nat.succ_le_succ_iff, Nat.zero_le, ite_true,
          Nat.add_sub_cancel]
        rfl
      rw [h3, h4, ← Finset.sum_add_distrib, krawtchoukPoly_eq_sum_kTerm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmk : (m : ℚ) - (k : ℚ) + 1 = (m : ℚ) - (j : ℚ) := by
        simp only [k, Nat.cast_add, Nat.cast_one]; ring
      rw [hmk, map_mul]
      ring
    calc
      (∑ x ∈ range (k + 1), Polynomial.C ((k + 1 - x : ℕ) : ℚ) * kTerm q m (k + 1) x) +
          (∑ x ∈ range (k + 1), Polynomial.C ((x + 1 : ℕ) : ℚ) * kTerm q m (k + 1) (x + 1)) +
          (∑ x ∈ range (k + 1),
            if x < k then
              Polynomial.C ((q : ℚ) - 1) *
                (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (x : ℚ))) *
                kTerm q m j x
            else 0) +
          (∑ x ∈ range (k + 1),
            if 1 ≤ x then
              Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C ((x - 1 : ℕ) : ℚ)) *
                kTerm q m j (x - 1)
            else 0)
          = ((∑ x ∈ range (k + 1), Polynomial.C ((k + 1 - x : ℕ) : ℚ) * kTerm q m (k + 1) x) +
              (∑ x ∈ range (k + 1), Polynomial.C ((x + 1 : ℕ) : ℚ) * kTerm q m (k + 1) (x + 1))) +
            ((∑ x ∈ range (k + 1),
              if x < k then
                Polynomial.C ((q : ℚ) - 1) *
                  (Polynomial.C ((m : ℚ) - (k : ℚ) + 1) - (Polynomial.X - Polynomial.C (x : ℚ))) *
                  kTerm q m j x
              else 0) +
            (∑ x ∈ range (k + 1),
              if 1 ≤ x then
                Polynomial.C ((q : ℚ) - 1) * (Polynomial.X - Polynomial.C ((x - 1 : ℕ) : ℚ)) *
                  kTerm q m j (x - 1)
              else 0)) := by ring
      _ = Polynomial.C ((k + 1 : ℚ)) * krawtchoukPoly q m (k + 1) +
          Polynomial.C (((q : ℚ) - 1) * ((m : ℚ) - (j : ℚ))) * krawtchoukPoly q m j := by
          rw [hA, hB]
  have hk2 : ((k : ℚ) + 1) = ((j : ℚ) + 2) := by simp only [k, Nat.cast_add, Nat.cast_one]; ring
  have hk1 : (k : ℚ) = (j : ℚ) + 1 := by simp only [k, Nat.cast_add, Nat.cast_one]
  rw [hk2, hk1] at hsum
  exact eq_sub_of_add_eq hsum.symm

private noncomputable def monicKraw (q m j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ j * (j.factorial : ℚ) * ((q : ℚ) ^ j)⁻¹) * krawtchoukPoly q m j

private def muK (q m k : ℕ) : ℚ :=
  (((m : ℚ) - (k : ℚ)) * ((q : ℚ) - 1) + (k : ℚ)) / (q : ℚ)

private def betaK (q m k : ℕ) : ℚ :=
  (k : ℚ) * ((m : ℚ) - (k : ℚ) + 1) * ((q : ℚ) - 1) / ((q : ℚ) ^ 2)

private lemma monicKraw_zero (q m : ℕ) : monicKraw q m 0 = 1 := by
  simp [monicKraw, krawtchoukPoly_zero]

private lemma monicKraw_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    monicKraw q m 1 = Polynomial.X - Polynomial.C (muK q m 0) := by
  unfold monicKraw muK
  rw [krawtchoukPoly_three_term_zero]
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Nat.cast_zero, sub_zero, add_zero,
    div_eq_mul_inv]
  rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
  have h1 : (-1 : ℚ) * (q : ℚ)⁻¹ * ((m : ℚ) * ((q : ℚ) - 1)) =
      -(((m : ℚ) * ((q : ℚ) - 1)) * (q : ℚ)⁻¹) := by ring
  have h2 : (-1 : ℚ) * (q : ℚ)⁻¹ * (q : ℚ) = -1 := by field_simp [hq0]
  rw [h1, h2, map_neg, map_neg, map_one]
  ring

private lemma monicKraw_three_term {q : ℕ} (hq : 1 ≤ q) (m j : ℕ) :
    monicKraw q m (j + 2) =
      (Polynomial.X - Polynomial.C (muK q m (j + 1))) * monicKraw q m (j + 1) -
      Polynomial.C (betaK q m (j + 1)) * monicKraw q m j := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hrec := krawtchoukPoly_three_term q m j
  unfold monicKraw muK betaK
  have hfac2 : ((j + 2).factorial : ℚ) = ((j + 2 : ℚ)) * ((j + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac1 : ((j + 1).factorial : ℚ) = ((j + 1 : ℚ)) * (j.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hL :
      Polynomial.C ((-1 : ℚ) ^ (j + 2) * ((j + 2).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹) *
        krawtchoukPoly q m (j + 2) =
      Polynomial.C ((-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹) *
        (Polynomial.C ((j + 2 : ℚ)) * krawtchoukPoly q m (j + 2)) := by
    rw [← mul_assoc, ← map_mul, hfac2]; congr 2; ring
  rw [hL, hrec, mul_sub]
  congr 1
  · rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
    conv_rhs => rw [sub_mul, ← map_mul]
    have h1 : (-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹ *
        (((m : ℚ) - (j + 1 : ℚ)) * ((q : ℚ) - 1) + (j + 1 : ℚ)) =
        -((((m : ℚ) - ((j + 1 : ℕ) : ℚ)) * ((q : ℚ) - 1) + ((j + 1 : ℕ) : ℚ)) / (q : ℚ) *
          ((-1 : ℚ) ^ (j + 1) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 1))⁻¹)) := by
      rw [pow_succ (-1 : ℚ) (j + 1), pow_succ (q : ℚ) (j + 1), mul_inv]
      push_cast; field_simp [hq0]
    have h2 : (-1 : ℚ) ^ (j + 2) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 2))⁻¹ * (q : ℚ) =
        -((-1 : ℚ) ^ (j + 1) * ((j + 1).factorial : ℚ) * ((q : ℚ) ^ (j + 1))⁻¹) := by
      rw [pow_succ (-1 : ℚ) (j + 1), pow_succ (q : ℚ) (j + 1), mul_inv]
      field_simp [hq0]
    rw [h1, h2, map_neg, map_neg]
    ring
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [hfac1, pow_succ (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j,
      pow_succ (q : ℚ) (j + 1), pow_succ (q : ℚ) j, mul_inv, mul_inv]
    push_cast; field_simp [hq0]; ring

private lemma monicKraw_natDegree_and_coeff {q : ℕ} (hq : 1 ≤ q) (m j : ℕ) :
    (monicKraw q m j).natDegree = j ∧ (monicKraw q m j).coeff j = 1 := by
  unfold monicKraw
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hfac : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc_ne : (-1 : ℚ) ^ j * (j.factorial : ℚ) * ((q : ℚ) ^ j)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num)) hfac)
      (inv_ne_zero (pow_ne_zero j hq0))
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul hc_ne, krawtchoukPoly_natDegree hq m j]
  · rw [Polynomial.coeff_C_mul, krawtchoukPoly_coeff_top]
    calc
      (-1 : ℚ) ^ j * (j.factorial : ℚ) * ((q : ℚ) ^ j)⁻¹ * ((-(q : ℚ)) ^ j * (j.factorial : ℚ)⁻¹)
          = ((-1 : ℚ) * -(q : ℚ)) ^ j * ((q : ℚ) ^ j)⁻¹ *
              ((j.factorial : ℚ) * (j.factorial : ℚ)⁻¹) := by
            rw [mul_pow]; ring
      _ = 1 := by
            rw [neg_mul_neg, one_mul, mul_inv_cancel₀ (pow_ne_zero j hq0),
              mul_inv_cancel₀ hfac, mul_one]

private lemma monicKraw_vieta_trace {q : ℕ} (hq : 1 ≤ q) (m j : ℕ) :
    (j = 0 ∨ -(monicKraw q m j).coeff (j - 1) = ∑ k ∈ range j, muK q m k) ∧
    (j ≤ 1 ∨
      (-(monicKraw q m j).coeff (j - 1)) ^ 2 - 2 * (monicKraw q m j).coeff (j - 2) =
        ∑ k ∈ range j, muK q m k ^ 2 + 2 * ∑ k ∈ range j, betaK q m k) := by
  induction j with
  | zero => exact ⟨Or.inl rfl, Or.inl (by omega)⟩
  | succ j ih =>
    cases j with
    | zero =>
      refine ⟨Or.inr ?_, Or.inl (by omega)⟩
      rw [monicKraw_one hq m, Finset.sum_range_one]
      simp
    | succ j =>
      have hrec := monicKraw_three_term hq m j
      have hdeg1 := monicKraw_natDegree_and_coeff hq m (j + 1)
      have hdeg0 := monicKraw_natDegree_and_coeff hq m j
      have hc1_eq : (monicKraw q m (j + 2)).coeff (j + 1) =
          (monicKraw q m (j + 1)).coeff j - muK q m (j + 1) := by
        rw [hrec, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hdeg1.right,
          mul_one]
        have hlt : (monicKraw q m j).natDegree < j + 1 := by rw [hdeg0.left]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
      have hih1 : -(monicKraw q m (j + 1)).coeff j = ∑ k ∈ range (j + 1), muK q m k := by
        rcases ih.left with h0 | h1
        · omega
        · simpa using h1
      have hs1 : -(monicKraw q m (j + 2)).coeff (j + 1) = ∑ k ∈ range (j + 2), muK q m k := by
        rw [hc1_eq, Finset.sum_range_succ, ← hih1]; ring
      refine ⟨Or.inr hs1, Or.inr ?_⟩
      have hc2_eq : (monicKraw q m (j + 2)).coeff j =
          (if j = 0 then 0 else (monicKraw q m (j + 1)).coeff (j - 1)) -
            muK q m (j + 1) * (monicKraw q m (j + 1)).coeff j -
            betaK q m (j + 1) := by
        rw [hrec, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hdeg0.right, mul_one]
        cases j with
        | zero => simp
        | succ k => simp [Polynomial.coeff_X_mul]
      cases j with
      | zero =>
        simp only [Nat.add_sub_cancel, ite_true] at hc2_eq ⊢
        rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
          Finset.sum_range_one]
        have hb0 : betaK q m 0 = 0 := by simp [betaK]
        have h0c : (monicKraw q m 1).coeff 0 = -muK q m 0 := by
          rw [monicKraw_one hq m]; simp
        rw [hs1, Finset.sum_range_succ, Finset.sum_range_one, hc2_eq, h0c, hb0]
        ring
      | succ k =>
        have hih2 : (-(monicKraw q m (k + 2)).coeff (k + 1)) ^ 2 -
            2 * (monicKraw q m (k + 2)).coeff k =
            ∑ i ∈ range (k + 2), muK q m i ^ 2 + 2 * ∑ i ∈ range (k + 2), betaK q m i := by
          rcases ih.right with hle | h2
          · omega
          · simpa using h2
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hc2_eq
        have hsub1 : k + 1 + 2 - 1 = k + 2 := by omega
        have hsub2 : k + 1 + 2 - 2 = k + 1 := by omega
        rw [hsub1, hsub2, Finset.sum_range_succ (fun i => muK q m i ^ 2),
          Finset.sum_range_succ (fun i => betaK q m i), hc1_eq, hc2_eq]
        linarith [hih2]

private lemma sum_muK_eq {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    2 * (q : ℚ) * ((e : ℚ) + ∑ k ∈ range e, muK q m k) =
      (e : ℚ) * (2 * (((m + 1 : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1)) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hstep : 2 * (q : ℚ) * (1 + muK q m e) =
        2 * (q : ℚ) + 2 * (((m : ℚ) - (e : ℚ)) * ((q : ℚ) - 1) + (e : ℚ)) := by
      unfold muK
      field_simp [hq0]
    linarith [ih, hstep]

private lemma sum_varK_eq {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    12 * (q : ℚ) ^ 2 *
        ((e : ℚ) * (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k) -
          (∑ k ∈ range e, muK q m k) ^ 2) =
      (e : ℚ) ^ 2 * ((e : ℚ) - 1) *
        (12 * ((q : ℚ) - 1) * ((m + 1 : ℚ) - (e : ℚ)) + ((e : ℚ) + 1) * (q : ℚ) ^ 2) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hS1 : ∀ k : ℕ, (q : ℚ) * ∑ i ∈ range k, muK q m i =
      (k : ℚ) * (m : ℚ) * ((q : ℚ) - 1) - ((q : ℚ) - 2) * (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, mul_add, ihk]
      unfold muK
      push_cast
      field_simp [hq0]; ring
  have hS2 : ∀ k : ℕ, 6 * (q : ℚ) ^ 2 *
      (∑ i ∈ range k, muK q m i ^ 2 + 2 * ∑ i ∈ range k, betaK q m i) =
      6 * (k : ℚ) * (m : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 -
      6 * (m : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) - 2) * (k : ℚ) * ((k : ℚ) - 1) +
      ((q : ℚ) - 2) ^ 2 * (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) +
      6 * ((q : ℚ) - 1) * (k : ℚ) * ((k : ℚ) - 1) * (m : ℚ) -
      2 * ((q : ℚ) - 1) * (k : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 4) := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hterm : 6 * (q : ℚ) ^ 2 * (muK q m k ^ 2 + 2 * betaK q m k) =
          6 * (((m : ℚ) - (k : ℚ)) * ((q : ℚ) - 1) + (k : ℚ)) ^ 2 +
          12 * ((k : ℚ) * ((m : ℚ) - (k : ℚ) + 1) * ((q : ℚ) - 1)) := by
        unfold muK betaK
        field_simp [hq0]; ring
      have hlin : 6 * (q : ℚ) ^ 2 *
          ((∑ i ∈ range k, muK q m i ^ 2 + muK q m k ^ 2) +
            2 * (∑ i ∈ range k, betaK q m i + betaK q m k)) =
          6 * (q : ℚ) ^ 2 * (∑ i ∈ range k, muK q m i ^ 2 + 2 * ∑ i ∈ range k, betaK q m i) +
          6 * (q : ℚ) ^ 2 * (muK q m k ^ 2 + 2 * betaK q m k) := by ring
      rw [hlin, ihk, hterm]
      push_cast; ring
  have h1 := hS1 e
  have h2 := hS2 e
  have hcomb :
      12 * (q : ℚ) ^ 2 *
        ((e : ℚ) * (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k) -
          (∑ k ∈ range e, muK q m k) ^ 2) =
      2 * (e : ℚ) * (6 * (q : ℚ) ^ 2 *
        (∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k)) -
      12 * ((q : ℚ) * ∑ k ∈ range e, muK q m k) ^ 2 := by ring
  rw [hcomb, h1, h2]
  ring

private lemma prod_X_sub_C_vieta {ι : Type*} (s : Finset ι) (y : ι → ℚ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).natDegree = s.card ∧
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff s.card = 1 ∧
    (s.card = 0 ∨
      -(∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff (s.card - 1) = ∑ i ∈ s, y i) ∧
    (s.card ≤ 1 ∨
      (-(∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff (s.card - 1)) ^ 2 -
        2 * (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff (s.card - 2) =
      ∑ i ∈ s, y i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))
    have hPmon : P.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, ih.left, ih.right.left]
    have hlin : (Polynomial.X - Polynomial.C (y a)).Monic := Polynomial.monic_X_sub_C (y a)
    have hdeg : ((Polynomial.X - Polynomial.C (y a)) * P).natDegree = s.card + 1 := by
      rw [Polynomial.natDegree_mul hlin.ne_zero hPmon.ne_zero, Polynomial.natDegree_X_sub_C,
        ih.left, add_comm]
    have htop : ((Polynomial.X - Polynomial.C (y a)) * P).coeff (s.card + 1) = 1 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        ih.right.left, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [ih.left]; omega),
        mul_zero, sub_zero]
    have hc1 : ((Polynomial.X - Polynomial.C (y a)) * P).coeff s.card =
        (if s.card = 0 then 0 else P.coeff (s.card - 1)) - y a := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ih.right.left, mul_one]
      cases hsc : s.card with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    have hs1 : -((Polynomial.X - Polynomial.C (y a)) * P).coeff s.card =
        ∑ i ∈ insert a s, y i := by
      rw [Finset.sum_insert ha, hc1]
      cases hsc : s.card with
      | zero =>
        rw [Finset.card_eq_zero.mp hsc]; simp
      | succ k =>
        have hih1 : -P.coeff k = ∑ i ∈ s, y i := by
          rcases ih.right.right.left with h0 | h1
          · omega
          · simpa [hsc] using h1
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        linarith
    refine ⟨hdeg, htop, Or.inr (by simpa using hs1), ?_⟩
    cases hsc : s.card with
    | zero => exact Or.inl (by omega)
    | succ k =>
      right
      rw [Finset.sum_insert ha]
      have hih1 : -P.coeff k = ∑ i ∈ s, y i := by
        rcases ih.right.right.left with h0 | h1
        · omega
        · simpa [hsc] using h1
      have hc2 : ((Polynomial.X - Polynomial.C (y a)) * P).coeff k =
          (if k = 0 then 0 else P.coeff (k - 1)) - y a * P.coeff k := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases k with
        | zero => simp
        | succ m => simp [Polynomial.coeff_X_mul]
      simp only [Nat.add_sub_cancel]
      rw [← hsc]
      cases k with
      | zero =>
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hsc
        have hP1 : P = Polynomial.X - Polynomial.C (y b) := by simp [P]
        have hPb : P.coeff 0 = -y b := by rw [hP1]; simp
        have hsc1 : ({b} : Finset ι).card + 1 - 2 = 0 := by simp
        simp only [ite_true] at hc2
        rw [hs1, hsc1, hc2, Finset.sum_insert ha, Finset.sum_singleton, Finset.sum_singleton, hPb]
        ring
      | succ m =>
        have hih2 : (-P.coeff (m + 1)) ^ 2 - 2 * P.coeff m = ∑ i ∈ s, y i ^ 2 := by
          rcases ih.right.right.right with hle | h2
          · omega
          · simpa [hsc] using h2
        have hscm : s.card + 1 - 2 = m + 1 := by omega
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hc2
        rw [hs1, hscm, hc2, Finset.sum_insert ha, ← hih1, ← hih2]
        ring

private lemma lloyd_roots_vieta_and_var {q n e : ℕ} (hq : 2 ≤ q) (he : 2 ≤ e) (hen : e ≤ n)
    {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly q n e =
      Polynomial.C ((q : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    let μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
    2 * (q : ℚ) * μ = 2 * (((n : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1) ∧
    12 * (q : ℚ) ^ 2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
      (e : ℚ) * ((e : ℚ) - 1) *
        (12 * ((q : ℚ) - 1) * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1) * (q : ℚ) ^ 2) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have he0 : (e : ℚ) ≠ 0 := by positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcomp : monicKraw q m e = ∏ i : Fin e, (Polynomial.X - Polynomial.C ((x i : ℚ) - 1)) := by
    have h1 := congr_arg (fun P : Polynomial ℚ => P.comp (Polynomial.X + 1)) hsplit
    rw [Polynomial.mul_comp, Polynomial.C_comp, lloydPoly_eq_krawtchouk_comp,
      Polynomial.comp_assoc, show (Polynomial.X - 1 : Polynomial ℚ).comp (Polynomial.X + 1) =
        Polynomial.X by simp, Polynomial.comp_X] at h1
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp] at h1
    have hprod : ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).comp (Polynomial.X + 1) =
        ∏ i : Fin e, (Polynomial.X - Polynomial.C ((x i : ℚ) - 1)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_one]
      ring
    rw [hprod] at h1
    unfold monicKraw
    have h2 := congr_arg (fun P : Polynomial ℚ => Polynomial.C (((q : ℚ) ^ e)⁻¹) * P) h1
    rw [← mul_assoc (Polynomial.C (((q : ℚ) ^ e)⁻¹)), ← map_mul,
      ← mul_assoc (Polynomial.C (((q : ℚ) ^ e)⁻¹)), ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero e hq0), map_one, one_mul] at h2
    rw [← h2]
    congr 2; ring
  have hv := prod_X_sub_C_vieta (univ : Finset (Fin e)) (fun i : Fin e => (x i : ℚ) - 1)
  have ht := monicKraw_vieta_trace hq1 m e
  rw [← hcomp] at hv
  simp only [Finset.card_univ, Fintype.card_fin] at hv
  have hs1_eq : ∑ i : Fin e, ((x i : ℚ) - 1) = ∑ k ∈ range e, muK q m k := by
    rcases hv.right.right.left with h0 | hv1
    · omega
    · rcases ht.left with h0 | ht1
      · omega
      · exact hv1.symm.trans ht1
  have hs2_eq : ∑ i : Fin e, ((x i : ℚ) - 1) ^ 2 =
      ∑ k ∈ range e, muK q m k ^ 2 + 2 * ∑ k ∈ range e, betaK q m k := by
    rcases hv.right.right.right with hle | hv2
    · omega
    · rcases ht.right with hle | ht2
      · omega
      · exact hv2.symm.trans ht2
  have hsum_x : ∑ i : Fin e, (x i : ℚ) = (e : ℚ) + ∑ k ∈ range e, muK q m k := by
    have : ∑ i : Fin e, ((x i : ℚ) - 1) = (∑ i : Fin e, (x i : ℚ)) - (e : ℚ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    linarith [hs1_eq]
  have hmu : 2 * (q : ℚ) * ((∑ i : Fin e, (x i : ℚ)) / (e : ℚ)) =
      2 * ((((m + 1 : ℕ) : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1) := by
    have hsm := sum_muK_eq hq1 m e
    rw [← hsum_x] at hsm
    push_cast
    field_simp [he0]
    linarith [hsm]
  refine ⟨hmu, ?_⟩
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have hvar_id : (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
      (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - 1) ^ 2 - (∑ i : Fin e, ((x i : ℚ) - 1)) ^ 2 := by
    have hshift : ∀ i : Fin e, (x i : ℚ) - μ = ((x i : ℚ) - 1) - (μ - 1) := fun i => by ring
    simp_rw [hshift]
    have hexp : ∑ i : Fin e, (((x i : ℚ) - 1) - (μ - 1)) ^ 2 =
        (∑ i : Fin e, ((x i : ℚ) - 1) ^ 2) -
          2 * (μ - 1) * (∑ i : Fin e, ((x i : ℚ) - 1)) +
          (e : ℚ) * (μ - 1) ^ 2 := by
      have h1 : ∀ i : Fin e, (((x i : ℚ) - 1) - (μ - 1)) ^ 2 =
          ((x i : ℚ) - 1) ^ 2 - 2 * (μ - 1) * ((x i : ℚ) - 1) + (μ - 1) ^ 2 := fun i => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp]
    have hmu1 : (e : ℚ) * (μ - 1) = ∑ i : Fin e, ((x i : ℚ) - 1) := by
      have hμe : (e : ℚ) * μ = ∑ i : Fin e, (x i : ℚ) := mul_div_cancel₀ _ he0
      have hsub : ∑ i : Fin e, ((x i : ℚ) - 1) = (∑ i : Fin e, (x i : ℚ)) - (e : ℚ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      linarith
    nlinarith [hmu1]
  have hsv := sum_varK_eq hq1 m e
  rw [← hs1_eq, ← hs2_eq, ← hvar_id] at hsv
  push_cast at hsv ⊢
  apply mul_left_cancel₀ he0
  linarith [hsv]

private def padicValAux (p : ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    if h : 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then
      ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero h.right.left) (by omega)) + 1
    else 0

private def primeToPartAux (p : ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    if h : 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then
      ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero h.right.left) (by omega))
    else m

private lemma padicValAux_eq (p m : ℕ) :
    padicValAux p m =
      if 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then padicValAux p (m / p) + 1 else 0 := by
  unfold padicValAux
  rw [WellFounded.fix_eq]
  split_ifs <;> rfl

private lemma primeToPartAux_eq (p m : ℕ) :
    primeToPartAux p m =
      if 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then primeToPartAux p (m / p) else m := by
  unfold primeToPartAux
  rw [WellFounded.fix_eq]
  split_ifs <;> rfl

private lemma primeToPart_mul_pow_padicVal (p m : ℕ) :
    primeToPartAux p m * p ^ padicValAux p m = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [primeToPartAux_eq, padicValAux_eq]
    split_ifs with h
    · rcases h with ⟨hp2, hm0, hdvd⟩
      have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
      rw [pow_succ, ← mul_assoc, ih (m / p) hlt, Nat.div_mul_cancel hdvd]
    · simp

private lemma not_dvd_primeToPart {p m : ℕ} (hp2 : 2 ≤ p) (hm0 : m ≠ 0) :
    ¬ p ∣ primeToPartAux p m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [primeToPartAux_eq]
    split_ifs with h
    · rcases h with ⟨_, _, hdvd⟩
      have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
      have hne0 : m / p ≠ 0 := by
        intro h0
        have := Nat.div_mul_cancel hdvd
        rw [h0, zero_mul] at this
        exact hm0 this.symm
      exact ih (m / p) hlt hne0
    · intro hdvd
      exact h ⟨hp2, hm0, hdvd⟩

private lemma primeToPart_pos {p m : ℕ} (hm0 : m ≠ 0) : 1 ≤ primeToPartAux p m := by
  have h := primeToPart_mul_pow_padicVal p m
  by_contra hlt
  have h0 : primeToPartAux p m = 0 := by omega
  rw [h0, zero_mul] at h
  exact hm0 h.symm

private lemma primeToPart_le (p m : ℕ) : primeToPartAux p m ≤ m := by
  cases hm : m with
  | zero => rw [primeToPartAux_eq]; simp
  | succ k =>
    by_cases hp : p = 0
    · subst hp; rw [primeToPartAux_eq]; simp
    · have h := primeToPart_mul_pow_padicVal p (k + 1)
      have hpow : 1 ≤ p ^ padicValAux p (k + 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp)
      calc primeToPartAux p (k + 1) = primeToPartAux p (k + 1) * 1 := (mul_one _).symm
        _ ≤ primeToPartAux p (k + 1) * p ^ padicValAux p (k + 1) := Nat.mul_le_mul_left _ hpow
        _ = k + 1 := h

private lemma primeToPart_and_padicVal_unique {p m a v : ℕ} (hp : Nat.Prime p) (hm0 : m ≠ 0)
    (hndvd : ¬ p ∣ a) (heq : a * p ^ v = m) :
    primeToPartAux p m = a ∧ padicValAux p m = v := by
  have hfac := primeToPart_mul_pow_padicVal p m
  have hnd2 := not_dvd_primeToPart hp.two_le hm0
  have hv_eq : padicValAux p m = v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcancel : primeToPartAux p m = a * p ^ (v - padicValAux p m) := by
        have hpos : 0 < p ^ padicValAux p m := Nat.pow_pos hp.pos
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [hfac, mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le, heq]
      apply hnd2
      rw [hcancel]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a
    · have hcancel : a = primeToPartAux p m * p ^ (padicValAux p m - v) := by
        have hpos : 0 < p ^ v := Nat.pow_pos hp.pos
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [heq, mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le, hfac]
      apply hndvd
      rw [hcancel]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  refine ⟨?_, hv_eq⟩
  rw [hv_eq] at hfac
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) (hfac.trans heq.symm)

private lemma padicVal_mul {p a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    primeToPartAux p (a * b) = primeToPartAux p a * primeToPartAux p b ∧
    padicValAux p (a * b) = padicValAux p a + padicValAux p b := by
  apply primeToPart_and_padicVal_unique hp (mul_ne_zero ha hb)
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact not_dvd_primeToPart hp.two_le ha h
    · exact not_dvd_primeToPart hp.two_le hb h
  · calc primeToPartAux p a * primeToPartAux p b * p ^ (padicValAux p a + padicValAux p b)
        = (primeToPartAux p a * p ^ padicValAux p a) *
            (primeToPartAux p b * p ^ padicValAux p b) := by rw [pow_add]; ring
      _ = a * b := by rw [primeToPart_mul_pow_padicVal, primeToPart_mul_pow_padicVal]

private lemma primeToPart_prod {ι : Type*} (s : Finset ι) {p : ℕ} (hp : Nat.Prime p)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    primeToPartAux p (∏ i ∈ s, f i) = ∏ i ∈ s, primeToPartAux p (f i) ∧
    padicValAux p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValAux p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact primeToPart_and_padicVal_unique hp one_ne_zero hp.not_dvd_one (by simp)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := padicVal_mul hp ha0 hs0
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact ⟨hmul.left.trans (by rw [hih.left]), hmul.right.trans (by rw [hih.right])⟩

private lemma padicVal_pow_self {p k : ℕ} (hp : Nat.Prime p) :
    primeToPartAux p (p ^ k) = 1 ∧ padicValAux p (p ^ k) = k :=
  primeToPart_and_padicVal_unique hp (pow_ne_zero k hp.ne_zero) hp.not_dvd_one (one_mul _)

private lemma pow_dvd_iff_le_padicVal {p m k : ℕ} (hp : Nat.Prime p) (hm0 : m ≠ 0) :
    p ^ k ∣ m ↔ k ≤ padicValAux p m := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h0 => hm0 (by rw [h0, mul_zero])
    have hmul := padicVal_mul hp (pow_ne_zero k hp.ne_zero) hc0
    rw [hmul.right, (padicVal_pow_self hp).right]
    omega
  · intro hle
    refine ⟨primeToPartAux p m * p ^ (padicValAux p m - k), ?_⟩
    symm
    calc p ^ k * (primeToPartAux p m * p ^ (padicValAux p m - k))
        = primeToPartAux p m * (p ^ (padicValAux p m - k) * p ^ k) := by ring
      _ = primeToPartAux p m * p ^ padicValAux p m := by
            rw [← pow_add, Nat.sub_add_cancel hle]
      _ = m := primeToPart_mul_pow_padicVal p m

private lemma padicVal_factorial_rec {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    padicValAux p m.factorial = m / p + padicValAux p (m / p).factorial := by
  induction m with
  | zero =>
    rw [Nat.factorial_zero, Nat.zero_div, Nat.factorial_zero, zero_add]
  | succ m ih =>
    rw [Nat.factorial_succ, (padicVal_mul hp (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)).right,
      ih]
    by_cases hd : p ∣ m + 1
    · obtain ⟨k, hk⟩ := hd
      have hk_pos : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      have hdiv1 : (m + 1) / p = k := by rw [hk, Nat.mul_div_right k hp.pos]
      have hdiv2 : m / p = k - 1 := by
        have hlt : m = p * (k - 1) + (p - 1) := by
          have : p * (k - 1) + p = p * k := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hk_pos]
          have := hp.pos; omega
        rw [hlt, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.two_le; omega), add_zero]
      have hvp : padicValAux p (m + 1) = padicValAux p k + 1 := by
        rw [hk, (padicVal_mul hp hp.ne_zero (by omega)).right,
          show padicValAux p p = 1 from by simpa using (padicVal_pow_self (k := 1) hp).right]
        omega
      have hfac_k : padicValAux p k.factorial =
          padicValAux p k + padicValAux p (k - 1).factorial := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ,
          show k - 1 + 1 = k by omega]
        exact (padicVal_mul hp (by omega) (Nat.factorial_ne_zero _)).right
      rw [hdiv1, hdiv2, hvp, hfac_k]
      omega
    · have hvp0 : padicValAux p (m + 1) = 0 := by rw [padicValAux_eq]; simp [hd]
      have hdiv_eq : (m + 1) / p = m / p := by
        have hmod : (m + 1) % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have hm := Nat.div_add_mod m p
        have hm1 := Nat.div_add_mod (m + 1) p
        have hlt1 := Nat.mod_lt m hp.pos
        have hlt2 := Nat.mod_lt (m + 1) hp.pos
        have hle : m / p ≤ (m + 1) / p := Nat.div_le_div_right (Nat.le_succ m)
        by_contra hne
        have hlt : m / p < (m + 1) / p := by omega
        have : p * (m / p) + p ≤ p * ((m + 1) / p) := by
          rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left p hlt
        omega
      rw [hvp0, hdiv_eq, zero_add]

private lemma legendre_padicVal_factorial_le {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    (p - 1) * padicValAux p m.factorial ≤ m - 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [padicVal_factorial_rec hp m]
    by_cases hmp : m < p
    · have h0 : m / p = 0 := Nat.div_eq_of_lt hmp
      rw [h0, Nat.factorial_zero, show padicValAux p 1 = 0 from by
        simpa using (padicVal_pow_self (k := 0) hp).right]
      omega
    · have hdiv_pos : 1 ≤ m / p := Nat.div_pos (by omega) hp.pos
      have hdiv_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
      have hih := ih (m / p) hdiv_lt hdiv_pos
      have hdm : p * (m / p) ≤ m := Nat.mul_div_le m p
      have hp1 : 1 ≤ p := hp.pos
      calc
        (p - 1) * (m / p + padicValAux p (m / p).factorial)
            = (p - 1) * (m / p) + (p - 1) * padicValAux p (m / p).factorial := Nat.mul_add _ _ _
        _ ≤ (p - 1) * (m / p) + (m / p - 1) := Nat.add_le_add_left hih _
        _ = p * (m / p) - 1 := by
              have hmul : (p - 1) * (m / p) + m / p = p * (m / p) := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hp1]
              omega
        _ ≤ m - 1 := Nat.sub_le_sub_right hdm 1

private lemma factorial_mul_choose_eq_prod_range (m e : ℕ) :
    e.factorial * m.choose e = ∏ j ∈ range e, (m - j) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have hch := Nat.choose_succ_right_eq m e
    calc (e + 1) * e.factorial * m.choose (e + 1)
        = e.factorial * (m.choose (e + 1) * (e + 1)) := by ring
      _ = e.factorial * (m.choose e * (m - e)) := by rw [hch]
      _ = e.factorial * m.choose e * (m - e) := by ring

private lemma primePow_lloyd_prod_and_n_lb {α : Type u} [Fintype α] [DecidableEq α]
    {p f n e : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (he : 2 ≤ e) (hn : 2 * e + 1 ≤ n) {C : Finset (Fin n → α)} (hC : IsPerfectCode e C)
    {x : Fin e → ℕ} (hx_rng : ∀ i : Fin e, 1 ≤ x i ∧ x i ≤ n)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (p ^ f) n e =
      Polynomial.C (((p ^ f : ℕ) : ℚ) ^ e) *
        ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    (∏ i : Fin e, primeToPartAux p (x i)) = primeToPartAux p e.factorial ∧
    p ^ (e * f - (e - 2) / (p - 1)) + 1 ≤ n := by
  have hq2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  obtain ⟨s, _, hvol, _⟩ := sphereVol_eq_prime_pow_of_isPerfectCode hp hq hC
  have hprod0 : (p ^ f) ^ e * ∏ i : Fin e, x i = e.factorial * p ^ s := by
    have hev0 := congr_arg (Polynomial.eval 0) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, lloydPoly_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev0
    have hrhs : ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 0 =
        (-1 : ℚ) ^ e * ∏ i : Fin e, (x i : ℚ) := by
      have h1 : ∀ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 0 =
          (-1 : ℚ) * (x i : ℚ) := fun i => by simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlhs_vol : ∑ j ∈ range (e + 1), (n.choose j : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ j =
        (p ^ s : ℚ) := by
      have hq1 : 1 ≤ p ^ f := by omega
      have hcast : ((sphereVol (p ^ f) n e : ℕ) : ℚ) = ((p ^ s : ℕ) : ℚ) :=
        congr_arg Nat.cast hvol
      unfold sphereVol at hcast
      push_cast [Nat.cast_sub hq1] at hcast
      simpa using hcast
    rw [hrhs, hlhs_vol] at hev0
    have hcancel : (e.factorial : ℚ) * (p ^ s : ℚ) =
        ((p ^ f : ℕ) : ℚ) ^ e * ∏ i : Fin e, (x i : ℚ) := by
      have hne : (-1 : ℚ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
      apply mul_left_cancel₀ hne
      linarith [hev0]
    exact_mod_cast hcancel.symm
  have hprimeTo_prod : (∏ i : Fin e, primeToPartAux p (x i)) = primeToPartAux p e.factorial := by
    have h1 := congr_arg (primeToPartAux p) hprod0
    have hx_ne : ∀ i ∈ (univ : Finset (Fin e)), x i ≠ 0 :=
      fun i _ => by have := (hx_rng i).left; omega
    have hl := (padicVal_mul hp (pow_ne_zero e (pow_ne_zero f hp.ne_zero))
      (Finset.prod_ne_zero_iff.mpr hx_ne)).left
    have hr := (padicVal_mul hp (Nat.factorial_ne_zero e) (pow_ne_zero s hp.ne_zero)).left
    rw [← pow_mul] at hl h1
    rw [hl, hr, (padicVal_pow_self hp).left, (padicVal_pow_self hp).left,
      one_mul, mul_one, (primeToPart_prod univ hp x hx_ne).left] at h1
    exact h1
  refine ⟨hprimeTo_prod, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hprod1 : (p ^ f) ^ e * ∏ i : Fin e, (x i - 1) =
      (∏ j ∈ range e, (m - j)) * (p ^ f - 1) ^ e := by
    have hev1 := congr_arg (Polynomial.eval 1) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, lloydPoly_eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev1
    have hrhs : ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 1 =
        (-1 : ℚ) ^ e * ∏ i : Fin e, (((x i - 1 : ℕ) : ℚ)) := by
      have h1 : ∀ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 1 =
          (-1 : ℚ) * ((x i - 1 : ℕ) : ℚ) := fun i => by
        rw [Nat.cast_sub (hx_rng i).left]
        simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdesc : (e.factorial : ℚ) * (m.choose e : ℚ) = ∏ j ∈ range e, ((m - j : ℕ) : ℚ) := by
      exact_mod_cast factorial_mul_choose_eq_prod_range m e
    rw [hrhs] at hev1
    have hcancel : (∏ j ∈ range e, ((m - j : ℕ) : ℚ)) * (((p ^ f - 1 : ℕ) : ℚ)) ^ e =
        ((p ^ f : ℕ) : ℚ) ^ e * ∏ i : Fin e, ((x i - 1 : ℕ) : ℚ) := by
      have hne : (-1 : ℚ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
      have hq1 : 1 ≤ p ^ f := by omega
      rw [Nat.cast_sub hq1, Nat.cast_one]
      apply mul_left_cancel₀ hne
      calc
        (-1 : ℚ) ^ e * ((∏ j ∈ range e, ((m - j : ℕ) : ℚ)) * (((p ^ f : ℕ) : ℚ) - 1) ^ e)
            = (-1 : ℚ) ^ e * (e.factorial : ℚ) *
                ((m.choose e : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ e) := by rw [← hdesc]; ring
        _ = ((p ^ f : ℕ) : ℚ) ^ e * ((-1 : ℚ) ^ e * ∏ i : Fin e, ((x i - 1 : ℕ) : ℚ)) := hev1
        _ = (-1 : ℚ) ^ e * (((p ^ f : ℕ) : ℚ) ^ e * ∏ i : Fin e, ((x i - 1 : ℕ) : ℚ)) := by ring
    exact_mod_cast hcancel.symm
  have hcop : Nat.Coprime (p ^ (f * e)) ((p ^ f - 1) ^ e) := by
    have h1 : Nat.Coprime (p ^ f) (p ^ f - 1) := by
      rw [show p ^ f = (p ^ f - 1) + 1 by omega]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    rw [pow_mul]
    exact h1.pow e e
  have hdvd_prod : p ^ (e * f) ∣ ∏ j ∈ range e, (m - j) := by
    rw [mul_comm e f]
    have hdv : p ^ (f * e) ∣ (∏ j ∈ range e, (m - j)) * (p ^ f - 1) ^ e :=
      ⟨∏ i : Fin e, (x i - 1), by rw [← hprod1, ← pow_mul]⟩
    exact hcop.dvd_of_dvd_mul_right hdv
  have hne_term : ∀ j ∈ range e, m - j ≠ 0 := fun j hj => by
    have := Finset.mem_range.mp hj; omega
  have hsum_val : e * f ≤ ∑ j ∈ range e, padicValAux p (m - j) := by
    have hle := (pow_dvd_iff_le_padicVal hp (Finset.prod_ne_zero_iff.mpr hne_term)).mp hdvd_prod
    rwa [(primeToPart_prod (range e) hp (fun j => m - j) hne_term).right] at hle
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (range e) (fun j => padicValAux p (m - j))
    (Finset.nonempty_range_iff.mpr (by omega))
  have hj₀e : j₀ < e := Finset.mem_range.mp hj₀
  have hother_le : ∀ j ∈ (range e).erase j₀,
      padicValAux p (m - j) ≤ padicValAux p (if j < j₀ then j₀ - j else j - j₀) := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hjne, hje⟩
    have hje' : j < e := Finset.mem_range.mp hje
    have hle_j0 : padicValAux p (m - j) ≤ padicValAux p (m - j₀) := hmax j hje
    have hd1 : p ^ padicValAux p (m - j) ∣ m - j :=
      (pow_dvd_iff_le_padicVal hp (by omega)).mpr le_rfl
    have hd2 : p ^ padicValAux p (m - j) ∣ m - j₀ :=
      (pow_dvd_iff_le_padicVal hp (by omega)).mpr hle_j0
    by_cases hlt : j < j₀
    · simp only [hlt, ite_true]
      have hsub : (m - j) - (m - j₀) = j₀ - j := by omega
      have hd_diff : p ^ padicValAux p (m - j) ∣ j₀ - j := by
        rw [← hsub]; exact Nat.dvd_sub hd1 hd2
      exact (pow_dvd_iff_le_padicVal hp (by omega)).mp hd_diff
    · simp only [hlt, ite_false]
      have hsub : (m - j₀) - (m - j) = j - j₀ := by omega
      have hd_diff : p ^ padicValAux p (m - j) ∣ j - j₀ := by
        rw [← hsub]; exact Nat.dvd_sub hd2 hd1
      exact (pow_dvd_iff_le_padicVal hp (by omega)).mp hd_diff
  have hother_sum_le : ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) ≤
      padicValAux p (e - 1).factorial := by
    have h1 : ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) ≤
        ∑ j ∈ (range e).erase j₀, padicValAux p (if j < j₀ then j₀ - j else j - j₀) :=
      Finset.sum_le_sum hother_le
    have hprod_eq : ∏ j ∈ (range e).erase j₀, (if j < j₀ then j₀ - j else j - j₀) =
        j₀.factorial * (e - 1 - j₀).factorial := by
      let L := ((range e).erase j₀).filter fun j => j < j₀
      let R := ((range e).erase j₀).filter fun j => ¬ j < j₀
      have hpart : (range e).erase j₀ = L ∪ R := by
        ext j; simp only [L, R, mem_union, mem_filter]; tauto
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro j hL hR
        exact (Finset.mem_filter.mp hR).right (Finset.mem_filter.mp hL).right
      rw [hpart, Finset.prod_union hdisj]
      congr 1
      · have hL : L = range j₀ := by
          ext j; simp only [L, mem_filter, mem_erase, mem_range]; omega
        rw [hL]
        have hfac : ∀ k : ℕ, ∏ j ∈ range k, (if j < k then k - j else j - k) = k.factorial := by
          intro k
          have : ∏ j ∈ range k, (if j < k then k - j else j - k) = ∏ j ∈ range k, (j + 1) := by
            refine Finset.prod_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
            · intro a ha b hb h
              have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
            · intro a ha
              have := Finset.mem_range.mp ha
              exact ⟨k - 1 - a, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j hj
              have := Finset.mem_range.mp hj
              simp only [this, ite_true]; omega
          rw [this, Finset.prod_range_add_one_eq_factorial]
        exact hfac j₀
      · have hR : ∏ j ∈ R, (if j < j₀ then j₀ - j else j - j₀) =
            ∏ t ∈ range (e - 1 - j₀), (t + 1) := by
          refine Finset.prod_bij (fun j _ => j - j₀ - 1) ?_ ?_ ?_ ?_
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjer, hnot⟩
            rcases Finset.mem_erase.mp hjer with ⟨hjne, hje⟩
            have := Finset.mem_range.mp hje
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h
            have ha1 := Finset.mem_filter.mp ha
            have hb1 := Finset.mem_filter.mp hb
            have ha2 := Finset.mem_erase.mp ha1.left
            have hb2 := Finset.mem_erase.mp hb1.left
            omega
          · intro t ht
            have ht' := Finset.mem_range.mp ht
            refine ⟨j₀ + 1 + t, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩, by omega⟩
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjer, hnot⟩
            rcases Finset.mem_erase.mp hjer with ⟨hjne, _⟩
            simp only [hnot, ite_false]; omega
        rw [hR, Finset.prod_range_add_one_eq_factorial]
    have hne_d : ∀ j ∈ (range e).erase j₀, (if j < j₀ then j₀ - j else j - j₀) ≠ 0 := by
      intro j hj
      have hjne := (Finset.mem_erase.mp hj).left
      split_ifs <;> omega
    have h2 : ∑ j ∈ (range e).erase j₀, padicValAux p (if j < j₀ then j₀ - j else j - j₀) =
        padicValAux p (j₀.factorial * (e - 1 - j₀).factorial) := by
      rw [← (primeToPart_prod _ hp _ hne_d).right, hprod_eq]
    have hdvd_fac : j₀.factorial * (e - 1 - j₀).factorial ∣ (e - 1).factorial := by
      refine ⟨(e - 1).choose j₀, ?_⟩
      have := Nat.choose_mul_factorial_mul_factorial (show j₀ ≤ e - 1 by omega)
      linarith
    have h3 : padicValAux p (j₀.factorial * (e - 1 - j₀).factorial) ≤
        padicValAux p (e - 1).factorial := by
      obtain ⟨c, hc⟩ := hdvd_fac
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hc; exact Nat.factorial_ne_zero _ hc
      have hmul := padicVal_mul hp
        (mul_ne_zero (Nat.factorial_ne_zero j₀) (Nat.factorial_ne_zero (e - 1 - j₀))) hc0
      rw [← hc] at hmul
      omega
    exact h1.trans (h2.le.trans h3)
  have hsplit_sum : ∑ j ∈ range e, padicValAux p (m - j) =
      padicValAux p (m - j₀) + ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) :=
    (Finset.add_sum_erase _ _ hj₀).symm
  have hleg := legendre_padicVal_factorial_le hp (show 1 ≤ e - 1 by omega)
  have hleg_div : padicValAux p (e - 1).factorial ≤ (e - 2) / (p - 1) := by
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hle' : (p - 1) * padicValAux p (e - 1).factorial ≤ e - 2 := by omega
    exact (Nat.le_div_iff_mul_le hp1).mpr (by rw [mul_comm]; exact hle')
  have hv_lb : e * f - (e - 2) / (p - 1) ≤ padicValAux p (m - j₀) := by omega
  have hpow_le : p ^ (e * f - (e - 2) / (p - 1)) ≤ m - j₀ := by
    have hd := (pow_dvd_iff_le_padicVal hp (by omega)).mpr hv_lb
    exact Nat.le_of_dvd (by omega) hd
  omega

/-! ### Piece D4: `q = p ^ f ≥ 3, e ≥ 2` elimination (unique survivor `(11, 3, 2)`) -/

private lemma fin_strictMono_ge {e : ℕ} {b : Fin e → ℕ} (g : ℕ → ℕ) (hb : StrictMono b)
    (h0 : ∀ i : Fin e, i.val = 0 → g 0 ≤ b i)
    (hstep : ∀ (ip i : Fin e), ip.val + 1 = i.val → g ip.val ≤ b ip → b ip < b i →
      g i.val ≤ b i)
    (i : Fin e) : g i.val ≤ b i := by
  induction hn : i.val generalizing i with
  | zero => exact h0 i hn
  | succ k ih =>
    let ip : Fin e := ⟨k, by omega⟩
    exact hn ▸ hstep ip i hn.symm (ih ip rfl) (hb (show ip < i by change k < i.val; omega))

private lemma fin_strictMono_ends {e : ℕ} (he : 1 ≤ e) {x : Fin e → ℕ}
    (hx : StrictMono x) (i : Fin e) :
    x ⟨0, by omega⟩ ≤ x i ∧ x i ≤ x ⟨e - 1, by omega⟩ :=
  ⟨hx.monotone (show (⟨0, by omega⟩ : Fin e) ≤ i by change 0 ≤ i.val; omega),
   hx.monotone (show i ≤ ⟨e - 1, by omega⟩ by change i.val ≤ e - 1; omega)⟩

private lemma primeToPart2_fac_lt_doubleFac {e : ℕ} (he : 2 ≤ e) :
    primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * i + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he2 : e = 1
    · subst he2
      have h1 : primeToPartAux 2 (2 : ℕ).factorial = 1 := by
        rw [Nat.factorial_two, show (2 : ℕ) = 2 ^ 1 by rfl]
        exact (padicVal_pow_self Nat.prime_two).left
      rw [h1, Finset.prod_range_succ, Finset.prod_range_one]
      norm_num
    · have he' : 2 ≤ e := by omega
      have hih := ih he'
      rw [Nat.factorial_succ,
        (padicVal_mul Nat.prime_two (Nat.succ_ne_zero e) (Nat.factorial_ne_zero e)).left,
        Finset.prod_range_succ, mul_comm (primeToPartAux 2 (e + 1))]
      have hle : primeToPartAux 2 (e + 1) ≤ 2 * e + 1 :=
        (primeToPart_le 2 (e + 1)).trans (by omega)
      have hpos : 1 ≤ primeToPartAux 2 (e + 1) := primeToPart_pos (Nat.succ_ne_zero e)
      exact Nat.mul_lt_mul_of_lt_of_le' hih hle (by omega)

private lemma primeToPart3_fac_lt_prod {e : ℕ} (he : 3 ≤ e) :
    primeToPartAux 3 e.factorial < ∏ i ∈ range e, (3 * (i / 2) + (i % 2) + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he3 : e = 2
    · subst he3
      have h1 : primeToPartAux 3 (3 : ℕ).factorial = 2 := by
        have h6 : (3 : ℕ).factorial = 2 * 3 ^ 1 := by decide
        exact (primeToPart_and_padicVal_unique Nat.prime_three (by decide)
          (by decide) h6.symm).left
      have h2 : ∏ i ∈ range 3, (3 * (i / 2) + (i % 2) + 1) = 8 := by decide
      rw [h1, h2]
      decide
    · have he' : 3 ≤ e := by omega
      have hih := ih he'
      rw [Nat.factorial_succ,
        (padicVal_mul Nat.prime_three (Nat.succ_ne_zero e) (Nat.factorial_ne_zero e)).left,
        Finset.prod_range_succ, mul_comm (primeToPartAux 3 (e + 1))]
      have hle : primeToPartAux 3 (e + 1) ≤ 3 * (e / 2) + (e % 2) + 1 :=
        (primeToPart_le 3 (e + 1)).trans (by omega)
      have hpos : 1 ≤ primeToPartAux 3 (e + 1) := primeToPart_pos (Nat.succ_ne_zero e)
      exact Nat.mul_lt_mul_of_lt_of_le' hih hle (by omega)

private lemma ratio_of_same_primeToPart {p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    {i j : Fin e} (hij : i ≠ j) (hpart : primeToPartAux p (x i) = primeToPartAux p (x j)) :
    p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
  have hi_ne : x i ≠ x j := hx_mono.injective.ne hij
  have hfi := primeToPart_mul_pow_padicVal p (x i)
  have hfj := primeToPart_mul_pow_padicVal p (x j)
  have hvi_ne : padicValAux p (x i) ≠ padicValAux p (x j) := by
    intro hveq
    apply hi_ne
    rw [← hfi, ← hfj, hpart, hveq]
  have hstep : ∀ {u v : Fin e}, primeToPartAux p (x u) = primeToPartAux p (x v) →
      padicValAux p (x u) < padicValAux p (x v) → p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
    intro u v hpuv hlt
    have hpu := primeToPart_mul_pow_padicVal p (x u)
    have hpv := primeToPart_mul_pow_padicVal p (x v)
    have hpow : p * p ^ padicValAux p (x u) ≤ p ^ padicValAux p (x v) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hmul : p * x u ≤ x v := by
      rw [← hpu, ← hpv, hpuv]
      calc p * (primeToPartAux p (x v) * p ^ padicValAux p (x u))
          = primeToPartAux p (x v) * (p * p ^ padicValAux p (x u)) := by ring
        _ ≤ primeToPartAux p (x v) * p ^ padicValAux p (x v) := Nat.mul_le_mul_left _ hpow
    have h0u := (fin_strictMono_ends (by omega) hx_mono u).left
    have hve := (fin_strictMono_ends (by omega) hx_mono v).right
    exact (Nat.mul_le_mul_left p h0u).trans (hmul.trans hve)
  rcases lt_or_gt_of_ne hvi_ne with hlt | hgt
  · exact hstep hpart hlt
  · exact hstep hpart.symm hgt

private lemma root_ratio_primePow {p e : ℕ} (hp : Nat.Prime p) (he : 2 ≤ e)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux p (x i)) = primeToPartAux p e.factorial) :
    (p = 2 → 2 * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩) ∧
    (p = 3 → 3 ≤ e → 3 * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩) ∧
    (3 ≤ p → 3 * x ⟨0, by omega⟩ ≤ 2 * x ⟨e - 1, by omega⟩) := by
  let a : Fin e → ℕ := fun i => primeToPartAux p (x i)
  have ha_pos : ∀ i : Fin e, 1 ≤ a i := fun i => primeToPart_pos (by have := hx_pos i; omega)
  have ha_ndvd : ∀ i : Fin e, ¬ p ∣ a i := fun i =>
    not_dvd_primeToPart hp.two_le (by have := hx_pos i; omega)
  have hinj_prod : Function.Injective a →
      ∃ b : Fin e → ℕ, StrictMono b ∧ (∀ i, 1 ≤ b i ∧ ¬ p ∣ b i) ∧
        (∏ i : Fin e, b i) = primeToPartAux p e.factorial ∧
        (∀ y, (∃ i, b i = y) ↔ (∃ i, a i = y)) := by
    intro hinj
    let S : Finset ℕ := univ.image a
    have hScard : S.card = e := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let emb : Fin e ↪o ℕ := S.orderEmbOfFin hScard
    refine ⟨emb, emb.strictMono, ?_, ?_, ?_⟩
    · intro i
      have hm : emb i ∈ S := Finset.orderEmbOfFin_mem S hScard i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact ⟨hj ▸ ha_pos j, hj ▸ ha_ndvd j⟩
    · have hpeq : ∏ i : Fin e, emb i = ∏ y ∈ S, y := by
        refine Finset.prod_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.orderEmbOfFin_mem S hScard i
        · intro i₁ _ i₂ _ h; exact emb.injective h
        · intro y hy
          have hr : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin S hScard]; exact hy
          obtain ⟨i, rfl⟩ := hr
          exact ⟨i, mem_univ i, rfl⟩
        · intro _ _; rfl
      rw [hpeq, Finset.prod_image (fun i _ j _ h => hinj h), hprod]
    · intro y
      constructor
      · rintro ⟨i, rfl⟩
        have hm : emb i ∈ S := Finset.orderEmbOfFin_mem S hScard i
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        have hm : a j ∈ S := Finset.mem_image_of_mem a (mem_univ j)
        have hr : a j ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin S hScard]; exact hm
        exact hr
  have hnot_inj : ¬ Function.Injective a → p * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
    intro hinj
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hpart, hij⟩ := hinj
    exact ratio_of_same_primeToPart hp he hx_mono hij hpart
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    by_cases hinj : Function.Injective a
    · exfalso
      obtain ⟨b, hb_mono, hb_odd, hb_prod, _⟩ := hinj_prod hinj
      have hge : ∏ i ∈ range e, (2 * i + 1) ≤ ∏ i : Fin e, b i := by
        rw [← Fin.prod_univ_eq_prod_range (fun i => 2 * i + 1) e]
        exact Finset.prod_le_prod fun i _ =>
          fin_strictMono_ge (fun k => 2 * k + 1) hb_mono
            (fun j _ => by have := (hb_odd j).left; omega)
            (fun jp j _ _ _ => by have := (hb_odd jp).right; have := (hb_odd j).right; omega) i
      rw [hb_prod] at hge
      exact absurd hge (not_le.mpr (primeToPart2_fac_lt_doubleFac he))
    · exact hnot_inj hinj
  · rintro rfl he3
    by_cases hinj : Function.Injective a
    · exfalso
      obtain ⟨b, hb_mono, hb_3, hb_prod, _⟩ := hinj_prod hinj
      have hge : ∏ i ∈ range e, (3 * (i / 2) + (i % 2) + 1) ≤ ∏ i : Fin e, b i := by
        rw [← Fin.prod_univ_eq_prod_range (fun i => 3 * (i / 2) + (i % 2) + 1) e]
        exact Finset.prod_le_prod fun i _ =>
          fin_strictMono_ge (fun k => 3 * (k / 2) + (k % 2) + 1) hb_mono
            (fun j _ => by have := (hb_3 j).left; omega)
            (fun jp j _ _ _ => by have := (hb_3 jp).right; have := (hb_3 j).right; omega) i
      rw [hb_prod] at hge
      exact absurd hge (not_le.mpr (primeToPart3_fac_lt_prod he3))
    · exact hnot_inj hinj
  · intro hp3
    by_cases hinj : Function.Injective a
    · obtain ⟨b, hb_mono, hb_p, hb_prod, hb_iff⟩ := hinj_prod hinj
      have hge_term : ∀ i : Fin e, i.val + 1 ≤ b i :=
        fin_strictMono_ge (fun k => k + 1) hb_mono (fun j _ => (hb_p j).left)
          (fun _ _ _ _ _ => by omega)
      have hfac_eq : ∏ i : Fin e, (i.val + 1) = e.factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) e,
          Finset.prod_range_add_one_eq_factorial]
      have hle_fac : ∏ i : Fin e, b i ≤ ∏ i : Fin e, (i.val + 1) := by
        rw [hb_prod, hfac_eq]
        exact primeToPart_le p e.factorial
      have hbe : ∀ i : Fin e, b i = i.val + 1 := by
        intro i
        by_contra hne
        have hlt : i.val + 1 < b i := lt_of_le_of_ne (hge_term i) (Ne.symm hne)
        have hstrict : ∏ j : Fin e, (j.val + 1) < ∏ j : Fin e, b j := by
          rw [← Finset.mul_prod_erase univ (fun j : Fin e => j.val + 1) (mem_univ i),
            ← Finset.mul_prod_erase univ b (mem_univ i)]
          have hrest : ∏ j ∈ univ.erase i, (j.val + 1) ≤ ∏ j ∈ univ.erase i, b j :=
            Finset.prod_le_prod fun j _ => hge_term j
          have hpos_r : 0 < ∏ j ∈ univ.erase i, (j.val + 1) :=
            Finset.prod_pos fun j _ => Nat.succ_pos _
          exact Nat.mul_lt_mul_of_lt_of_le' hlt hrest hpos_r
        omega
      obtain ⟨i₁, hi₁⟩ := (hb_iff 1).mp ⟨⟨0, by omega⟩, hbe ⟨0, by omega⟩⟩
      obtain ⟨i₂, hi₂⟩ := (hb_iff 2).mp ⟨⟨1, by omega⟩, hbe ⟨1, by omega⟩⟩
      have hx1 : x i₁ = p ^ padicValAux p (x i₁) := by
        simpa [show primeToPartAux p (x i₁) = 1 from hi₁] using
          (primeToPart_mul_pow_padicVal p (x i₁)).symm
      have hx2 : x i₂ = 2 * p ^ padicValAux p (x i₂) := by
        simpa [show primeToPartAux p (x i₂) = 2 from hi₂] using
          (primeToPart_mul_pow_padicVal p (x i₂)).symm
      obtain ⟨h01, h1e⟩ := fin_strictMono_ends (by omega) hx_mono i₁
      obtain ⟨h02, h2e⟩ := fin_strictMono_ends (by omega) hx_mono i₂
      by_cases hv : padicValAux p (x i₁) ≤ padicValAux p (x i₂)
      · have hpow : p ^ padicValAux p (x i₁) ≤ p ^ padicValAux p (x i₂) :=
          Nat.pow_le_pow_right hp.pos hv
        have h2x1 : 2 * x i₁ ≤ x i₂ := by rw [hx1, hx2]; exact Nat.mul_le_mul_left 2 hpow
        omega
      · have hpow : p * p ^ padicValAux p (x i₂) ≤ p ^ padicValAux p (x i₁) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right hp.pos (by omega)
        have h3x2 : 3 * x i₂ ≤ 2 * x i₁ := by
          rw [hx1, hx2]
          have : 3 * p ^ padicValAux p (x i₂) ≤ p * p ^ padicValAux p (x i₂) :=
            Nat.mul_le_mul_right _ hp3
          omega
        omega
    · have hpr := hnot_inj hinj
      have : 3 * x ⟨0, by omega⟩ ≤ p * x ⟨0, by omega⟩ := Nat.mul_le_mul_right _ hp3
      omega

private lemma var_ineq_of_root_ratio {q n e r t : ℕ} (hq : 2 ≤ q) (he : 2 ≤ e) (hen : e ≤ n)
    (htr : t < r) {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hratio : r * x ⟨0, by omega⟩ ≤ t * x ⟨e - 1, by omega⟩)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly q n e =
      Polynomial.C ((q : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    let A := (n - e) * (q - 1)
    3 * (r - t) ^ 2 * (2 * A + q * (e + 1)) ^ 2 <
      r ^ 2 * (24 * e * (e - 1) * A + 2 * e * (e ^ 2 - 1) * q ^ 2) := by
  have hv := lloyd_roots_vieta_and_var hq he hen hsplit
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  set x0 : ℚ := (x ⟨0, by omega⟩ : ℚ)
  set xe : ℚ := (x ⟨e - 1, by omega⟩ : ℚ)
  have he_pos : (0 : ℚ) < (e : ℚ) := by positivity
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  have hmu_lt : μ < xe := by
    have hsum_lt : ∑ i : Fin e, (x i : ℚ) < (e : ℚ) * xe := by
      have hle : ∀ i : Fin e, (x i : ℚ) ≤ xe := fun i => by
        have h1 : x i ≤ x ⟨e - 1, by omega⟩ :=
          hx_mono.monotone (show i ≤ (⟨e - 1, by omega⟩ : Fin e) by change i.val ≤ e - 1; omega)
        change (x i : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ)
        exact_mod_cast h1
      have hlt0 : x0 < xe := by
        have h1 : x ⟨0, by omega⟩ < x ⟨e - 1, by omega⟩ :=
          hx_mono (show (⟨0, by omega⟩ : Fin e) < (⟨e - 1, by omega⟩ : Fin e) by
            change 0 < e - 1; omega)
        change (x ⟨0, by omega⟩ : ℚ) < (x ⟨e - 1, by omega⟩ : ℚ)
        exact_mod_cast h1
      have hstr : ∑ i : Fin e, (x i : ℚ) < ∑ _i : Fin e, xe :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨⟨0, by omega⟩, mem_univ _, hlt0⟩
      simpa [Finset.sum_const, nsmul_eq_mul] using hstr
    rw [show μ = (∑ i : Fin e, (x i : ℚ)) / (e : ℚ) from rfl, div_lt_iff₀ he_pos]
    linarith
  have hrt_q : ((r - t : ℕ) : ℚ) = (r : ℚ) - (t : ℚ) := Nat.cast_sub htr.le
  have hrt1 : 1 ≤ r - t := by omega
  have hpos_rt : (0 : ℚ) < ((r - t : ℕ) : ℚ) := by positivity
  have hgap : ((r - t : ℕ) : ℚ) * μ < (r : ℚ) * (xe - x0) := by
    have hrat_q : (r : ℚ) * x0 ≤ (t : ℚ) * xe := by
      simpa [x0, xe] using (show ((r * x ⟨0, by omega⟩ : ℕ) : ℚ) ≤
        ((t * x ⟨e - 1, by omega⟩ : ℕ) : ℚ) by exact_mod_cast hratio)
    rw [hrt_q] at hpos_rt ⊢
    nlinarith
  have hcs : (xe - x0) ^ 2 ≤ 2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have hne0e : (⟨0, by omega⟩ : Fin e) ≠ ⟨e - 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hsub : ({⟨0, by omega⟩, ⟨e - 1, by omega⟩} : Finset (Fin e)) ⊆ univ := subset_univ _
    have h2sum : ((x0 - μ) ^ 2 + (xe - μ) ^ 2) ≤ ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => sq_nonneg ((x i : ℚ) - μ))
      rwa [Finset.sum_pair hne0e] at hle
    nlinarith [sq_nonneg ((xe - μ) + (x0 - μ))]
  have hmu_pos : 0 < μ := by
    have hA_nn : (0 : ℚ) ≤ (((n : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) := by
      have h1 : (e : ℚ) ≤ (n : ℚ) := by exact_mod_cast hen
      have h2 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 1 ≤ q by omega)
      nlinarith
    nlinarith [hv.left]
  have hsq_lt : (((r - t : ℕ) : ℚ) * (2 * (q : ℚ) * μ)) ^ 2 <
      (2 * (q : ℚ) * (r : ℚ) * (xe - x0)) ^ 2 := by
    have h1 : 0 < ((r - t : ℕ) : ℚ) * (2 * (q : ℚ) * μ) := by positivity
    have h2 : ((r - t : ℕ) : ℚ) * (2 * (q : ℚ) * μ) < 2 * (q : ℚ) * (r : ℚ) * (xe - x0) := by
      nlinarith
    nlinarith
  have hA_cast : (((n - e) * (q - 1) : ℕ) : ℚ) = ((n : ℚ) - (e : ℚ)) * ((q : ℚ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hen, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
  have he2_cast : ((e ^ 2 - 1 : ℕ) : ℚ) = ((e : ℚ) - 1) * ((e : ℚ) + 1) := by
    have h1 : 1 ≤ e ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]; ring
  have hq_ineq :
      (3 : ℚ) * (((r - t : ℕ) : ℚ)) ^ 2 *
        (2 * (((n - e) * (q - 1) : ℕ) : ℚ) + (q : ℚ) * ((e : ℚ) + 1)) ^ 2 <
      (r : ℚ) ^ 2 *
        (24 * (e : ℚ) * ((e : ℚ) - 1) * (((n - e) * (q - 1) : ℕ) : ℚ) +
          2 * (e : ℚ) * ((e ^ 2 - 1 : ℕ) : ℚ) * (q : ℚ) ^ 2) := by
    rw [hA_cast, he2_cast]
    have hLHS : (3 : ℚ) * (((r - t : ℕ) : ℚ)) ^ 2 *
        (2 * (((n : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) + (q : ℚ) * ((e : ℚ) + 1)) ^ 2 =
        3 * (((r - t : ℕ) : ℚ) * (2 * (q : ℚ) * μ)) ^ 2 := by
      rw [← hv.left]; ring
    have hRHS : (r : ℚ) ^ 2 *
        (24 * (e : ℚ) * ((e : ℚ) - 1) * (((n : ℚ) - (e : ℚ)) * ((q : ℚ) - 1)) +
          2 * (e : ℚ) * (((e : ℚ) - 1) * ((e : ℚ) + 1)) * (q : ℚ) ^ 2) =
        3 * (2 * (q : ℚ) * (r : ℚ)) ^ 2 * (2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) := by
      rw [show 3 * (2 * (q : ℚ) * (r : ℚ)) ^ 2 * (2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) =
          2 * (r : ℚ) ^ 2 * (12 * (q : ℚ) ^ 2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) by ring,
        hv.right]
      ring
    rw [hLHS, hRHS]
    have hle_mid : 3 * (2 * (q : ℚ) * (r : ℚ) * (xe - x0)) ^ 2 ≤
        3 * (2 * (q : ℚ) * (r : ℚ)) ^ 2 * (2 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2) := by
      have hfac : 3 * (2 * (q : ℚ) * (r : ℚ) * (xe - x0)) ^ 2 =
          (3 * (2 * (q : ℚ) * (r : ℚ)) ^ 2) * (xe - x0) ^ 2 := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith
  have he1 : 1 ≤ e := by omega
  have hcast_back :
      ((3 * (r - t) ^ 2 * (2 * ((n - e) * (q - 1)) + q * (e + 1)) ^ 2 : ℕ) : ℚ) <
      ((r ^ 2 * (24 * e * (e - 1) * ((n - e) * (q - 1)) +
        2 * e * (e ^ 2 - 1) * q ^ 2) : ℕ) : ℚ) := by
    have hL : ((3 * (r - t) ^ 2 * (2 * ((n - e) * (q - 1)) + q * (e + 1)) ^ 2 : ℕ) : ℚ) =
        (3 : ℚ) * (((r - t : ℕ) : ℚ)) ^ 2 *
          (2 * (((n - e) * (q - 1) : ℕ) : ℚ) + (q : ℚ) * ((e : ℚ) + 1)) ^ 2 := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hR : ((r ^ 2 * (24 * e * (e - 1) * ((n - e) * (q - 1)) +
          2 * e * (e ^ 2 - 1) * q ^ 2) : ℕ) : ℚ) =
        (r : ℚ) ^ 2 *
          (24 * (e : ℚ) * ((e : ℚ) - 1) * (((n - e) * (q - 1) : ℕ) : ℚ) +
            2 * (e : ℚ) * ((e ^ 2 - 1 : ℕ) : ℚ) * (q : ℚ) ^ 2) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub he1,
        Nat.cast_one]
    rw [hL, hR]
    exact hq_ineq
  exact_mod_cast hcast_back

private lemma refute_var_of_S1_S2 {q e r t A : ℕ} (htr : t < r) (he : 2 ≤ e) (hq : 2 ≤ q)
    (hS1 : 2 * r ^ 2 * e * (e - 1) ≤ (r - t) ^ 2 * A)
    (hS2 : r ^ 2 * e * (e - 1) * q ≤ 6 * (r - t) ^ 2 * A)
    (hineq : 3 * (r - t) ^ 2 * (2 * A + q * (e + 1)) ^ 2 <
      r ^ 2 * (24 * e * (e - 1) * A + 2 * e * (e ^ 2 - 1) * q ^ 2)) : False := by
  have h1 : 1 ≤ r - t := by omega
  have h1z : (1 : ℤ) ≤ ((r - t : ℕ) : ℤ) := by exact_mod_cast h1
  have hqz : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hez : (2 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
  have hAz : (0 : ℤ) ≤ (A : ℤ) := Nat.cast_nonneg A
  have he1 : 1 ≤ e := by omega
  have he2 : 1 ≤ e ^ 2 := by nlinarith
  zify [he1, he2] at hS1 hS2 hineq
  have hterm1 : (24 : ℤ) * (r : ℤ) ^ 2 * (e : ℤ) * ((e : ℤ) - 1) * (A : ℤ) ≤
      12 * ((r - t : ℕ) : ℤ) ^ 2 * (A : ℤ) ^ 2 := by nlinarith
  have hterm2 : (2 : ℤ) * (r : ℤ) ^ 2 * (e : ℤ) * ((e : ℤ) ^ 2 - 1) * (q : ℤ) ^ 2 ≤
      12 * ((r - t : ℕ) : ℤ) ^ 2 * (A : ℤ) * (q : ℤ) * ((e : ℤ) + 1) := by
    have hfac : (2 : ℤ) * (r : ℤ) ^ 2 * (e : ℤ) * ((e : ℤ) ^ 2 - 1) * (q : ℤ) ^ 2 =
        2 * ((r : ℤ) ^ 2 * (e : ℤ) * ((e : ℤ) - 1) * (q : ℤ)) * ((q : ℤ) * ((e : ℤ) + 1)) := by
      ring
    have hpos : (0 : ℤ) ≤ (q : ℤ) * ((e : ℤ) + 1) := by nlinarith
    rw [hfac]
    nlinarith
  have hterm3 : (0 : ℤ) < 3 * ((r - t : ℕ) : ℤ) ^ 2 * (q : ℤ) ^ 2 * ((e : ℤ) + 1) ^ 2 := by
    positivity
  nlinarith

private lemma quad_linear_step_le {A B x y c : ℕ}
    (h1 : x * (x - 1) ≤ y * (y - 1) * c) (h2 : x ≤ y * c) :
    A * x * (x - 1) + B * x ≤ (A * y * (y - 1) + B * y) * c := by
  have hm1 : A * (x * (x - 1)) ≤ A * (y * (y - 1) * c) := Nat.mul_le_mul_left A h1
  have hm2 : B * x ≤ B * (y * c) := Nat.mul_le_mul_left B h2
  linarith

private lemma quad_linear_step_succ_le {a q c e : ℕ} (hc : 3 ≤ c) (he : 2 ≤ e) :
    a * (e + 1) * e * q + (e + 1) ≤ (a * e * (e - 1) * q + e) * c := by
  have h1 : (e + 1) * e ≤ e * (e - 1) * c := by
    zify [show 1 ≤ e by omega] at hc he ⊢
    have hlin : (e : ℤ) + 1 ≤ ((e : ℤ) - 1) * (c : ℤ) := by nlinarith
    nlinarith
  have h := quad_linear_step_le (A := a * q) (B := 1) (x := e + 1) (y := e) (c := c)
    (by rwa [Nat.add_sub_cancel]) (by nlinarith)
  simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using h

private lemma exp_bound_p2_f2 {e : ℕ} (he : 2 ≤ e) :
    8 * e * (e - 1) ≤ 3 * (2 ^ (e + 2) + 1 - e) ∧ e ≤ 2 ^ (e + 2) + 1 := by
  have hpow : ∀ k : ℕ, 2 ≤ k → 3 * k * (k - 1) + k ≤ 2 ^ (k + 2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 1
      · subst hk2; decide
      · by_cases hk3 : k = 2
        · subst hk3; decide
        · have hk' : 3 ≤ k := by omega
          have hih := ih (by omega)
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
          have hstep : 3 * (k + 1) * k + (k + 1) ≤ (3 * k * (k - 1) + k) * 2 := by
            simpa using quad_linear_step_le (A := 3) (B := 1) (x := k + 1) (y := k) (c := 2)
              (by rw [Nat.add_sub_cancel]; zify [show 1 ≤ k by omega]; nlinarith) (by omega)
          exact hstep.trans (Nat.mul_le_mul_right 2 hih)
  have hp := hpow e he
  have hle_e : e ≤ 2 ^ (e + 2) := (Nat.le_add_left e _).trans hp
  refine ⟨?_, by omega⟩
  have h1 : 3 * e * (e - 1) ≤ 2 ^ (e + 2) + 1 - e := Nat.le_sub_of_add_le (hp.trans (Nat.le_succ _))
  have h2 : 8 * e * (e - 1) ≤ 3 * (3 * e * (e - 1)) := by
    calc 8 * e * (e - 1) = 8 * (e * (e - 1)) := by ring
      _ ≤ 9 * (e * (e - 1)) := Nat.mul_le_mul_right _ (by decide)
      _ = 3 * (3 * e * (e - 1)) := by ring
  exact h2.trans (Nat.mul_le_mul_left 3 h1)

private lemma exp_bound_p2_fge3 {f e : ℕ} (hf : 3 ≤ f) (he : 2 ≤ e) :
    2 * e * (e - 1) * 2 ^ f + e ≤ 2 ^ (e * (f - 1) + 2) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he2 : e = 1
    · subst he2
      have h8 : 8 ≤ 2 ^ f := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
      have hexp : 2 * (f - 1) + 2 = 2 * f := by omega
      rw [hexp, mul_comm 2 f, pow_mul]
      nlinarith
    · have he' : 2 ≤ e := by omega
      have hih := ih he'
      have h4 : 4 ≤ 2 ^ (f - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (f - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hexp : (e + 1) * (f - 1) + 2 = (e * (f - 1) + 2) + (f - 1) := by ring
      rw [hexp, pow_add]
      exact (quad_linear_step_succ_le (by decide) he').trans
        ((Nat.mul_le_mul_right 4 hih).trans (Nat.mul_le_mul_left _ h4))

private lemma exp_bound_p3_fge2 {f e : ℕ} (hf : 2 ≤ f) (he : 2 ≤ e) :
    3 * e * (e - 1) * 3 ^ f + e ≤ 3 ^ (e * f - (e - 2) / 2) := by
  have h9 : 9 ≤ 3 ^ f := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) hf
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases he2 : e = 1
    · subst he2
      have hexp : 2 * f - (2 - 2) / 2 = f * 2 := by omega
      rw [hexp, pow_mul]
      nlinarith
    · have he' : 2 ≤ e := by omega
      have hih := ih he'
      have hsub : (e + 1) * f - (e + 1 - 2) / 2 ≥ (e * f - (e - 2) / 2) + 1 := by
        have h1 : (e + 1 - 2) / 2 ≤ (e - 2) / 2 + 1 := by omega
        have h2 : (e - 2) / 2 ≤ e * f := by
          have : e ≤ e * f := Nat.le_mul_of_pos_right e (by omega)
          omega
        have h3 : (e + 1) * f = e * f + f := by ring
        omega
      have hpow : 3 ^ (e * f - (e - 2) / 2) * 3 ≤ 3 ^ ((e + 1) * f - (e + 1 - 2) / 2) := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hsub
      exact (quad_linear_step_succ_le le_rfl he').trans ((Nat.mul_le_mul_right 3 hih).trans hpow)

private lemma exp_bound_p3_f1_ge5 {e : ℕ} (he : 5 ≤ e) :
    9 * e * (e - 1) ≤ 4 * (3 ^ (e - (e - 2) / 2) + 1 - e) ∧ e ≤ 3 ^ (e - (e - 2) / 2) + 1 := by
  have hmain : ∀ k : ℕ, 5 ≤ k → 9 * k * (k - 1) + 4 * k ≤ 4 * 3 ^ (k - (k - 2) / 2) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk5 : k = 5
      · subst hk5; decide
      · by_cases hk6 : k = 6
        · subst hk6; decide
        · have hk' : 5 ≤ k - 2 := by omega
          have hih := ih (k - 2) (by omega) hk'
          have hexp : k - (k - 2) / 2 = (k - 2 - (k - 2 - 2) / 2) + 1 := by omega
          rw [hexp, pow_succ]
          have hstep : 9 * k * (k - 1) + 4 * k ≤
              (9 * (k - 2) * (k - 2 - 1) + 4 * (k - 2)) * 3 :=
            quad_linear_step_le (A := 9) (B := 4) (x := k) (y := k - 2) (c := 3)
              (by
                have hk7 : 7 ≤ k := by omega
                rw [Nat.sub_sub]
                zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega] at hk7 ⊢
                nlinarith)
              (by omega)
          calc 9 * k * (k - 1) + 4 * k
              ≤ (9 * (k - 2) * (k - 2 - 1) + 4 * (k - 2)) * 3 := hstep
            _ ≤ (4 * 3 ^ (k - 2 - (k - 2 - 2) / 2)) * 3 := Nat.mul_le_mul_right 3 hih
            _ = 4 * (3 ^ (k - 2 - (k - 2 - 2) / 2) * 3) := by ring
  have hm := hmain e he
  omega

private lemma exp_bound_pge5 {p f e : ℕ} (hp : 5 ≤ p) (hf : 1 ≤ f) (he : 2 ≤ e) :
    2 * e * (e - 1) * p ^ f + e ≤ p ^ (e * f - (e - 2) / (p - 1)) := by
  have hq5 : 5 ≤ p ^ f := by
    calc 5 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hle5 : e ≤ 5
    · have hdiv0 : (e - 2) / (p - 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0, Nat.sub_zero, mul_comm e f, pow_mul]
      have h25 : 25 ≤ (p ^ f) ^ 2 := by
        calc 25 = 5 ^ 2 := by decide
          _ ≤ (p ^ f) ^ 2 := Nat.pow_le_pow_left hq5 2
      have h125 : 125 ≤ (p ^ f) ^ 3 := by
        calc 125 = 5 ^ 3 := by decide
          _ ≤ (p ^ f) ^ 3 := Nat.pow_le_pow_left hq5 3
      have h625 : 625 ≤ (p ^ f) ^ 4 := by
        calc 625 = 5 ^ 4 := by decide
          _ ≤ (p ^ f) ^ 4 := Nat.pow_le_pow_left hq5 4
      interval_cases e
      · nlinarith
      · rw [pow_succ]; nlinarith
      · rw [pow_succ]; nlinarith
      · rw [pow_succ]; nlinarith
    · have he4 : 2 ≤ e - 4 := by omega
      have hih := ih (e - 4) (by omega) he4
      have hdiv_step : (e - 2) / (p - 1) ≤ (e - 4 - 2) / (p - 1) + 1 := by
        have hp1 : 0 < p - 1 := by omega
        have hle : e - 2 ≤ (e - 6) + (p - 1) := by omega
        have h1 : (e - 2) / (p - 1) ≤ ((e - 6) + (p - 1)) / (p - 1) :=
          Nat.div_le_div_right hle
        rw [Nat.add_div_right (e - 6) hp1] at h1
        have h6 : e - 4 - 2 = e - 6 := by omega
        rw [h6]; exact h1
      have hsub_ge : (e - 4) * f - (e - 4 - 2) / (p - 1) + 3 ≤ e * f - (e - 2) / (p - 1) := by
        have hmul : e * f = (e - 4) * f + 4 * f := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hbound : (e - 4 - 2) / (p - 1) ≤ (e - 4) * f := by
          have : e - 4 ≤ (e - 4) * f := Nat.le_mul_of_pos_right _ hf
          have : (e - 4 - 2) / (p - 1) ≤ e - 4 - 2 := Nat.div_le_self _ _
          omega
        omega
      have h125 : 125 ≤ p ^ 3 := by
        calc 125 = 5 ^ 3 := by decide
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
      have hpow : p ^ ((e - 4) * f - (e - 4 - 2) / (p - 1)) * 125 ≤
          p ^ (e * f - (e - 2) / (p - 1)) := by
        calc p ^ ((e - 4) * f - (e - 4 - 2) / (p - 1)) * 125
            ≤ p ^ ((e - 4) * f - (e - 4 - 2) / (p - 1)) * p ^ 3 := Nat.mul_le_mul_left _ h125
          _ = p ^ ((e - 4) * f - (e - 4 - 2) / (p - 1) + 3) := (pow_add _ _ _).symm
          _ ≤ p ^ (e * f - (e - 2) / (p - 1)) := Nat.pow_le_pow_right (by omega) hsub_ge
      have hstep : 2 * e * (e - 1) * p ^ f + e ≤
          (2 * (e - 4) * (e - 4 - 1) * p ^ f + (e - 4)) * 125 := by
        have h := quad_linear_step_le (A := 2 * p ^ f) (B := 1) (x := e) (y := e - 4) (c := 125)
          (by
            have he6 : 6 ≤ e := by omega
            rw [Nat.sub_sub]
            zify [show 1 ≤ e by omega, show 4 ≤ e by omega, show 5 ≤ e by omega] at he6 ⊢
            nlinarith)
          (by omega)
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      exact hstep.trans ((Nat.mul_le_mul_right 125 hih).trans hpow)

private lemma primeToPart_ne_one_of_factor {p m a v : ℕ} (hp : Nat.Prime p)
    (hfac : m = a * p ^ v) (hpnd : ¬ p ∣ a) (ha2 : 2 ≤ a)
    (hp1 : primeToPartAux p m = 1) : False := by
  have hne0 : m ≠ 0 := by rw [hfac]; exact mul_ne_zero (by omega) (pow_ne_zero v hp.ne_zero)
  have := (primeToPart_and_padicVal_unique hp hne0 hpnd hfac.symm).left
  omega

private lemma card_of_perfectCode_sphereVol_pow {α : Type u} [Fintype α] [DecidableEq α]
    {n e q s k : ℕ} (hq : Fintype.card α = q) (hq0 : 0 < q)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C)
    (hvol : ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j = q ^ s)
    (hks : k + s = n) : C.card = q ^ k := by
  have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
  have hqpow : q ^ n = q ^ k * q ^ s := by rw [← pow_add, hks]
  rw [hq, hvol, hqpow] at hpack
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hq0 s) hpack

private lemma refute_var_of_exp_bound {q n e r t c M : ℕ}
    (htr : t < r) (he : 2 ≤ e) (hq : 2 ≤ q)
    (hn : M + 1 ≤ n) (heb : c * e * (e - 1) * q + e ≤ M)
    (h1 : 2 * r ^ 2 ≤ (r - t) ^ 2 * c * q * (q - 1))
    (h2 : r ^ 2 ≤ 6 * (r - t) ^ 2 * c * (q - 1))
    (hineq : 3 * (r - t) ^ 2 * (2 * ((n - e) * (q - 1)) + q * (e + 1)) ^ 2 <
      r ^ 2 * (24 * e * (e - 1) * ((n - e) * (q - 1)) + 2 * e * (e ^ 2 - 1) * q ^ 2)) :
    False := by
  have hA_ge : c * e * (e - 1) * q * (q - 1) ≤ (n - e) * (q - 1) := by
    have hsub : c * e * (e - 1) * q ≤ M + 1 - e := Nat.le_sub_of_add_le (heb.trans (Nat.le_succ _))
    exact (Nat.mul_le_mul_right (q - 1) hsub).trans
      (Nat.mul_le_mul_right (q - 1) (Nat.sub_le_sub_right hn e))
  have hS1 : 2 * r ^ 2 * e * (e - 1) ≤ (r - t) ^ 2 * ((n - e) * (q - 1)) := by
    calc 2 * r ^ 2 * e * (e - 1)
        = (2 * r ^ 2) * (e * (e - 1)) := by ring
      _ ≤ ((r - t) ^ 2 * c * q * (q - 1)) * (e * (e - 1)) := Nat.mul_le_mul_right _ h1
      _ = (r - t) ^ 2 * (c * e * (e - 1) * q * (q - 1)) := by ring
      _ ≤ (r - t) ^ 2 * ((n - e) * (q - 1)) := Nat.mul_le_mul_left _ hA_ge
  have hS2 : r ^ 2 * e * (e - 1) * q ≤ 6 * (r - t) ^ 2 * ((n - e) * (q - 1)) := by
    calc r ^ 2 * e * (e - 1) * q
        = r ^ 2 * (e * (e - 1) * q) := by ring
      _ ≤ (6 * (r - t) ^ 2 * c * (q - 1)) * (e * (e - 1) * q) := Nat.mul_le_mul_right _ h2
      _ = 6 * (r - t) ^ 2 * (c * e * (e - 1) * q * (q - 1)) := by ring
      _ ≤ 6 * (r - t) ^ 2 * ((n - e) * (q - 1)) := Nat.mul_le_mul_left _ hA_ge
  exact refute_var_of_S1_S2 htr he hq hS1 hS2 hineq

private lemma ternary_e2_eq_11 {α : Type u} [Fintype α] [DecidableEq α]
    {n : ℕ} (hq : Fintype.card α = 3 ^ 1) (hn10 : 10 ≤ n) (hn16 : n ≤ 16)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode 2 C) :
    n = 11 ∧ C.card = 3 ^ 6 := by
  obtain ⟨s, _, hvol, _⟩ := sphereVol_eq_prime_pow_of_isPerfectCode Nat.prime_three hq hC
  have hpt1 : primeToPartAux 3 (sphereVol 3 n 2) = 1 := by
    rw [pow_one] at hvol; rw [hvol]; exact (padicVal_pow_self Nat.prime_three).left
  have hvol_f : sphereVol 3 n 2 = 2 * n ^ 2 + 1 := by
    unfold sphereVol
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one,
      Nat.choose_two_right]
    have h2 : n * (n - 1) / 2 * 4 = 2 * (n * (n - 1)) := by
      have hev : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      have hd := Nat.div_mul_cancel hev
      omega
    have h1n : 1 ≤ n := by omega
    zify [h1n] at h2 ⊢
    nlinarith
  have hn11 : n = 11 := by
    rw [hvol_f] at hpt1
    interval_cases n
    · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_three (a := 67) (v := 1)
        (by decide) (by decide) (by decide))
    · rfl
    · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_three (a := 289) (v := 0)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_three (a := 113) (v := 1)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_three (a := 131) (v := 1)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_three (a := 451) (v := 0)
        (by decide) (by decide) (by decide))
    · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_three (a := 19) (v := 3)
        (by decide) (by decide) (by decide))
  subst hn11
  exact ⟨rfl, card_of_perfectCode_sphereVol_pow (q := 3) (s := 5) (k := 6)
    (by simpa using hq) (by decide) hC (by decide) rfl⟩

private lemma primePow_q_ge3_e_ge2_classification {α : Type u} [Fintype α] [DecidableEq α]
    {p f n e : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hq3 : 3 ≤ p ^ f) (he : 2 ≤ e) (hn : 2 * e + 1 ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    n = 11 ∧ p ^ f = 3 ∧ e = 2 ∧ C.card = 3 ^ 6 := by
  have hq2 : 2 ≤ p ^ f := by omega
  obtain ⟨x, hx_mono, hx_rng, _, hsplit⟩ := lloyd_theorem (by omega) (by omega) (by omega) hC
  rw [hq] at hsplit
  have hlb := primePow_lloyd_prod_and_n_lb hp hf hq he hn hC hx_rng hsplit
  have hrat := root_ratio_primePow hp he hx_mono (fun i => (hx_rng i).left) hlb.left
  set q := p ^ f
  set A := (n - e) * (q - 1)
  have hA_mono : ∀ m : ℕ, m ≤ n → (m - e) * (q - 1) ≤ A :=
    fun m hm => Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hm e)
  by_cases hp2 : p = 2
  · exfalso
    subst hp2
    have hf2 : 2 ≤ f := by
      by_contra hlt; have : f = 1 := by omega
      subst this; norm_num at hq3
    have hineq := var_ineq_of_root_ratio hq2 he (by omega) (by omega : 1 < 2)
      hx_mono (by simpa using hrat.left rfl) hsplit
    dsimp only at hineq
    have hE : e * f - (e - 2) / (2 - 1) = e * (f - 1) + 2 := by
      have h1 : (e - 2) / (2 - 1) = e - 2 := by simp
      have h2 : e * f = e * (f - 1) + e := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hf]
      omega
    have hn_lb : 2 ^ (e * (f - 1) + 2) + 1 ≤ n := by rw [← hE]; exact hlb.right
    by_cases hf2eq : f = 2
    · subst hf2eq
      have hq4 : q = 4 := by rfl
      have hA_ge : 3 * (2 ^ (e + 2) + 1 - e) ≤ A := by
        have := hA_mono (2 ^ (e + 2) + 1) (by simpa using hn_lb)
        rw [hq4] at this; linarith
      have heb := exp_bound_p2_f2 he
      have h8 : 8 * e * (e - 1) ≤ A := heb.left.trans hA_ge
      have h16 : 16 * e * (e - 1) ≤ 6 * A := by
        calc 16 * e * (e - 1) = 2 * (8 * e * (e - 1)) := by ring
          _ ≤ 6 * (8 * e * (e - 1)) := Nat.mul_le_mul_right _ (by decide)
          _ ≤ 6 * A := Nat.mul_le_mul_left 6 h8
      exact refute_var_of_S1_S2 (q := q) (e := e) (r := 2) (t := 1) (A := A) (by omega) he hq2
        (by simpa using h8)
        (by rw [hq4]; simpa [mul_assoc, mul_comm, mul_left_comm] using h16) hineq
    · have hf3 : 3 ≤ f := by omega
      have hq8 : 8 ≤ q := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf3
      exact refute_var_of_exp_bound (by omega : 1 < 2) he hq2 hn_lb (exp_bound_p2_fge3 hf3 he)
        (by have : 7 ≤ q - 1 := (by omega); nlinarith) (by omega) hineq
  · by_cases hp3 : p = 3
    · subst hp3
      by_cases hf1 : f = 1
      · subst hf1
        have hq_eq3 : q = 3 := by rfl
        by_cases he2 : e = 2
        · subst he2
          have hineq := var_ineq_of_root_ratio hq2 (by omega) (by omega)
            (by omega : 2 < 3) hx_mono (hrat.right.right (by omega)) hsplit
          dsimp only at hineq
          have hn_ge10 : 10 ≤ n := by
            have := hlb.right
            norm_num at this; exact this
          have hn_le16 : n ≤ 16 := by
            have hA_eq : A = 2 * (n - 2) := by
              change (n - 2) * (3 ^ 1 - 1) = 2 * (n - 2); omega
            change 3 * (3 - 2) ^ 2 * (2 * A + q * (2 + 1)) ^ 2 <
              3 ^ 2 * (24 * 2 * (2 - 1) * A + 2 * 2 * (2 ^ 2 - 1) * q ^ 2) at hineq
            rw [hA_eq, hq_eq3] at hineq
            have h2n : 2 ≤ n := by omega
            norm_num at hineq
            zify [h2n] at hineq ⊢
            nlinarith only [hineq]
          obtain ⟨hn11, hC6⟩ := ternary_e2_eq_11 hq hn_ge10 hn_le16 hC
          exact ⟨hn11, rfl, rfl, hC6⟩
        · exfalso
          have he3 : 3 ≤ e := by omega
          have hineq := var_ineq_of_root_ratio hq2 he (by omega)
            (by omega : 1 < 3) hx_mono
            (by simpa using hrat.right.left rfl he3) hsplit
          dsimp only at hineq
          by_cases he3eq : e = 3
          · subst he3eq
            have hn28 : 28 ≤ n := by have := hlb.right; norm_num at this; exact this
            have hA50 : 50 ≤ A := by
              have := hA_mono 28 hn28; rw [hq_eq3] at this; omega
            exact refute_var_of_S1_S2 (q := q) (e := 3) (r := 3) (t := 1) (A := A) (by omega)
              (by omega) hq2 (by norm_num; omega) (by rw [hq_eq3]; norm_num; omega) hineq
          · by_cases he4eq : e = 4
            · subst he4eq
              have hn28 : 28 ≤ n := by have := hlb.right; norm_num at this; exact this
              have hA48 : 48 ≤ A := by
                have := hA_mono 28 hn28; rw [hq_eq3] at this; omega
              change 3 * (3 - 1) ^ 2 * (2 * A + q * (4 + 1)) ^ 2 <
                3 ^ 2 * (24 * 4 * (4 - 1) * A + 2 * 4 * (4 ^ 2 - 1) * q ^ 2) at hineq
              rw [hq_eq3] at hineq
              norm_num at hineq
              nlinarith only [hineq, hA48]
            · have he5 : 5 ≤ e := by omega
              have heb := exp_bound_p3_f1_ge5 he5
              have hn_lb : 3 ^ (e - (e - 2) / 2) + 1 ≤ n := by simpa using hlb.right
              have hA_ge : 2 * (3 ^ (e - (e - 2) / 2) + 1 - e) ≤ A := by
                have := hA_mono (3 ^ (e - (e - 2) / 2) + 1) hn_lb
                rw [hq_eq3] at this; linarith
              have h9 : 9 * e * (e - 1) ≤ 2 * A := by omega
              have hS1 : 18 * e * (e - 1) ≤ 4 * A := by
                calc 18 * e * (e - 1) = 2 * (9 * e * (e - 1)) := by ring
                  _ ≤ 2 * (2 * A) := Nat.mul_le_mul_left 2 h9
                  _ = 4 * A := by ring
              have hS2 : 9 * e * (e - 1) * 3 ≤ 24 * A := by
                calc 9 * e * (e - 1) * 3 = 3 * (9 * e * (e - 1)) := by ring
                  _ ≤ 3 * (2 * A) := Nat.mul_le_mul_left 3 h9
                  _ ≤ 24 * A := by omega
              exact refute_var_of_S1_S2 (q := q) (e := e) (r := 3) (t := 1) (A := A) (by omega)
                he hq2 (by simpa using hS1) (by rw [hq_eq3]; simpa using hS2) hineq
      · exfalso
        have hf2 : 2 ≤ f := by omega
        have hineq := var_ineq_of_root_ratio hq2 he (by omega)
          (by omega : 2 < 3) hx_mono (hrat.right.right (by omega)) hsplit
        dsimp only at hineq
        have hq9 : 9 ≤ q := by
          calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ f := Nat.pow_le_pow_right (by decide) hf2
        exact refute_var_of_exp_bound (by omega : 2 < 3) he hq2 (by simpa using hlb.right)
          (exp_bound_p3_fge2 hf2 he) (by have : 8 ≤ q - 1 := (by omega); nlinarith) (by omega)
          hineq
    · exfalso
      have hp5 : 5 ≤ p := by
        have h2 := hp.two_le
        have hp4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
        omega
      have hineq := var_ineq_of_root_ratio hq2 he (by omega)
        (by omega : 2 < 3) hx_mono (hrat.right.right (by omega)) hsplit
      dsimp only at hineq
      have hq5 : 5 ≤ q := by
        calc 5 ≤ p := hp5
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
      exact refute_var_of_exp_bound (by omega : 2 < 3) he hq2 hlb.right
        (exp_bound_pge5 hp5 hf he) (by have : 4 ≤ q - 1 := (by omega); nlinarith) (by omega) hineq

/-! ### Piece D5: Binary (`q = 2, e ≥ 2, n ≥ 2e + 2`) elimination (unique survivor `(23, 2, 3)`) -/

private lemma binary_perfectCode_succ_dvd_succ {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} (hq : Fintype.card α = 2) (he : 1 ≤ e) (hn : 2 * e + 2 ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    e + 1 ∣ n + 1 := by
  have eqv : α ≃ ZMod 2 := Fintype.equivOfCardEq (by rw [hq, ZMod.card])
  obtain ⟨_, hC2_perf⟩ := isPerfectCode_equiv_alphabet eqv hC
  let C2 : Finset (Fin n → ZMod 2) := C.image (fun c i => eqv (c i))
  obtain ⟨c₀, ⟨hc₀C2, _⟩, _⟩ := hC2_perf 0
  let C0 : Finset (Fin n → ZMod 2) := C2.image (fun c => c + c₀)
  have h0_mem : (0 : Fin n → ZMod 2) ∈ C0 := by
    refine Finset.mem_image.mpr ⟨c₀, hc₀C2, ?_⟩
    funext i; exact zmod2_add_self_elem (c₀ i)
  have hC0_perf : IsPerfectCode e C0 := by
    have hinv : ∀ x : Fin n → ZMod 2, (x + c₀) + c₀ = x := fun x => by
      funext i; simp only [Pi.add_apply]
      calc x i + c₀ i + c₀ i = x i + (c₀ i + c₀ i) := add_assoc _ _ _
        _ = x i := by rw [zmod2_add_self_elem, add_zero]
    have hdist_add : ∀ x y : Fin n → ZMod 2, codeWordDist (x + c₀) (y + c₀) = codeWordDist x y := by
      intro x y
      unfold codeWordDist; congr 1; ext i; simp
    intro z
    obtain ⟨c, ⟨hcC2, hdzc⟩, huniq⟩ := hC2_perf (z + c₀)
    refine ⟨c + c₀, ⟨Finset.mem_image_of_mem _ hcC2, ?_⟩, ?_⟩
    · rw [← hdist_add z (c + c₀), hinv c]; exact hdzc
    · rintro y ⟨hy, hzy⟩
      obtain ⟨c', hc'C2, rfl⟩ := Finset.mem_image.mp hy
      rw [← hdist_add z (c' + c₀), hinv c'] at hzy
      rw [huniq c' ⟨hc'C2, hzy⟩]
  let supp : (Fin n → ZMod 2) → Finset (Fin n) := fun c => univ.filter fun i => c i ≠ 0
  let W : Finset (Finset (Fin n)) :=
    (C0.filter fun c => codeWordWeight c = 2 * e + 1).image supp
  have hS : IsSteinerSystem (e + 1) (2 * e + 1) n W := by
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp hc).right
    · intro T hTcard
      let z : Fin n → ZMod 2 := fun i => if i ∈ T then 1 else 0
      have hwt_z : codeWordWeight z = e + 1 := by
        unfold codeWordWeight
        have hfilt : (univ.filter fun i : Fin n => z i ≠ 0) = T := by
          ext i; simp only [mem_filter, mem_univ, true_and, z]
          by_cases hi : i ∈ T <;> simp [hi]
        rw [hfilt, hTcard]
      obtain ⟨c, ⟨hcC0, hdzc⟩, _⟩ := hC0_perf z
      have hc_ne0 : c ≠ 0 := by
        intro h0; rw [h0, codeWordDist_zero, hwt_z] at hdzc; omega
      have hmin : 2 * e + 1 ≤ codeWordWeight c := by
        rw [← codeWordDist_zero]
        exact minDist_of_isPerfectCode hC0_perf hcC0 h0_mem hc_ne0
      have hmax : codeWordWeight c ≤ 2 * e + 1 := by
        have htri := codeWordDist_triangle c z 0
        rw [codeWordDist_zero, codeWordDist_zero, codeWordDist_comm c z] at htri
        omega
      have hwc : codeWordWeight c = 2 * e + 1 := by omega
      have hTsub : T ⊆ supp c := by
        have hadd := codeWordWeight_add_zmod2 z c
        have hdz := codeWordDist_zmod2_eq_weight_add z c
        have hinter_ge : e + 1 ≤ (univ.filter fun i : Fin n => z i ≠ 0 ∧ c i ≠ 0).card := by
          omega
        have hinter_eq : (univ.filter fun i : Fin n => z i ≠ 0 ∧ c i ≠ 0) =
            (univ.filter fun i : Fin n => z i ≠ 0) :=
          Finset.eq_of_subset_of_card_le
            (fun i hi => Finset.mem_filter.mpr ⟨mem_univ i, (Finset.mem_filter.mp hi).right.left⟩)
            (by change codeWordWeight z ≤ _; omega)
        intro i hiT
        have hzi : i ∈ univ.filter fun k : Fin n => z k ≠ 0 := by simp [z, hiT]
        rw [← hinter_eq] at hzi
        exact Finset.mem_filter.mpr ⟨mem_univ i, (Finset.mem_filter.mp hzi).right.right⟩
      refine ⟨supp c, ⟨Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC0, hwc⟩, rfl⟩, hTsub⟩, ?_⟩
      rintro B ⟨hB, hTB⟩
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hB
      rcases Finset.mem_filter.mp hc₂ with ⟨hc₂C0, hwc₂⟩
      by_contra hne
      have hcne : c₂ ≠ c := fun h => hne (by rw [h])
      have hmin2 := minDist_of_isPerfectCode hC0_perf hc₂C0 hcC0 hcne
      have hadd := codeWordWeight_add_zmod2 c₂ c
      have hdz := codeWordDist_zmod2_eq_weight_add c₂ c
      have hinter : e + 1 ≤ (univ.filter fun i : Fin n => c₂ i ≠ 0 ∧ c i ≠ 0).card := by
        rw [← hTcard]
        exact Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨mem_univ i,
            (Finset.mem_filter.mp (hTB hi)).right, (Finset.mem_filter.mp (hTsub hi)).right⟩
      omega
  obtain ⟨E, _, hEcard⟩ := Finset.exists_subset_card_eq
    (show e ≤ (univ : Finset (Fin n)).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let ℋ : Finset (Finset (Fin n)) := W.filter fun B => E ⊆ B
  have hpart : univ \ E = ℋ.biUnion fun B => B \ E := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, ℋ, mem_filter]
    constructor
    · intro hxE
      have hcard_ins : (insert x E).card = e + 1 := by
        rw [Finset.card_insert_of_notMem hxE, hEcard]
      obtain ⟨B, ⟨hBW, hsub⟩, _⟩ := hS.right (insert x E) hcard_ins
      exact ⟨B, ⟨hBW, (Finset.subset_insert x E).trans hsub⟩,
        hsub (Finset.mem_insert_self x E), hxE⟩
    · rintro ⟨_, _, _, hxE⟩; exact hxE
  have hdisj : Set.PairwiseDisjoint (ℋ : Set (Finset (Fin n))) (fun B => B \ E) := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_sdiff.mp hx₁ with ⟨hxB₁, hxE⟩
    rcases Finset.mem_sdiff.mp hx₂ with ⟨hxB₂, _⟩
    have hcard_ins : (insert x E).card = e + 1 := by
      rw [Finset.card_insert_of_notMem hxE, hEcard]
    obtain ⟨B, _, huniq⟩ := hS.right (insert x E) hcard_ins
    have h1 := Finset.mem_filter.mp hB₁
    have h2 := Finset.mem_filter.mp hB₂
    exact hne ((huniq B₁ ⟨h1.left, Finset.insert_subset hxB₁ h1.right⟩).trans
      (huniq B₂ ⟨h2.left, Finset.insert_subset hxB₂ h2.right⟩).symm)
  have hcard_eq : n - e = ℋ.card * (e + 1) := by
    have h1 : (univ \ E).card = n - e := by
      rw [Finset.card_sdiff_of_subset (subset_univ E), Finset.card_univ, Fintype.card_fin, hEcard]
    rw [← h1, hpart, Finset.card_biUnion hdisj]
    have hterm : ∀ B ∈ ℋ, (B \ E).card = e + 1 := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBW, hEB⟩
      rw [Finset.card_sdiff_of_subset hEB, hS.left B hBW, hEcard]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  refine ⟨ℋ.card + 1, ?_⟩
  have : n + 1 = (n - e) + (e + 1) := by omega
  rw [this, hcard_eq]
  ring

private lemma monicKraw_two_symm (m j : ℕ) (y : ℚ) :
    (monicKraw 2 m j).eval ((m : ℚ) - y) = (-1 : ℚ) ^ j * (monicKraw 2 m j).eval y := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp [monicKraw_zero]
    | succ j =>
      cases j with
      | zero =>
        rw [monicKraw_one (by omega) m]
        unfold muK
        simp; ring
      | succ j =>
        rw [monicKraw_three_term (by omega) m j]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        rw [ih (j + 1) (by omega), ih j (by omega)]
        have hmu : muK 2 m (j + 1) = (m : ℚ) / 2 := by unfold muK; ring
        rw [hmu, pow_succ (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j]
        ring

private lemma binary_lloyd_roots_symm {n e : ℕ} (he : 1 ≤ e) (hen : e ≤ n) {x : Fin e → ℕ}
    (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hroot_iff : ∀ r : ℚ, (lloydPoly 2 (m + 1) e).eval r = 0 ↔ ∃ i : Fin e, (x i : ℚ) = r := by
    intro r
    have hev := congr_arg (Polynomial.eval r) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod] at hev
    have hL : (-1 : ℚ) ^ e * (e.factorial : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero e (by norm_num)) (by positivity)
    have hR : (2 : ℚ) ^ e ≠ 0 := by positivity
    constructor
    · intro h0
      rw [h0, mul_zero] at hev
      have hp0 := (mul_eq_zero.mp hev.symm).resolve_left hR
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      have hp0 : ∏ j : Fin e, (Polynomial.X - Polynomial.C (x j : ℚ)).eval (x i : ℚ) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp)
      rw [hp0, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left hL
  have hsymm_root : ∀ i : Fin e, ∃ j : Fin e, (x j : ℚ) = ((m + 2 : ℕ) : ℚ) - (x i : ℚ) := by
    intro i
    apply (hroot_iff _).mp
    have hi0 : (lloydPoly 2 (m + 1) e).eval (x i : ℚ) = 0 := (hroot_iff _).mpr ⟨i, rfl⟩
    rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hi0 ⊢
    have hmon0 : (monicKraw 2 m e).eval ((x i : ℚ) - 1) = 0 := by
      unfold monicKraw
      rw [Polynomial.eval_mul, hi0, mul_zero]
    have hsym := monicKraw_two_symm m e ((x i : ℚ) - 1)
    rw [hmon0, mul_zero] at hsym
    have heq_arg : ((m + 2 : ℕ) : ℚ) - (x i : ℚ) - 1 = (m : ℚ) - ((x i : ℚ) - 1) := by
      push_cast; ring
    rw [heq_arg]
    unfold monicKraw at hsym
    rw [Polynomial.eval_mul, Polynomial.eval_C] at hsym
    have hc_ne : (-1 : ℚ) ^ e * (e.factorial : ℚ) * ((2 : ℚ) ^ e)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero e (by norm_num)) (by positivity))
        (inv_ne_zero (by positivity))
    exact (mul_eq_zero.mp hsym).resolve_left hc_ne
  obtain ⟨j₁, hj₁⟩ := hsymm_root ⟨0, by omega⟩
  obtain ⟨j₂, hj₂⟩ := hsymm_root ⟨e - 1, by omega⟩
  have hle1 : (x j₁ : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ) := by
    exact_mod_cast (fin_strictMono_ends he hx_mono j₁).right
  have hle2 : (x ⟨0, by omega⟩ : ℚ) ≤ (x j₂ : ℚ) := by
    exact_mod_cast (fin_strictMono_ends he hx_mono j₂).left
  have hq_eq : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = ((m + 2 : ℕ) : ℚ) := by
    linarith
  exact_mod_cast hq_eq

private lemma binary_krawtchouk_diff_eq {m y e : ℕ} (hy1 : 1 ≤ y) (hym : y + 1 ≤ m) (hem : e ≤ m) :
    ((m - y : ℕ) : ℚ) * (krawtchoukPoly 2 m e).eval ((y + 1 : ℕ) : ℚ) +
      (y : ℚ) * (krawtchoukPoly 2 m e).eval ((y - 1 : ℕ) : ℚ) =
      ((m : ℚ) - 2 * (e : ℚ)) * (krawtchoukPoly 2 m e).eval (y : ℚ) := by
  let G : ℕ → Polynomial ℚ := fun w => (1 + Polynomial.X) ^ (m - w) * (1 - Polynomial.X) ^ w
  have hG_coeff : ∀ w ≤ m, (G w).coeff e = (krawtchoukPoly 2 m e).eval (w : ℚ) := by
    intro w hw
    have hgf := krawtchoukPoly_genfun_X 2 m w hw
    have hG_eq : G w = ∑ k ∈ range (m + 1),
        Polynomial.C ((krawtchoukPoly 2 m k).eval (w : ℚ)) * Polynomial.X ^ k := by
      rw [hgf]
      simp only [G, Nat.cast_ofNat, show (2 : ℚ) - 1 = 1 by norm_num, map_one, one_mul]
    rw [hG_eq, poly_coeff_sum, Finset.sum_eq_single e]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro k _ hne
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hem)) h
  have hdiff_poly :
      Polynomial.C ((m - y : ℕ) : ℚ) * G (y + 1) + Polynomial.C (y : ℚ) * G (y - 1) =
        Polynomial.C (m : ℚ) * G y - 2 * Polynomial.X * Polynomial.derivative (G y) := by
    have hder : Polynomial.derivative (G y) =
        Polynomial.C ((m - y : ℕ) : ℚ) * (1 + Polynomial.X) ^ (m - y - 1) * (1 - Polynomial.X) ^ y -
        Polynomial.C (y : ℚ) * (1 + Polynomial.X) ^ (m - y) * (1 - Polynomial.X) ^ (y - 1) := by
      unfold G
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
      have hd1 : Polynomial.derivative (1 + Polynomial.X : Polynomial ℚ) = 1 := by simp
      have hd2 : Polynomial.derivative (1 - Polynomial.X : Polynomial ℚ) = -1 := by simp
      rw [hd1, hd2]
      simp only [Polynomial.C_eq_natCast]
      ring
    rw [hder]
    unfold G
    have hsub1 : m - (y + 1) = m - y - 1 := by omega
    have hpA1 : (1 + Polynomial.X : Polynomial ℚ) ^ (m - y) =
        (1 + Polynomial.X) ^ (m - y - 1) * (1 + Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpA2 : (1 + Polynomial.X : Polynomial ℚ) ^ (m - (y - 1)) =
        (1 + Polynomial.X) ^ (m - y - 1) * (1 + Polynomial.X) ^ 2 := by
      rw [← pow_add, show m - y - 1 + 2 = m - (y - 1) by omega]
    have hpB1 : (1 - Polynomial.X : Polynomial ℚ) ^ y =
        (1 - Polynomial.X) ^ (y - 1) * (1 - Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel hy1]
    have hpB2 : (1 - Polynomial.X : Polynomial ℚ) ^ (y + 1) =
        (1 - Polynomial.X) ^ (y - 1) * (1 - Polynomial.X) ^ 2 := by
      rw [← pow_add, show y - 1 + 2 = y + 1 by omega]
    have hcast_m : Polynomial.C (m : ℚ) =
        Polynomial.C ((m - y : ℕ) : ℚ) + Polynomial.C (y : ℚ) := by
      rw [← map_add, Nat.cast_sub (by omega)]; congr 1; ring
    rw [hsub1, hpA1, hpA2, hpB1, hpB2, hcast_m]
    ring
  have hc := congr_arg (fun P : Polynomial ℚ => P.coeff e) hdiff_poly
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    hG_coeff (y + 1) hym, hG_coeff (y - 1) (by omega), hG_coeff y (by omega)] at hc
  have hXder : (2 * Polynomial.X * Polynomial.derivative (G y)).coeff e =
      2 * (e : ℚ) * (G y).coeff e := by
    rw [mul_assoc, show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul]
    cases e with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring
  rw [hXder, hG_coeff y (by omega)] at hc
  linarith

private lemma sum_fin_lt_succ (k : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin (k + 1), ∑ j ∈ univ.filter (fun j : Fin (k + 1) => i.val < j.val),
      f (j.val - i.val) =
    (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val), f (j.val - i.val)) +
    ∑ t ∈ range k, f (t + 1) := by
  have hsplit : ∑ i : Fin (k + 1), ∑ j ∈ univ.filter (fun j : Fin (k + 1) => i.val < j.val),
      f (j.val - i.val) =
      (∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val), f (j.val - i.val)) +
      ∑ i : Fin k, f (k - i.val) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j ∈ univ.filter (fun j : Fin (k + 1) => (Fin.last k).val < j.val),
        f (j.val - (Fin.last k).val) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 := (Finset.mem_filter.mp hj).right
      have h2 := j.isLt; simp only [Fin.val_last] at h1; omega
    rw [hlast, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc]
    have hfilt : (univ.filter fun j : Fin (k + 1) => i.val < j.val) =
        insert (Fin.last k)
          ((univ.filter fun j : Fin k => i.val < j.val).image Fin.castSucc) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
      constructor
      · intro hij
        have hjlt := j.isLt
        by_cases hj : j.val = k
        · exact Or.inl (Fin.ext hj)
        · exact Or.inr ⟨⟨j.val, by omega⟩, hij, Fin.ext rfl⟩
      · rintro (rfl | ⟨j', hj', rfl⟩)
        · exact i.isLt
        · exact hj'
    have hnotmem : Fin.last k ∉
        (univ.filter fun j : Fin k => i.val < j.val).image Fin.castSucc := by
      intro hm
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hm
      have := congr_arg Fin.val hj'; dsimp at this; omega
    rw [hfilt, Finset.sum_insert hnotmem,
      Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective k h), add_comm]
    rfl
  rw [hsplit]
  congr 1
  refine Finset.sum_bij (fun i _ => k - 1 - i.val) ?_ ?_ ?_ ?_
  · intro i _; have := i.isLt; exact Finset.mem_range.mpr (by omega)
  · intro a _ b _ h; have := a.isLt; have := b.isLt; ext; omega
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    exact ⟨⟨k - 1 - t, by omega⟩, mem_univ _, by dsimp only; omega⟩
  · intro i _; have := i.isLt; congr 1; omega

private lemma binary_pair_sum_d2 (k : ℕ) :
    12 * ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val),
      (j.val - i.val) ^ 2 = k ^ 2 * (k ^ 2 - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsq_sum : ∀ r : ℕ, 6 * ∑ i ∈ range r, (i + 1) ^ 2 = r * (r + 1) * (2 * r + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr => rw [Finset.sum_range_succ, mul_add, ihr]; ring
    rw [sum_fin_lt_succ k (fun d => d ^ 2), mul_add, ih]
    have h6 := hsq_sum k
    cases k with
    | zero => simp
    | succ r =>
      have h1 : 1 ≤ (r + 1) ^ 2 := by nlinarith
      have h2 : 1 ≤ (r + 2) ^ 2 := by nlinarith
      zify [h1, h2] at h6 ⊢
      nlinarith

private lemma binary_pair_sum_gap3_lb (k : ℕ) (hk : 1 ≤ k) :
    12 * ∑ i : Fin k, ∑ j ∈ univ.filter (fun j : Fin k => i.val < j.val),
      (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) +
      (k - 1) * (16 * k ^ 2 + 8 * k) =
    (k - 1) * (16 * k ^ 3 + 60) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hih := ih (by omega)
      have htail : 3 * ∑ t ∈ range (r + 1),
          (if t + 1 = 1 then 9 else (4 * (t + 1) - 2) ^ 2) =
          16 * (r + 1) ^ 3 - 4 * (r + 1) + 15 := by
        have hgen : ∀ s : ℕ, 3 * ∑ t ∈ range (s + 1),
            (if t + 1 = 1 then 9 else (4 * (t + 1) - 2) ^ 2) =
            16 * (s + 1) ^ 3 - 4 * (s + 1) + 15 := by
          intro s
          induction s with
          | zero => decide
          | succ s ihs =>
            rw [Finset.sum_range_succ, mul_add, ihs]
            have hne : ¬ s + 1 + 1 = 1 := by omega
            simp only [hne, ite_false]
            have hsub : 4 * (s + 1 + 1) - 2 = 4 * s + 6 := by omega
            rw [hsub]
            have hle1 : 4 * (s + 1) ≤ 16 * (s + 1) ^ 3 := by
              have : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by decide) _; omega
            have hle2 : 4 * (s + 2) ≤ 16 * (s + 2) ^ 3 := by
              have : s + 2 ≤ (s + 2) ^ 3 := Nat.le_self_pow (by decide) _; omega
            zify [hle1, hle2]
            ring
        exact hgen r
      rw [sum_fin_lt_succ (r + 1) (fun d => if d = 1 then 9 else (4 * d - 2) ^ 2), mul_add]
      have h1 : 12 * ∑ t ∈ range (r + 1),
          (if t + 1 = 1 then 9 else (4 * (t + 1) - 2) ^ 2) =
          4 * (16 * (r + 1) ^ 3 - 4 * (r + 1) + 15) := by omega
      rw [h1]
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hler : 4 * (r + 1) ≤ 16 * (r + 1) ^ 3 := by
        have : r + 1 ≤ (r + 1) ^ 3 := Nat.le_self_pow (by decide) _; omega
      zify [hler] at hih ⊢
      linarith

private lemma binary_roots_var_pair_sum {m e : ℕ} (he : 2 ≤ e) (hm : 2 * e + 1 ≤ m)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 (m + 1) e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
      (x j - x i) ^ 2 = e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) := by
  have hvar := (lloyd_roots_vieta_and_var (by omega : 2 ≤ 2) he (by omega) hsplit).right
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have he0 : (e : ℚ) ≠ 0 := by positivity
  have hsum_mu : (e : ℚ) * μ = ∑ i : Fin e, (x i : ℚ) := mul_div_cancel₀ _ he0
  have hlagrange :
      2 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
    have hL : ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        (∑ i : Fin e, (x i : ℚ) ^ 2) - (e : ℚ) * μ ^ 2 := by
      have h1 : ∀ i : Fin e, ((x i : ℚ) - μ) ^ 2 = (x i : ℚ) ^ 2 - 2 * μ * (x i : ℚ) + μ ^ 2 :=
        fun i => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hsum_mu]
      ring
    have hR : ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        2 * (e : ℚ) * (∑ i : Fin e, (x i : ℚ) ^ 2) - 2 * (∑ i : Fin e, (x i : ℚ)) ^ 2 := by
      have h1 : ∀ i j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
          (x j : ℚ) ^ 2 - 2 * (x j : ℚ) * (x i : ℚ) + (x i : ℚ) ^ 2 := fun i j => by ring
      simp_rw [h1]
      have hinner : ∀ i : Fin e,
          ∑ j : Fin e, ((x j : ℚ) ^ 2 - 2 * (x j : ℚ) * (x i : ℚ) + (x i : ℚ) ^ 2) =
          (∑ j : Fin e, (x j : ℚ) ^ 2) - 2 * (x i : ℚ) * (∑ j : Fin e, (x j : ℚ)) +
            (e : ℚ) * (x i : ℚ) ^ 2 := by
        intro i
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 2
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hL, hR, ← hsum_mu]; ring
  have hpair_symm :
      ∑ i : Fin e, ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        2 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
    have hsplit_j : ∀ i : Fin e,
        ∑ j : Fin e, ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        (∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val), ((x j : ℚ) - (x i : ℚ)) ^ 2) +
        (∑ j ∈ univ.filter (fun j : Fin e => j.val < i.val), ((x j : ℚ) - (x i : ℚ)) ^ 2) := by
      intro i
      rw [← Finset.sum_union]
      · symm
        refine Finset.sum_subset (subset_univ _) fun j _ hnot => ?_
        simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hnot
        have hij : j = i := Fin.ext (by omega)
        simp [hij]
      · rw [Finset.disjoint_left]
        intro j h1 h2
        have a := (Finset.mem_filter.mp h1).right
        have b := (Finset.mem_filter.mp h2).right
        omega
    simp_rw [hsplit_j, Finset.sum_add_distrib]
    have hflip : ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => j.val < i.val),
        ((x j : ℚ) - (x i : ℚ)) ^ 2 =
        ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hflip]; ring
  have hcast_L : ((12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
      (x j - x i) ^ 2 : ℕ) : ℚ) =
      12 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have hsq : ∀ i : Fin e, ∀ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
        ((x j - x i : ℕ) : ℚ) ^ 2 = ((x j : ℚ) - (x i : ℚ)) ^ 2 := by
      intro i j hj
      have hlt : i < j := (Finset.mem_filter.mp hj).right
      rw [Nat.cast_sub (hx_mono.monotone hlt.le)]
    push_cast
    have hsum_eq : ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
        ((x j - x i : ℕ) : ℚ) ^ 2 =
        ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          ((x j : ℚ) - (x i : ℚ)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hsq i j hj
    rw [hsum_eq]
    linarith [hlagrange, hpair_symm]
  have hcast_R : ((e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) : ℕ) : ℚ) =
      12 * (e : ℚ) * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have h1 : 1 ≤ e := by omega
    have h2 : 2 * e ≤ 3 * (m + 1) := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have hv4 : 48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
        (e : ℚ) * ((e : ℚ) - 1) * (12 * ((m : ℚ) + 1 - (e : ℚ)) + 4 * ((e : ℚ) + 1)) := by
      have hv' := hvar
      push_cast at hv'
      linarith
    nlinarith [hv4]
  exact_mod_cast (hcast_L.trans hcast_R.symm)

private lemma card_fin_filter_Ico {n a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun k : Fin n => a ≤ k.val ∧ k.val < b).card = b - a := by
  have hbij : (univ.filter fun k : Fin n => a ≤ k.val ∧ k.val < b).card = (Ico a b).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).right
    · intro u _ v _ h; exact Fin.ext h
    · intro t ht
      rcases Finset.mem_Ico.mp ht with ⟨ht1, ht2⟩
      exact ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, ht1, ht2⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma binary_roots_gaps_and_n_ge {n e : ℕ} (he : 4 ≤ e) (hn : 2 * e + 2 ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_rng : ∀ i : Fin e, 1 ≤ x i ∧ x i ≤ n)
    (hx_root : ∀ i : Fin e, (lloydPoly 2 n e).eval (x i : ℚ) = 0)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    6 * e + 5 ≤ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_ge : 2 * e + 1 ≤ m := by omega
  have hKe_root : ∀ i : Fin e, (krawtchoukPoly 2 m e).eval (((x i - 1 : ℕ) : ℚ)) = 0 := by
    intro i
    have h0 := hx_root i
    rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at h0
    rw [Nat.cast_sub (hx_rng i).left, Nat.cast_one]
    exact h0
  have hKe_zero_ne : (krawtchoukPoly 2 m e).eval 0 ≠ 0 := by
    rw [krawtchoukPoly_eval_zero]
    have hpos : 0 < m.choose e := Nat.choose_pos (by omega)
    positivity
  have hy_ge1 : ∀ i : Fin e, 1 ≤ x i - 1 := by
    intro i
    by_contra hlt
    have h0 : x i - 1 = 0 := by omega
    have hr := hKe_root i
    rw [h0, Nat.cast_zero] at hr
    exact hKe_zero_ne hr
  have hy_le : ∀ i : Fin e, x i - 1 ≤ m - 1 := by
    intro i
    have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
    have h0_ge2 : 2 ≤ x ⟨0, by omega⟩ := by have := hy_ge1 ⟨0, by omega⟩; omega
    have hi_le := (fin_strictMono_ends (by omega) hx_mono i).right
    omega
  have hno_gap1 : ∀ a : ℕ, a + 1 ≤ m →
      (krawtchoukPoly 2 m e).eval (a : ℚ) = 0 →
      (krawtchoukPoly 2 m e).eval ((a + 1 : ℕ) : ℚ) = 0 → False := by
    intro a
    induction a with
    | zero =>
      intro _ h0 _
      rw [Nat.cast_zero] at h0
      exact hKe_zero_ne h0
    | succ a ih =>
      intro ham h1 h2
      have hde := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e)
        (by omega) ham (by omega)
      rw [h1, h2, mul_zero, zero_add, mul_zero] at hde
      have ha1_ne : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h0 : (krawtchoukPoly 2 m e).eval (a : ℚ) = 0 := by
        simpa using (mul_eq_zero.mp hde).resolve_left ha1_ne
      exact ih (by omega) h0 h1
  have hno_gap2 : ∀ a : ℕ, a + 2 ≤ m →
      (krawtchoukPoly 2 m e).eval (a : ℚ) = 0 →
      (krawtchoukPoly 2 m e).eval ((a + 2 : ℕ) : ℚ) = 0 → False := by
    intro a ham h0 h2
    have hde := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e)
      (by omega) (by omega) (by omega)
    rw [show a + 1 + 1 = a + 2 by omega, show a + 1 - 1 = a by omega,
      h0, h2, mul_zero, mul_zero, add_zero] at hde
    have hm2e : ((m : ℚ) - 2 * (e : ℚ)) ≠ 0 := by
      have : (2 * e : ℚ) < (m : ℚ) := by exact_mod_cast (show 2 * e < m by omega)
      linarith
    have h1 : (krawtchoukPoly 2 m e).eval ((a + 1 : ℕ) : ℚ) = 0 :=
      (mul_eq_zero.mp hde.symm).resolve_left hm2e
    exact hno_gap1 a (by omega) h0 h1
  have hgap3_quad : ∀ a : ℕ, a + 3 ≤ m →
      (krawtchoukPoly 2 m e).eval (a : ℚ) = 0 →
      (krawtchoukPoly 2 m e).eval ((a + 3 : ℕ) : ℚ) = 0 →
      (m - (a + 1)) * (a + 2) = (m - 2 * e) ^ 2 := by
    intro a ham h0 h3
    have hd1 := binary_krawtchouk_diff_eq (m := m) (y := a + 1) (e := e)
      (by omega) (by omega) (by omega)
    have hd2 := binary_krawtchouk_diff_eq (m := m) (y := a + 2) (e := e)
      (by omega) (by omega) (by omega)
    rw [show a + 1 - 1 = a by omega, show a + 1 + 1 = a + 2 by omega, h0, mul_zero, add_zero] at hd1
    rw [show a + 2 + 1 = a + 3 by omega, show a + 2 - 1 = a + 1 by omega, h3, mul_zero,
      zero_add] at hd2
    have hne1 : (krawtchoukPoly 2 m e).eval ((a + 1 : ℕ) : ℚ) ≠ 0 :=
      fun h => hno_gap1 a (by omega) h0 h
    have hne2 : (krawtchoukPoly 2 m e).eval ((a + 2 : ℕ) : ℚ) ≠ 0 :=
      fun h => hno_gap1 (a + 2) ham h h3
    have hprod_eq :
        (((m - (a + 1) : ℕ) : ℚ) * ((a + 2 : ℕ) : ℚ)) *
          ((krawtchoukPoly 2 m e).eval ((a + 1 : ℕ) : ℚ) *
            (krawtchoukPoly 2 m e).eval ((a + 2 : ℕ) : ℚ)) =
        (((m : ℚ) - 2 * (e : ℚ)) ^ 2) *
          ((krawtchoukPoly 2 m e).eval ((a + 1 : ℕ) : ℚ) *
            (krawtchoukPoly 2 m e).eval ((a + 2 : ℕ) : ℚ)) := by
      have hm12 := congr_arg₂ (· * ·) hd1 hd2
      linarith [hm12]
    have hq_eq : ((m - (a + 1) : ℕ) : ℚ) * ((a + 2 : ℕ) : ℚ) = ((m : ℚ) - 2 * (e : ℚ)) ^ 2 :=
      mul_right_cancel₀ (mul_ne_zero hne1 hne2) hprod_eq
    have hcast : (((m - (a + 1)) * (a + 2) : ℕ) : ℚ) = (((m - 2 * e) ^ 2 : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 2 * e ≤ m by omega),
        Nat.cast_mul, Nat.cast_ofNat]
      exact hq_eq
    exact_mod_cast hcast
  have hgap_ge3 : ∀ k : Fin (e - 1),
      3 ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ := by
    intro k
    have hklt := k.isLt
    let i1 : Fin e := ⟨k.val, by omega⟩
    let i2 : Fin e := ⟨k.val + 1, by omega⟩
    have hlt : x i1 < x i2 := hx_mono (show i1 < i2 by change k.val < k.val + 1; omega)
    have h1 := hy_ge1 i1
    have h2 := hy_le i2
    change 3 ≤ x i2 - x i1
    by_contra hsmall
    have h12 : x i2 - x i1 = 1 ∨ x i2 - x i1 = 2 := by omega
    rcases h12 with hg1 | hg2
    · have heq : x i2 - 1 = (x i1 - 1) + 1 := by omega
      exact hno_gap1 (x i1 - 1) (by omega) (hKe_root i1) (heq ▸ hKe_root i2)
    · have heq : x i2 - 1 = (x i1 - 1) + 2 := by omega
      exact hno_gap2 (x i1 - 1) (by omega) (hKe_root i1) (heq ▸ hKe_root i2)
  have he_var_nat := binary_roots_var_pair_sum (by omega) hm_ge hx_mono hsplit
  by_cases hn_big : 4 * e + 3 ≤ m + 1
  · have hgap4 : ∀ k : Fin (e - 1),
        4 ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ := by
      intro k
      have hklt := k.isLt
      have hg3 := hgap_ge3 k
      by_contra hlt
      have heq3 : x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3 := by omega
      let a := x ⟨k.val, by omega⟩ - 1
      have ha3 : x ⟨k.val + 1, by omega⟩ - 1 = a + 3 := by
        have := hy_ge1 ⟨k.val, by omega⟩; omega
      have hq3 := hgap3_quad a (by have := hy_le ⟨k.val + 1, by omega⟩; omega)
        (hKe_root ⟨k.val, by omega⟩) (ha3 ▸ hKe_root ⟨k.val + 1, by omega⟩)
      have ham : 4 * (m - (a + 1)) * (a + 2) ≤ (m + 1) ^ 2 := by
        have hsum : (m - (a + 1)) + (a + 2) = m + 1 := by
          have := hy_le ⟨k.val + 1, by omega⟩; omega
        have hsum_z : ((m - (a + 1) : ℕ) : ℤ) + ((a + 2 : ℕ) : ℤ) = (m : ℤ) + 1 := by
          exact_mod_cast hsum
        have hsq_z : (4 : ℤ) * ((m - (a + 1) : ℕ) : ℤ) * ((a + 2 : ℕ) : ℤ) ≤
            ((m : ℤ) + 1) ^ 2 := by
          nlinarith [sq_nonneg (((m - (a + 1) : ℕ) : ℤ) - ((a + 2 : ℕ) : ℤ)), hsum_z]
        exact_mod_cast hsq_z
      have hbig : (m + 1) ^ 2 < 4 * (m - 2 * e) ^ 2 := by
        zify [show 2 * e ≤ m by omega]; nlinarith
      nlinarith
    have hdiff_ge4 : ∀ i j : Fin e, i.val < j.val → 4 * (j.val - i.val) ≤ x j - x i := by
      intro i j hij
      obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
      induction d generalizing j with
      | zero => omega
      | succ d ih =>
        have hjlt := j.isLt
        by_cases hd0 : d = 0
        · subst hd0
          have hg := hgap4 ⟨i.val, by omega⟩
          have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext hd
          have hi_eq : (⟨i.val, by omega⟩ : Fin e) = i := Fin.ext rfl
          have hg' : 4 ≤ x ⟨i.val + 1, by omega⟩ - x i := by
            simpa only [hi_eq] using hg
          rw [hj_eq]
          change 4 * (i.val + 1 - i.val) ≤ x ⟨i.val + 1, by omega⟩ - x i
          omega
        · let jp : Fin e := ⟨i.val + d, by omega⟩
          have hih := ih jp (by change i.val < i.val + d; omega) rfl
          have hg := hgap4 ⟨i.val + d, by omega⟩
          have hj_eq : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext hd
          have hmono1 : x i ≤ x jp :=
            hx_mono.monotone (show i ≤ jp by change i.val ≤ i.val + d; omega)
          have hmono2 : x jp ≤ x j :=
            hx_mono.monotone (show jp ≤ j by change i.val + d ≤ j.val; omega)
          rw [hj_eq] at hmono2 ⊢
          have hg' : 4 ≤ x ⟨i.val + d + 1, by omega⟩ - x jp := hg
          have hih' : 4 * (i.val + d - i.val) ≤ x jp - x i := hih
          change 4 * (i.val + d + 1 - i.val) ≤ x ⟨i.val + d + 1, by omega⟩ - x i
          omega
    have hlb_sum : 16 * (e ^ 2 * (e ^ 2 - 1)) ≤
        12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val), (x j - x i) ^ 2 := by
      rw [← binary_pair_sum_d2 e, mul_left_comm 16 12, Finset.mul_sum]
      refine Nat.mul_le_mul_left 12 (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i.val < j.val := (Finset.mem_filter.mp hj).right
      have hd4 := hdiff_ge4 i j hij
      have hsq : (4 * (j.val - i.val)) ^ 2 ≤ (x j - x i) ^ 2 := Nat.pow_le_pow_left hd4 2
      linarith [show (4 * (j.val - i.val)) ^ 2 = 16 * (j.val - i.val) ^ 2 by ring]
    rw [he_var_nat] at hlb_sum
    have h1 : 1 ≤ e := by omega
    have h2 : 1 ≤ e ^ 2 := by nlinarith
    have h3 : 2 * e ≤ 3 * (m + 1) := by omega
    zify [h1, h2, h3] at hlb_sum
    have he_pos : (0 : ℤ) < (e : ℤ) ^ 2 * ((e : ℤ) - 1) := by nlinarith
    nlinarith
  · exfalso
    have hn_le : m + 1 ≤ 4 * e + 2 := by omega
    let B3 : Finset (Fin (e - 1)) :=
      univ.filter fun k => x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ = 3
    have hB3_le2 : B3.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ B3.card := by omega
      obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ :
          ∃ k₁ ∈ B3, ∃ k₂ ∈ B3, ∃ k₃ ∈ B3, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
        obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < B3.card)
        have h2c : 2 ≤ (B3.erase k₁).card := by rw [Finset.card_erase_of_mem hk₁]; omega
        obtain ⟨k₂, hk₂'⟩ := Finset.card_pos.mp (by omega : 0 < (B3.erase k₁).card)
        rcases Finset.mem_erase.mp hk₂' with ⟨h21, hk₂⟩
        have h1c : 1 ≤ ((B3.erase k₁).erase k₂).card := by
          rw [Finset.card_erase_of_mem hk₂']; omega
        obtain ⟨k₃, hk₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((B3.erase k₁).erase k₂).card)
        rcases Finset.mem_erase.mp hk₃' with ⟨h32, hk₃''⟩
        rcases Finset.mem_erase.mp hk₃'' with ⟨h31, hk₃⟩
        exact ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h21.symm, h31.symm, h32.symm⟩
      have hq_k : ∀ k ∈ B3,
          let a := x ⟨k.val, by omega⟩ - 1
          (m - (a + 1)) * (a + 2) = (m - 2 * e) ^ 2 := by
        intro k hk
        have heq3 := (Finset.mem_filter.mp hk).right
        have ha3 : x ⟨k.val + 1, by omega⟩ - 1 = (x ⟨k.val, by omega⟩ - 1) + 3 := by
          have := hy_ge1 ⟨k.val, by omega⟩; omega
        exact hgap3_quad (x ⟨k.val, by omega⟩ - 1)
          (by have := hy_le ⟨k.val + 1, by omega⟩; omega)
          (hKe_root ⟨k.val, by omega⟩) (ha3 ▸ hKe_root ⟨k.val + 1, by omega⟩)
      set a₁ := x ⟨k₁.val, by omega⟩ - 1
      set a₂ := x ⟨k₂.val, by omega⟩ - 1
      set a₃ := x ⟨k₃.val, by omega⟩ - 1
      have hq1 := hq_k k₁ hk₁
      have hq2 := hq_k k₂ hk₂
      have hq3 := hq_k k₃ hk₃
      have hsum_pair : ∀ {u v : ℕ}, u ≠ v → u + 1 ≤ m → v + 1 ≤ m →
          (m - (u + 1)) * (u + 2) = (m - (v + 1)) * (v + 2) → u + v + 3 = m := by
        intro u v huv hum hvm heq
        zify [hum, hvm] at heq ⊢
        have hfac : ((u : ℤ) - (v : ℤ)) * ((m : ℤ) - (u : ℤ) - (v : ℤ) - 3) = 0 := by linarith
        have hne : (u : ℤ) - (v : ℤ) ≠ 0 := by intro h; apply huv; omega
        linarith [(mul_eq_zero.mp hfac).resolve_left hne]
      have ha_ne : ∀ {u v : Fin (e - 1)}, u ≠ v →
          x ⟨u.val, by omega⟩ - 1 ≠ x ⟨v.val, by omega⟩ - 1 := by
        intro u v huv h
        have hxe : x ⟨u.val, by omega⟩ = x ⟨v.val, by omega⟩ := by
          have := hy_ge1 ⟨u.val, by omega⟩; have := hy_ge1 ⟨v.val, by omega⟩; omega
        exact huv (Fin.ext (congr_arg (Fin.val (n := e)) (hx_mono.injective hxe)))
      have ha12 : a₁ ≠ a₂ := ha_ne h12
      have ha13 : a₁ ≠ a₃ := ha_ne h13
      have ha23 : a₂ ≠ a₃ := ha_ne h23
      have hs12 := hsum_pair ha12 (by have := hy_le ⟨k₁.val, by omega⟩; omega)
        (by have := hy_le ⟨k₂.val, by omega⟩; omega) (hq1.trans hq2.symm)
      have hs13 := hsum_pair ha13 (by have := hy_le ⟨k₁.val, by omega⟩; omega)
        (by have := hy_le ⟨k₃.val, by omega⟩; omega) (hq1.trans hq3.symm)
      exact ha23 (by omega)
    have hdiff_lb : ∀ i j : Fin e, i.val < j.val →
        (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) ≤ (x j - x i) ^ 2 := by
      intro i j hij
      have hilt := i.isLt
      have hjlt := j.isLt
      by_cases h1 : j.val - i.val = 1
      · simp only [h1, ite_true]
        have hg := hgap_ge3 ⟨i.val, by omega⟩
        have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext (show j.val = i.val + 1 by omega)
        have hi_eq : (⟨i.val, by omega⟩ : Fin e) = i := Fin.ext rfl
        have hg' : 3 ≤ x ⟨i.val + 1, by omega⟩ - x i := by simpa only [hi_eq] using hg
        have hsq : 3 ^ 2 ≤ (x ⟨i.val + 1, by omega⟩ - x i) ^ 2 := Nat.pow_le_pow_left hg' 2
        rw [hj_eq]
        simpa using hsq
      · simp only [h1, ite_false]
        let seg : Finset (Fin (e - 1)) :=
          univ.filter fun k => i.val ≤ k.val ∧ k.val < j.val
        have hseg_card : seg.card = j.val - i.val := card_fin_filter_Ico (by omega)
        have htel : ∑ k ∈ seg, (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) = x j - x i := by
          have hgen : ∀ (d : ℕ) (hd : i.val + d < e),
              ∑ k ∈ (univ.filter fun k : Fin (e - 1) => i.val ≤ k.val ∧ k.val < i.val + d),
                (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) =
              x ⟨i.val + d, hd⟩ - x i := by
            intro d
            induction d with
            | zero =>
              intro hd
              have hempty : (univ.filter fun k : Fin (e - 1) =>
                  i.val ≤ k.val ∧ k.val < i.val + 0) = ∅ := by
                ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
              rw [hempty, Finset.sum_empty]
              have : (⟨i.val + 0, hd⟩ : Fin e) = i := Fin.ext (show i.val + 0 = i.val by omega)
              rw [this, Nat.sub_self]
            | succ d ih =>
              intro hlt_e
              let s1 : Finset (Fin (e - 1)) :=
                univ.filter fun k => i.val ≤ k.val ∧ k.val < i.val + d
              let s2 : Finset (Fin (e - 1)) :=
                univ.filter fun k => i.val ≤ k.val ∧ k.val < i.val + (d + 1)
              have hs_ins : s2 = insert ⟨i.val + d, by omega⟩ s1 := by
                ext k
                have hklt := k.isLt
                simp only [s1, s2, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
                omega
              have hnotm : (⟨i.val + d, by omega⟩ : Fin (e - 1)) ∉ s1 := by
                simp only [s1, mem_filter, mem_univ, true_and, not_and, not_lt]; omega
              change ∑ k ∈ s2, (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) = _
              rw [hs_ins, Finset.sum_insert hnotm, ih (by omega)]
              have hm1 : x i ≤ x ⟨i.val + d, by omega⟩ :=
                hx_mono.monotone (show i ≤ (⟨i.val + d, by omega⟩ : Fin e) by
                  change i.val ≤ i.val + d; omega)
              have hm2 : x ⟨i.val + d, by omega⟩ ≤ x ⟨i.val + (d + 1), by omega⟩ :=
                hx_mono.monotone (show (⟨i.val + d, by omega⟩ : Fin e) ≤ ⟨i.val + (d + 1), by omega⟩
                  by change i.val + d ≤ i.val + (d + 1); omega)
              have hidx : (⟨i.val + d + 1, by omega⟩ : Fin e) = ⟨i.val + (d + 1), by omega⟩ :=
                Fin.ext (show i.val + d + 1 = i.val + (d + 1) by omega)
              dsimp only
              rw [hidx]
              omega
          have hd_eq : i.val + (j.val - i.val) = j.val := by omega
          have h := hgen (j.val - i.val) (by omega)
          have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin e) = j := Fin.ext hd_eq
          have hseg_eq : seg = univ.filter fun k : Fin (e - 1) =>
              i.val ≤ k.val ∧ k.val < i.val + (j.val - i.val) := by
            ext k; simp only [seg, mem_filter, mem_univ, true_and, hd_eq]
          rw [hseg_eq, h, hj_eq]
        have hstep_lb : ∀ k ∈ seg,
            (if k ∈ B3 then 3 else 4) ≤ x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ := by
          intro k _
          by_cases hk : k ∈ B3
          · simp only [hk, ite_true]; exact hgap_ge3 k
          · simp only [hk, ite_false]
            have hg3 := hgap_ge3 k
            have hne3 : x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ ≠ 3 := fun h =>
              hk (Finset.mem_filter.mpr ⟨mem_univ k, h⟩)
            omega
        have hsum_lb : 4 * (j.val - i.val) - 2 ≤ x j - x i := by
          have h1s := Finset.sum_le_sum hstep_lb
          rw [htel] at h1s
          have hcount : ∑ k ∈ seg, (if k ∈ B3 then 3 else 4) + (seg ∩ B3).card = 4 * seg.card := by
            have hterm : ∀ k ∈ seg, (if k ∈ B3 then 3 else 4) + (if k ∈ B3 then 1 else 0) = 4 := by
              intro k _; split_ifs <;> rfl
            have hinter : (seg ∩ B3).card = ∑ k ∈ seg, if k ∈ B3 then 1 else 0 := by
              rw [← Finset.card_filter]
              exact congr_arg Finset.card (by ext k; simp only [mem_inter, mem_filter])
            rw [hinter, ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
              Finset.sum_const, smul_eq_mul, mul_comm]
          have hinter_le2 : (seg ∩ B3).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans hB3_le2
          omega
        exact Nat.pow_le_pow_left hsum_lb 2
    have hlb_nat :
        12 * ∑ i : Fin e, ∑ j ∈ univ.filter (fun j : Fin e => i.val < j.val),
          (if j.val - i.val = 1 then 9 else (4 * (j.val - i.val) - 2) ^ 2) ≤
        e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) := by
      rw [← he_var_nat]
      exact Nat.mul_le_mul_left 12 (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j hj => hdiff_lb i j (Finset.mem_filter.mp hj).right)
    have hcl := binary_pair_sum_gap3_lb e (by omega)
    have hmax_var : e ^ 2 * (e - 1) * (3 * (m + 1) - 2 * e + 1) ≤
        e ^ 2 * (e - 1) * (10 * e + 7) :=
      Nat.mul_le_mul_left _ (by omega)
    have hcontra : (e - 1) * (16 * e ^ 3 + 60) ≤
        e ^ 2 * (e - 1) * (10 * e + 7) + (e - 1) * (16 * e ^ 2 + 8 * e) := by omega
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 4 := ⟨e - 4, by omega⟩
    have hsub4 : k + 4 - 1 = k + 3 := by omega
    rw [hsub4] at hcontra
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    zify at hcontra
    have hid :
        ((k : ℤ) + 3) * (16 * ((k : ℤ) + 4) ^ 3 + 60) -
          (((k : ℤ) + 4) ^ 2 * ((k : ℤ) + 3) * (10 * ((k : ℤ) + 4) + 7) +
            ((k : ℤ) + 3) * (16 * ((k : ℤ) + 4) ^ 2 + 8 * ((k : ℤ) + 4))) =
        ((k : ℤ) + 3) * (6 * (k : ℤ) ^ 3 + 49 * (k : ℤ) ^ 2 + 96 * (k : ℤ) + 44) := by ring
    have hpos : (0 : ℤ) <
        ((k : ℤ) + 3) * (6 * (k : ℤ) ^ 3 + 49 * (k : ℤ) ^ 2 + 96 * (k : ℤ) + 44) := by positivity
    linarith [hcontra, hid, hpos]

private lemma binary_root_centered_bound {n e : ℕ} (he : 2 ≤ e) (hn : 2 * e + 1 ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hx_root : ∀ i : Fin e, (lloydPoly 2 n e).eval (x i : ℚ) = 0)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    ((x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2) ^ 2 <
      ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set s : ℚ := (x ⟨e - 1, by omega⟩ : ℚ) - ((m + 2 : ℕ) : ℚ) / 2
  have hs_pos : 0 < s := by
    have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
    have hlt : x ⟨0, by omega⟩ < x ⟨e - 1, by omega⟩ :=
      hx_mono (show (⟨0, by omega⟩ : Fin e) < ⟨e - 1, by omega⟩ by change 0 < e - 1; omega)
    have hsym_q : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = ((m + 2 : ℕ) : ℚ) := by
      exact_mod_cast hsym
    have hlt_q : (x ⟨0, by omega⟩ : ℚ) < (x ⟨e - 1, by omega⟩ : ℚ) := by exact_mod_cast hlt
    simp only [s]; linarith
  by_contra hge
  push Not at hge
  let p : ℕ → ℚ := fun k => (monicKraw 2 m k).eval ((m : ℚ) / 2 + s)
  have hp0 : p 0 = 1 := by simp [p, monicKraw_zero]
  have hp1 : p 1 = s := by
    simp only [p, monicKraw_one (by omega : 1 ≤ 2) m, muK, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hprec : ∀ k : ℕ, p (k + 2) =
      s * p (k + 1) - ((k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) / 4) * p k := by
    intro k
    simp only [p, monicKraw_three_term (by omega : 1 ≤ 2) m k, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have hmu : muK 2 m (k + 1) = (m : ℚ) / 2 := by unfold muK; ring
    have hbe : betaK 2 m (k + 1) = (k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) / 4 := by
      unfold betaK; push_cast; ring
    rw [hmu, hbe]; ring
  have hind : ∀ k : ℕ, k ≤ e - 1 → 0 < p k ∧ 0 < p (k + 1) ∧ (s / 2) * p k < p (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hp0, hp1]
      exact ⟨by norm_num, hs_pos, by linarith⟩
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hcoef : (k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) ≤ s ^ 2 := by
        have hnat : (k + 1) * (m - k) ≤ (e - 1) * (m + 2 - e) := by
          have hk_le : k + 1 ≤ e - 1 := by omega
          zify [show k ≤ m by omega, show 1 ≤ e by omega, show e ≤ m + 2 by omega]
          have h1 : (k : ℤ) + 1 ≤ (e : ℤ) - 1 := by omega
          have h2 : (e : ℤ) - 1 ≤ (m : ℤ) + 1 - ((k : ℤ) + 1) := by omega
          nlinarith
        have hq_nat : ((k + 1 : ℚ)) * ((m : ℚ) - (k : ℚ)) ≤
            ((e - 1 : ℕ) : ℚ) * ((m + 2 - e : ℕ) : ℚ) := by
          have hq' : (((k + 1) * (m - k) : ℕ) : ℚ) ≤ (((e - 1) * (m + 2 - e) : ℕ) : ℚ) := by
            exact_mod_cast hnat
          push_cast [Nat.cast_sub (show k ≤ m by omega)] at hq'
          exact hq'
        exact hq_nat.trans hge
      have hpk_pos : 0 < p k := hih.left
      have hstep : (s / 2) * p (k + 1) < p (k + 2) := by
        rw [hprec k]
        have h1 : ((k + 1 : ℚ) * ((m : ℚ) - (k : ℚ)) / 4) * p k ≤ (s ^ 2 / 4) * p k := by
          nlinarith
        have h2 : (s ^ 2 / 4) * p k < (s / 2) * p (k + 1) := by nlinarith [hih.right.right]
        linarith
      exact ⟨hih.right.left, by nlinarith [hih.right.left], hstep⟩
  have hpe_pos : 0 < p e := by
    have := (hind (e - 1) le_rfl).right.left
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hpe_zero : p e = 0 := by
    have hr := hx_root ⟨e - 1, by omega⟩
    rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hr
    have harg : (m : ℚ) / 2 + s = (x ⟨e - 1, by omega⟩ : ℚ) - 1 := by
      simp only [s]; push_cast; ring
    simp only [p, harg, monicKraw, Polynomial.eval_mul, hr, mul_zero]
  linarith

private lemma list_map_finRange_prod {e : ℕ} (f : Fin e → ℕ) :
    ((List.finRange e).map f).prod = ∏ i : Fin e, f i := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Fin.prod_univ_succ]
    exact congr_arg (f 0 * ·) (ih (f ∘ Fin.succ))

private lemma list_count_map_finRange {e : ℕ} (f : Fin e → ℕ) (v : ℕ) :
    ((List.finRange e).map f).count v = (univ.filter fun i : Fin e => f i = v).card := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.finRange_succ, List.map_cons, List.count_cons, List.map_map,
      Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, ih (f ∘ Fin.succ)]
    by_cases h0 : f 0 = v
    · simp [h0, add_comm]
    · simp [h0]

private lemma binary_oddPart_pigeonhole {e k : ℕ} (he : 2 ≤ e) (hk : 1 ≤ k)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hlt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / k) + 1)) :
    2 ^ k * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
  let a : Fin e → ℕ := fun i => primeToPartAux 2 (x i)
  have ha_odd : ∀ i : Fin e, 1 ≤ a i ∧ ¬ 2 ∣ a i := fun i =>
    ⟨primeToPart_pos (by have := hx_pos i; omega),
      not_dvd_primeToPart (by omega) (by have := hx_pos i; omega)⟩
  have hex_fiber : ∃ v : ℕ, k + 1 ≤ (univ.filter fun i : Fin e => a i = v).card := by
    by_contra hall
    push Not at hall
    let L : List ℕ := ((List.finRange e).map a).mergeSort (fun u v => decide (u ≤ v))
    have hL_len : L.length = e := by simp [L]
    have hL_perm : L.Perm ((List.finRange e).map a) := List.mergeSort_perm _ _
    have hL_sorted_b : L.Pairwise (fun u v => decide (u ≤ v) = true) :=
      List.pairwise_mergeSort (le := fun u v => decide (u ≤ v))
        (fun u v w h1 h2 => by
          rw [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
        (fun u v => by
          rw [Bool.or_eq_true]
          rcases le_total u v with h | h
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr (decide_eq_true h)) _
    have hL_sorted : L.Pairwise (· ≤ ·) := hL_sorted_b.imp fun h => decide_eq_true_eq.mp h
    have hL_prod : L.prod = primeToPartAux 2 e.factorial := by
      rw [hL_perm.prod_eq, list_map_finRange_prod, hprod]
    let b : Fin e → ℕ := fun i => L[i.val]'(by omega)
    have hL_eq_b : L = (List.finRange e).map b := by
      apply List.ext_getElem (by simp [hL_len])
      intro idx h1 h2; simp [b]
    have hb_mono : Monotone b := by
      intro i j hij
      rcases lt_or_eq_of_le hij with hlt' | rfl
      · exact List.pairwise_iff_getElem.mp hL_sorted i.val j.val (by omega) (by omega) hlt'
      · exact le_rfl
    have hb_odd : ∀ i : Fin e, 1 ≤ b i ∧ ¬ 2 ∣ b i := by
      intro i
      have hm : b i ∈ L := List.getElem_mem _
      rw [hL_perm.mem_iff, List.mem_map] at hm
      obtain ⟨j, _, hj⟩ := hm
      exact hj ▸ ha_odd j
    have hb_count : ∀ v : ℕ, (univ.filter fun i : Fin e => b i = v).card ≤ k := by
      intro v
      rw [← list_count_map_finRange b v, ← hL_eq_b, hL_perm.count_eq, list_count_map_finRange a v]
      have := hall v; omega
    have hb_ge : ∀ i : Fin e, 2 * (i.val / k) + 1 ≤ b i := by
      intro i
      induction hn : i.val using Nat.strong_induction_on generalizing i with
      | ind m ih =>
        by_cases hmk : m < k
        · rw [Nat.div_eq_of_lt hmk]; have := (hb_odd i).left; omega
        · let ip : Fin e := ⟨m - k, by omega⟩
          have hprev := ih (m - k) (by omega) ip rfl
          have hlt_b : b ip < b i := by
            by_contra hge
            have heq_b : b ip = b i := le_antisymm (hb_mono (show ip ≤ i by
              change m - k ≤ i.val; omega)) (not_lt.mp hge)
            let seg : Finset (Fin e) :=
              univ.filter fun j => m - k ≤ j.val ∧ j.val < m + 1
            have hseg_sub : seg ⊆ univ.filter fun j : Fin e => b j = b i := by
              intro j hj
              rcases (Finset.mem_filter.mp hj).right with ⟨h1, h2⟩
              have hle1 : b ip ≤ b j := hb_mono (show ip ≤ j by change m - k ≤ j.val; omega)
              have hle2 : b j ≤ b i := hb_mono (show j ≤ i by change j.val ≤ i.val; omega)
              exact Finset.mem_filter.mpr ⟨mem_univ j, by omega⟩
            have hseg_card : seg.card = k + 1 := by
              have h1 := card_fin_filter_Ico (n := e) (a := m - k) (b := m + 1) (by omega)
              change seg.card = m + 1 - (m - k) at h1
              omega
            have := (Finset.card_le_card hseg_sub).trans (hb_count (b i))
            omega
          have hodd1 := (hb_odd ip).right
          have hodd2 := (hb_odd i).right
          have hdiv : m / k = (m - k) / k + 1 := by
            conv_lhs => rw [show m = (m - k) + k by omega, Nat.add_div_right _ hk]
          omega
    have hprod_ge : ∏ i ∈ range e, (2 * (i / k) + 1) ≤ primeToPartAux 2 e.factorial := by
      rw [← hL_prod, hL_eq_b, list_map_finRange_prod,
        ← Fin.prod_univ_eq_prod_range (fun i => 2 * (i / k) + 1) e]
      exact Finset.prod_le_prod fun i _ => hb_ge i
    omega
  obtain ⟨v, hv_card⟩ := hex_fiber
  let F : Finset (Fin e) := univ.filter fun i => a i = v
  have hFcard : k + 1 ≤ F.card := hv_card
  let vals : Finset ℕ := F.image fun i => padicValAux 2 (x i)
  have hvals_card : vals.card = F.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    dsimp only at heq
    have hi_a : primeToPartAux 2 (x i) = v := (Finset.mem_filter.mp hi).right
    have hj_a : primeToPartAux 2 (x j) = v := (Finset.mem_filter.mp hj).right
    have hxi := primeToPart_mul_pow_padicVal 2 (x i)
    have hxj := primeToPart_mul_pow_padicVal 2 (x j)
    apply hx_mono.injective
    rw [← hxi, ← hxj, hi_a, hj_a, heq]
  have hvals_ne : vals.Nonempty := Finset.card_pos.mp (by omega)
  let vmin := vals.min' hvals_ne
  let vmax := vals.max' hvals_ne
  have hdiff_v : k ≤ vmax - vmin := by
    have hsub : vals ⊆ Icc vmin vmax := fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le vals t ht, Finset.le_max' vals t ht⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc, hvals_card] at hle
    omega
  obtain ⟨imin, himinF, himin_v⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
  obtain ⟨imax, himaxF, himax_v⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
  have hmin_eq : x imin = v * 2 ^ vmin := by
    have ha : primeToPartAux 2 (x imin) = v := (Finset.mem_filter.mp himinF).right
    rw [← primeToPart_mul_pow_padicVal 2 (x imin), ha, himin_v]
  have hmax_eq : x imax = v * 2 ^ vmax := by
    have ha : primeToPartAux 2 (x imax) = v := (Finset.mem_filter.mp himaxF).right
    rw [← primeToPart_mul_pow_padicVal 2 (x imax), ha, himax_v]
  have hpow : 2 ^ k * 2 ^ vmin ≤ 2 ^ vmax := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      have : vmin ≤ vmax := Finset.min'_le vals vmax (Finset.max'_mem vals hvals_ne)
      omega)
  have hmul : 2 ^ k * x imin ≤ x imax := by
    rw [hmin_eq, hmax_eq]
    calc 2 ^ k * (v * 2 ^ vmin) = v * (2 ^ k * 2 ^ vmin) := by ring
      _ ≤ v * 2 ^ vmax := Nat.mul_le_mul_left v hpow
  have h0_le := (fin_strictMono_ends (by omega) hx_mono imin).left
  have hmax_le := (fin_strictMono_ends (by omega) hx_mono imax).right
  exact (Nat.mul_le_mul_left (2 ^ k) h0_le).trans (hmul.trans hmax_le)

private lemma primeToPart2_double_fac (m : ℕ) :
    primeToPartAux 2 (2 * m).factorial =
      (∏ j ∈ range m, (2 * j + 1)) * primeToPartAux 2 m.factorial := by
  induction m with
  | zero =>
    rw [mul_zero, Nat.factorial_zero, Finset.prod_range_zero, one_mul]
  | succ m ih =>
    have h2m : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [h2m, (padicVal_mul Nat.prime_two (by omega)
      (mul_ne_zero (by omega) (Nat.factorial_ne_zero _))).left,
      (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero _)).left, ih]
    have hodd : primeToPartAux 2 (2 * m + 1) = 2 * m + 1 :=
      (primeToPart_and_padicVal_unique (v := 0) Nat.prime_two (by omega)
        (fun ⟨t, ht⟩ => by omega) (by ring)).left
    have heven : primeToPartAux 2 (2 * m + 2) = primeToPartAux 2 (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega,
        (padicVal_mul Nat.prime_two (by decide) (by omega)).left,
        show primeToPartAux 2 2 = 1 from by
          simpa using (padicVal_pow_self (k := 1) Nat.prime_two).left, one_mul]
    rw [hodd, heven, Finset.prod_range_succ, Nat.factorial_succ,
      (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero m)).left]
    ring

private lemma prod_odd_div3_shift (m r : ℕ) :
    (∏ j ∈ range (r + 1), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1) =
    (∏ j ∈ range r, (2 * ((m + j) / 3) + 1)) *
      ((2 * ((m + r) / 3) + 1) * (2 * ((m + r + 1) / 3) + 1)) := by
  have h1 : ∏ j ∈ range (r + 1), (2 * ((m + j) / 3) + 1) =
      (∏ j ∈ range r, (2 * ((m + j) / 3) + 1)) * (2 * ((m + r) / 3) + 1) :=
    Finset.prod_range_succ _ r
  have h2 : ∏ j ∈ range (r + 2), (2 * ((m + j) / 3) + 1) =
      (∏ j ∈ range (r + 1), (2 * ((m + j) / 3) + 1)) * (2 * ((m + r + 1) / 3) + 1) := by
    rw [Finset.prod_range_succ, show m + (r + 1) = m + r + 1 by omega]
  have h3 : ∏ j ∈ range (r + 2), (2 * ((m + j) / 3) + 1) =
      (2 * (m / 3) + 1) * ∏ j ∈ range (r + 1), (2 * ((m + 1 + j) / 3) + 1) := by
    rw [Finset.prod_range_succ']
    simp only [add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by congr 2; omega
  calc
    (∏ j ∈ range (r + 1), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1)
        = ∏ j ∈ range (r + 2), (2 * ((m + j) / 3) + 1) := by rw [mul_comm, ← h3]
    _ = (∏ j ∈ range r, (2 * ((m + j) / 3) + 1)) *
          ((2 * ((m + r) / 3) + 1) * (2 * ((m + r + 1) / 3) + 1)) := by
        rw [h2, h1]; ring

private lemma oddProd_le_div3_even (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 1) ≤ ∏ j ∈ range m, (2 * ((m + j) / 3) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hR : (∏ j ∈ range (m + 1), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1) =
        (∏ j ∈ range m, (2 * ((m + j) / 3) + 1)) *
          ((2 * ((2 * m) / 3) + 1) * (2 * ((2 * m + 1) / 3) + 1)) := by
      simpa [show m + m = 2 * m by omega] using prod_odd_div3_shift m m
    have hq : (2 * m + 1) * (2 * (m / 3) + 1) ≤
        (2 * ((2 * m) / 3) + 1) * (2 * ((2 * m + 1) / 3) + 1) := by
      set k := m / 3
      set r := m % 3
      have hmr : m = 3 * k + r := (Nat.div_add_mod m 3).symm
      have hr3 : r < 3 := Nat.mod_lt m (by decide)
      interval_cases r
      · have h1 : (2 * m) / 3 = 2 * k := by omega
        have h2 : (2 * m + 1) / 3 = 2 * k := by omega
        rw [h1, h2]; nlinarith
      · have h1 : (2 * m) / 3 = 2 * k := by omega
        have h2 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
        rw [h1, h2]; nlinarith
      · have h1 : (2 * m) / 3 = 2 * k + 1 := by omega
        have h2 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
        rw [h1, h2]; nlinarith
    have hpos : 0 < 2 * (m / 3) + 1 := by omega
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [Finset.prod_range_succ, mul_assoc, hR]
    exact Nat.mul_le_mul ih hq

private lemma oddProd_le_div3_odd {m : ℕ} (hm : 6 ≤ m) :
    (2 * m + 1) * ∏ j ∈ range m, (2 * j + 1) ≤
      ∏ j ∈ range (m + 1), (2 * ((m + j) / 3) + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm6 : m = 5
    · subst hm6; decide
    · have hm' : 6 ≤ m := by omega
      have hih := ih hm'
      have hR : (∏ j ∈ range (m + 2), (2 * ((m + 1 + j) / 3) + 1)) * (2 * (m / 3) + 1) =
          (∏ j ∈ range (m + 1), (2 * ((m + j) / 3) + 1)) *
            ((2 * ((2 * m + 1) / 3) + 1) * (2 * ((2 * m + 2) / 3) + 1)) := by
        simpa [show m + (m + 1) = 2 * m + 1 by omega] using prod_odd_div3_shift m (m + 1)
      have hq : (2 * m + 3) * (2 * (m / 3) + 1) ≤
          (2 * ((2 * m + 1) / 3) + 1) * (2 * ((2 * m + 2) / 3) + 1) := by
        set k := m / 3
        set r := m % 3
        have hmr : m = 3 * k + r := (Nat.div_add_mod m 3).symm
        have hk2 : 2 ≤ k := by omega
        have hr3 : r < 3 := Nat.mod_lt m (by decide)
        interval_cases r
        · have h1 : (2 * m + 1) / 3 = 2 * k := by omega
          have h2 : (2 * m + 2) / 3 = 2 * k := by omega
          rw [h1, h2]; nlinarith
        · have h1 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
          have h2 : (2 * m + 2) / 3 = 2 * k + 1 := by omega
          rw [h1, h2]; nlinarith
        · have h1 : (2 * m + 1) / 3 = 2 * k + 1 := by omega
          have h2 : (2 * m + 2) / 3 = 2 * k + 2 := by omega
          rw [h1, h2]; nlinarith
      have hpos : 0 < 2 * (m / 3) + 1 := by omega
      apply Nat.le_of_mul_le_mul_right _ hpos
      rw [Finset.prod_range_succ, hR]
      have hL : (2 * (m + 1) + 1) * ((∏ j ∈ range m, (2 * j + 1)) * (2 * m + 1)) *
          (2 * (m / 3) + 1) =
          ((2 * m + 1) * ∏ j ∈ range m, (2 * j + 1)) *
            ((2 * m + 3) * (2 * (m / 3) + 1)) := by ring
      rw [hL]
      exact Nat.mul_le_mul hih hq

private lemma primeToPart2_fac_lt_of_factor {k a v B : ℕ}
    (hfac : k.factorial = a * 2 ^ v) (hodd : ¬ 2 ∣ a) (hlt : a < B) :
    primeToPartAux 2 k.factorial < B := by
  have := (primeToPart_and_padicVal_unique Nat.prime_two
    (Nat.factorial_ne_zero k) hodd hfac.symm).left
  omega

private lemma primeToPart2_fac_lt_div3 {e : ℕ} (he : 8 ≤ e) :
    primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / 3) + 1) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hlt16 : e < 16
    · interval_cases e
      · exact primeToPart2_fac_lt_of_factor (a := 315) (v := 7) (by decide) (by decide) (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 2835) (v := 7) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 14175) (v := 8) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 155925) (v := 8) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 467775) (v := 10) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 6081075) (v := 10) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 42567525) (v := 11) (by decide) (by decide)
          (by decide)
      · exact primeToPart2_fac_lt_of_factor (a := 638512875) (v := 11) (by decide) (by decide)
          (by decide)
    · set m := e / 2
      have hm8 : 8 ≤ m := by omega
      have hih := ih m (by omega) hm8
      rcases Nat.even_or_odd' e with ⟨k, hek | hek⟩
      · have he_eq : e = 2 * m := by omega
        rw [he_eq, primeToPart2_double_fac m, show 2 * m = m + m by omega, Finset.prod_range_add,
          mul_comm (∏ j ∈ range m, (2 * j + 1))]
        have hpos : 0 < ∏ j ∈ range m, (2 * j + 1) := Finset.prod_pos fun j _ => by omega
        exact Nat.mul_lt_mul_of_lt_of_le' hih (oddProd_le_div3_even m) hpos
      · have he_eq : e = 2 * m + 1 := by omega
        rw [he_eq, Nat.factorial_succ,
          (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero _)).left,
          primeToPart2_double_fac m]
        have hodd : primeToPartAux 2 (2 * m + 1) = 2 * m + 1 :=
          (primeToPart_and_padicVal_unique (v := 0) Nat.prime_two (by omega)
            (fun ⟨t, ht⟩ => by omega) (by ring)).left
        rw [hodd]
        conv_rhs => rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.prod_range_add]
        have hL : (2 * m + 1) * ((∏ j ∈ range m, (2 * j + 1)) * primeToPartAux 2 m.factorial) =
            primeToPartAux 2 m.factorial * ((2 * m + 1) * ∏ j ∈ range m, (2 * j + 1)) := by ring
        rw [hL]
        have hpos : 0 < (2 * m + 1) * ∏ j ∈ range m, (2 * j + 1) :=
          Nat.mul_pos (by omega) (Finset.prod_pos fun j _ => by omega)
        exact Nat.mul_lt_mul_of_lt_of_le' hih (oddProd_le_div3_odd (by omega)) hpos

private lemma binary_e3_eq_23 {n : ℕ} (hn8 : 8 ≤ n) (hn23 : n ≤ 23) (hdvd : 4 ∣ n + 1)
    (hpt1 : primeToPartAux 2 (sphereVol 2 n 3) = 1) : n = 23 := by
  interval_cases n
  all_goals try omega
  · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_two (a := 29) (v := 3)
      (by decide) (by decide) (by decide))
  · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_two (a := 9) (v := 6)
      (by decide) (by decide) (by decide))
  · exact absurd hpt1 (primeToPart_ne_one_of_factor Nat.prime_two (a := 145) (v := 3)
      (by decide) (by decide) (by decide))

private lemma binary_e4_to_7_impossible {n e : ℕ} (he4 : 4 ≤ e) (he7 : e ≤ 7)
    (hn_ge : 6 * e + 5 ≤ n) (hdvd : e + 1 ∣ n + 1)
    (hquad : 9 * (n + 1) ^ 2 < 100 * (e - 1) * (n + 1 - e))
    (hpt1 : primeToPartAux 2 (sphereVol 2 n e) = 1) : False := by
  have hkill : ∀ {n₀ e₀ a v : ℕ}, n = n₀ → e = e₀ → sphereVol 2 n₀ e₀ = a * 2 ^ v →
      ¬ 2 ∣ a → 2 ≤ a → False := by
    rintro n₀ e₀ a v rfl rfl hfac hodd ha2
    exact primeToPart_ne_one_of_factor Nat.prime_two hfac hodd ha2 hpt1
  zify [show 1 ≤ e by omega, show e ≤ n + 1 by omega] at hquad hn_ge
  interval_cases e
  · norm_num at hquad hn_ge; nlinarith
  · norm_num at hquad hn_ge
    have : (n : ℤ) ≤ 39 := by nlinarith
    exact hkill (by omega : n = 35) rfl (a := 48021) (v := 3) (by decide) (by decide) (by decide)
  · norm_num at hquad hn_ge
    have : (n : ℤ) ≤ 47 := by nlinarith
    exact hkill (by omega : n = 41) rfl (a := 2679289) (v := 1) (by decide) (by decide) (by decide)
  · norm_num at hquad hn_ge
    have : (n : ℤ) ≤ 58 := by nlinarith
    rcases (by omega : n = 47 ∨ n = 55) with h | h
    · exact hkill h rfl (a := 147185) (v := 9) (by decide) (by decide) (by decide)
    · exact hkill h rfl (a := 920957) (v := 8) (by decide) (by decide) (by decide)

private lemma binary_n_quad_of_var {n e : ℕ} (he : 2 ≤ e) (hen : e ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hsym : x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    2 * ((n : ℚ) + 1) ^ 2 ≤
      3 * (e : ℚ) * ((e : ℚ) - 1) * (3 * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1)) := by
  have hrat := (root_ratio_primePow Nat.prime_two he hx_mono hx_pos hprod).left rfl
  have hv := (lloyd_roots_vieta_and_var (by omega : 2 ≤ 2) he hen hsplit).right
  set x0 : ℚ := (x ⟨0, by omega⟩ : ℚ)
  set xe : ℚ := (x ⟨e - 1, by omega⟩ : ℚ)
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have hsym_q : x0 + xe = (n : ℚ) + 1 := by dsimp only [x0, xe]; exact_mod_cast hsym
  have hrat_q : 2 * x0 ≤ xe := by dsimp only [x0, xe]; exact_mod_cast hrat
  have hdiff : (n : ℚ) + 1 ≤ 3 * (xe - x0) := by linarith
  have hsq : ((n : ℚ) + 1) ^ 2 ≤ 9 * (xe - x0) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (n : ℚ) + 1 := by positivity
    nlinarith
  have hcs : (xe - x0) ^ 2 / 2 ≤ ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 := by
    have hsub : ({⟨0, by omega⟩, ⟨e - 1, by omega⟩} : Finset (Fin e)) ⊆ univ := subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => sq_nonneg ((x i : ℚ) - μ))
    rw [Finset.sum_pair (show (⟨0, by omega⟩ : Fin e) ≠ ⟨e - 1, by omega⟩ by
      intro h; have hval := congr_arg Fin.val h; dsimp only at hval; omega)] at hle
    nlinarith [sq_nonneg ((xe - μ) + (x0 - μ))]
  have hvar48 : 48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
      4 * (e : ℚ) * ((e : ℚ) - 1) * (3 * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1)) := by
    have hv' := hv
    push_cast at hv'
    linarith
  linarith

private lemma binary_quad_of_oddPart_lt {n e k : ℕ} (he : 2 ≤ e) (hk : 1 ≤ k)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hsym : x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1)
    (hcent : ((x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2) ^ 2 <
      ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ))
    (hodd_lt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / k) + 1)) :
    (2 ^ k - 1) ^ 2 * (n + 1) ^ 2 < 4 * (2 ^ k + 1) ^ 2 * (e - 1) * (n + 1 - e) := by
  have hrat := binary_oddPart_pigeonhole he hk hx_mono hx_pos hprod hodd_lt
  have hrat_q : ((2 ^ k : ℕ) : ℚ) * (x ⟨0, by omega⟩ : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ) := by
    exact_mod_cast hrat
  have hsym_q : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast hsym
  have h1r : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  set r : ℚ := ((2 ^ k : ℕ) : ℚ)
  set s : ℚ := (x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2
  have hs_ge : (r - 1) * ((n + 1 : ℕ) : ℚ) ≤ 2 * (r + 1) * s := by
    have hrm : r * (x ⟨0, by omega⟩ : ℚ) + r * (x ⟨e - 1, by omega⟩ : ℚ) =
        r * ((n + 1 : ℕ) : ℚ) := by
      rw [← mul_add, hsym_q]
    simp only [s]; linarith
  have hr1_nn : (0 : ℚ) ≤ r - 1 := by
    have : (1 : ℚ) ≤ r := by dsimp only [r]; exact_mod_cast h1r
    linarith
  have hsq : ((r - 1) * ((n + 1 : ℕ) : ℚ)) ^ 2 ≤ (2 * (r + 1) * s) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (r - 1) * ((n + 1 : ℕ) : ℚ) := by positivity
    nlinarith
  have hq_lt : (r - 1) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2 <
      4 * (r + 1) ^ 2 * ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ) := by
    have hrp : (0 : ℚ) < 4 * (r + 1) ^ 2 := by positivity
    have hmul : 4 * (r + 1) ^ 2 * s ^ 2 <
        4 * (r + 1) ^ 2 * (((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ)) :=
      mul_lt_mul_of_pos_left hcent hrp
    linarith
  have hcast : (((2 ^ k - 1) ^ 2 * (n + 1) ^ 2 : ℕ) : ℚ) <
      (((4 * (2 ^ k + 1) ^ 2 * (e - 1) * (n + 1 - e) : ℕ) : ℚ)) := by
    push_cast [Nat.cast_sub h1r]
    simpa only [r, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hq_lt
  exact_mod_cast hcast

private lemma binary_perfectCode_classification {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} (hq : Fintype.card α = 2) (he : 2 ≤ e) (hn : 2 * e + 2 ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    n = 23 ∧ e = 3 ∧ C.card = 2 ^ 12 := by
  have hq2 : 2 ≤ Fintype.card α := by omega
  obtain ⟨x, hx_mono, hx_rng, hx_root, hsplit⟩ := lloyd_theorem hq2 (by omega) (by omega) hC
  rw [hq] at hx_root hsplit
  have hprod := (primePow_lloyd_prod_and_n_lb Nat.prime_two (f := 1) le_rfl (by simpa using hq)
    he (by omega) hC hx_rng (by simpa using hsplit)).left
  have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
  have hdvd := binary_perfectCode_succ_dvd_succ hq (by omega) hn hC
  obtain ⟨s, _, hvol, _⟩ := sphereVol_eq_prime_pow_of_isPerfectCode Nat.prime_two (f := 1)
    (by simpa using hq) hC
  have hpt1 : primeToPartAux 2 (sphereVol 2 n e) = 1 := by
    rw [pow_one] at hvol; rw [hvol]; exact (padicVal_pow_self Nat.prime_two).left
  by_cases he2 : e = 2
  · exfalso
    subst he2
    have hq := binary_n_quad_of_var (by omega) (by omega) hx_mono (fun i => (hx_rng i).left)
      hprod hsym hsplit
    have hn6 : (6 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    norm_num at hq
    nlinarith
  · by_cases he3 : e = 3
    · subst he3
      have hq_var := binary_n_quad_of_var (by omega) (by omega) hx_mono (fun i => (hx_rng i).left)
        hprod hsym hsplit
      have hn_le23 : n ≤ 23 := by
        norm_num at hq_var
        have hq_le : (n : ℚ) ≤ 23 := by nlinarith
        exact_mod_cast hq_le
      have hn23 : n = 23 := binary_e3_eq_23 (by omega) hn_le23 hdvd hpt1
      subst hn23
      exact ⟨rfl, rfl, card_of_perfectCode_sphereVol_pow (q := 2) (s := 11) (k := 12)
        hq (by decide) hC (by decide) rfl⟩
    · exfalso
      have he4 : 4 ≤ e := by omega
      have hn_ge : 6 * e + 5 ≤ n := binary_roots_gaps_and_n_ge he4 hn hx_mono hx_rng hx_root hsplit
      have hcent := binary_root_centered_bound (by omega) (by omega) hx_mono hx_root hsplit
      by_cases he_le7 : e ≤ 7
      · have hodd_lt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / 2) + 1) := by
          interval_cases e
          · exact primeToPart2_fac_lt_of_factor (a := 3) (v := 3)
              (by decide) (by decide) (by decide)
          · exact primeToPart2_fac_lt_of_factor (a := 15) (v := 3)
              (by decide) (by decide) (by decide)
          · exact primeToPart2_fac_lt_of_factor (a := 45) (v := 4)
              (by decide) (by decide) (by decide)
          · exact primeToPart2_fac_lt_of_factor (a := 315) (v := 4)
              (by decide) (by decide) (by decide)
        have hquad := binary_quad_of_oddPart_lt (k := 2) (by omega) (by omega) hx_mono
          (fun i => (hx_rng i).left) hprod hsym hcent hodd_lt
        norm_num at hquad
        exact binary_e4_to_7_impossible he4 he_le7 hn_ge hdvd hquad hpt1
      · have he8 : 8 ≤ e := by omega
        have hquad := binary_quad_of_oddPart_lt (k := 3) (by omega) (by omega) hx_mono
          (fun i => (hx_rng i).left) hprod hsym hcent (primeToPart2_fac_lt_div3 he8)
        norm_num at hquad
        obtain ⟨d, rfl⟩ : ∃ d, n = 6 * e + 5 + d := ⟨n - (6 * e + 5), by omega⟩
        zify [show 1 ≤ e by omega, show e ≤ 6 * e + 5 + d + 1 by omega] at hquad
        nlinarith

/-- Exact code-cardinality refinement of the prime-power perfect-code classification, including
the trivial whole-space case `n ≤ e ∧ C.card = 1`. -/
theorem isPerfectCode_primePow_classification {α : Type u} [Fintype α] [DecidableEq α]
    {p f n e : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hn : 1 ≤ n) (he : 1 ≤ e) {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    (n ≤ e ∧ C.card = 1) ∨
    (e = 1 ∧ ∃ r : ℕ, 2 ≤ r ∧ n = (p ^ (f * r) - 1) / (p ^ f - 1) ∧
      C.card = (p ^ f) ^ (n - r)) ∨
    (p ^ f = 2 ∧ n = 2 * e + 1 ∧ C.card = 2) ∨
    (n = 23 ∧ p ^ f = 2 ∧ e = 3 ∧ C.card = 2 ^ 12) ∨
    (n = 11 ∧ p ^ f = 3 ∧ e = 2 ∧ C.card = 3 ^ 6) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hq2 : 2 ≤ Fintype.card α := by
      rw [hq]
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
    by_cases hle : m + 1 ≤ e
    · exact Or.inl ⟨hle, card_eq_one_of_le_of_isPerfectCode hq2 hle hC⟩
    · have hlt : e < m + 1 := by omega
      have hC2 := two_le_card_of_lt_of_isPerfectCode hq2 hlt hC
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
      have hn_ge : 2 * e + 1 ≤ m + 1 :=
        (minDist_of_isPerfectCode hC hc₁ hc₂ hcne).trans (codeWordDist_le_length c₁ c₂)
      by_cases he1 : e = 1
      · subst he1
        obtain ⟨r, hr2, hn_eq, hcard⟩ :=
          primePow_e_eq_one_classification hp hf hq (by omega) hC
        exact Or.inr (Or.inl ⟨rfl, r, hr2, hn_eq, hcard⟩)
      · have he2 : 2 ≤ e := by omega
        by_cases hq_eq2 : p ^ f = 2
        · by_cases hrep : m + 1 = 2 * e + 1
          · refine Or.inr (Or.inr (Or.inl ⟨hq_eq2, hrep, ?_⟩))
            have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
            rw [hq, hq_eq2] at hpack
            have hpack' : C.card * ∑ j ∈ range (e + 1), (2 * e + 1).choose j = 2 ^ (2 * e + 1) := by
              generalize C.card = M at hpack ⊢
              rw [hrep] at hpack
              simpa using hpack
            have hsum := binary_half_choose_sum e
            have h2 : 2 * (C.card * ∑ j ∈ range (e + 1), (2 * e + 1).choose j) =
                2 * 2 ^ (2 * e + 1) := congr_arg (2 * ·) hpack'
            have h3 : C.card * (2 * ∑ j ∈ range (e + 1), (2 * e + 1).choose j) =
                2 * 2 ^ (2 * e + 1) := by linarith
            rw [hsum] at h3
            exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) h3
          · have hn22 : 2 * e + 2 ≤ m + 1 := by omega
            obtain ⟨hn23, he3, hcard⟩ :=
              binary_perfectCode_classification (hq.trans hq_eq2) he2 hn22 hC
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn23, hq_eq2, he3, hcard⟩)))
        · have hq3 : 3 ≤ p ^ f := by omega
          obtain ⟨hn11, hq3eq, he2eq, hcard⟩ :=
            primePow_q_ge3_e_ge2_classification hp hf hq hq3 he2 hn_ge hC
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn11, hq3eq, he2eq, hcard⟩)))

/-- Tietäväinen–van Lint–Zinoviev–Leontiev complete `iff` classification of nontrivial
prime-power perfect codes (linear or nonlinear): over every alphabet `|α| = p^f`, a nontrivial
`e`-perfect code exists iff `(n, p^f, e)` has `q`-ary Hamming, odd binary repetition, binary Golay
`(23, 2, 3)`, or ternary Golay `(11, 3, 2)` parameters. -/
theorem exists_nontrivial_perfectCode_primePow_iff {α : Type u} [Fintype α] [DecidableEq α]
    {p f n e : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hn : 1 ≤ n) (he : 1 ≤ e) :
    (∃ C : Finset (Fin n → α), 2 ≤ C.card ∧ IsPerfectCode e C) ↔
      (e = 1 ∧ ∃ r : ℕ, 2 ≤ r ∧ n = (p ^ (f * r) - 1) / (p ^ f - 1)) ∨
      (p ^ f = 2 ∧ n = 2 * e + 1) ∨
      (n = 23 ∧ p ^ f = 2 ∧ e = 3) ∨
      (n = 11 ∧ p ^ f = 3 ∧ e = 2) := by
  constructor
  · rintro ⟨C, hC2, hC⟩
    rcases isPerfectCode_primePow_classification hp hf hq hn he hC with
      ⟨_, h1⟩ | ⟨he1, r, hr2, hn_eq, _⟩ | ⟨hq2, hrep, _⟩ | ⟨hn23, hq2, he3, _⟩ |
        ⟨hn11, hq3, he2, _⟩
    · omega
    · exact Or.inl ⟨he1, r, hr2, hn_eq⟩
    · exact Or.inr (Or.inl ⟨hq2, hrep⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hn23, hq2, he3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hn11, hq3, he2⟩))
  · rintro (⟨rfl, r, hr2, rfl⟩ | ⟨hq2, rfl⟩ | ⟨rfl, hq2, rfl⟩ | ⟨rfl, hq3, rfl⟩)
    · obtain ⟨C, hcard, hperf⟩ := exists_hamming_perfect (r := r) hp hf hq
      refine ⟨C, ?_, hperf⟩
      have hq_ge2 : 2 ≤ p ^ f := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
      have hr_lt : r < (p ^ (f * r) - 1) / (p ^ f - 1) := by
        have hpos : 0 < p ^ f - 1 := by omega
        have hmul_gt : (r + 1) * (p ^ f - 1) ≤ p ^ (f * r) - 1 := by
          rw [pow_mul]
          have hbern : ∀ m : ℕ, 2 ≤ m → 1 + (m + 1) * (p ^ f - 1) ≤ (p ^ f) ^ m := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ih =>
              by_cases hm2 : m = 1
              · subst hm2
                have : 1 + 3 * (p ^ f - 1) ≤ (p ^ f) ^ 2 := by
                  zify [show 1 ≤ p ^ f by omega]; nlinarith
                exact this
              · have hm' : 2 ≤ m := by omega
                have hih := ih hm'
                rw [pow_succ]
                have h1 : (1 + (m + 1) * (p ^ f - 1)) * p ^ f ≤ (p ^ f) ^ m * p ^ f :=
                  Nat.mul_le_mul_right _ hih
                have h2 : 1 + (m + 2) * (p ^ f - 1) ≤ (1 + (m + 1) * (p ^ f - 1)) * p ^ f := by
                  zify [show 1 ≤ p ^ f by omega]
                  have hnn : (0 : ℤ) ≤ ((m : ℤ) + 1) * ((p : ℤ) ^ f - 1) ^ 2 := by positivity
                  linarith
                exact h2.trans h1
          have := hbern r hr2
          have h1p : 1 ≤ (p ^ f) ^ r := Nat.one_le_pow _ _ (by omega)
          omega
        have := (Nat.le_div_iff_mul_le hpos).mpr hmul_gt
        omega
      rw [hcard]
      calc 2 ≤ p ^ f := hq_ge2
        _ = (p ^ f) ^ 1 := (pow_one _).symm
        _ ≤ (p ^ f) ^ ((p ^ (f * r) - 1) / (p ^ f - 1) - r) :=
            Nat.pow_le_pow_right (by omega) (by omega)
    · obtain ⟨C, hcard, hperf⟩ := exists_binaryRepetition_perfect (hq.trans hq2) e
      exact ⟨C, by omega, hperf⟩
    · obtain ⟨_, Cfin, _, _, _, hcard, hperf⟩ := exists_binaryGolay23_perfect
      have eqv : ZMod 2 ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hq, hq2])
      obtain ⟨hcard', hperf'⟩ := isPerfectCode_equiv_alphabet eqv hperf
      exact ⟨_, by rw [hcard', hcard]; decide, hperf'⟩
    · obtain ⟨_, Cfin, _, _, _, hcard, hperf⟩ := exists_ternaryGolay11_perfect
      have eqv : ZMod 3 ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hq, hq3])
      obtain ⟨hcard', hperf'⟩ := isPerfectCode_equiv_alphabet eqv hperf
      exact ⟨_, by rw [hcard', hcard]; decide, hperf'⟩

end Cslib.Code.TietavainenGolay
