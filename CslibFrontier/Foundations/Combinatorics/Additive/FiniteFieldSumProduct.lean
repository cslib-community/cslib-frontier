/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Finite-field sum–product, Petridis Plünnecke–Ruzsa, and Garaev–Sárközy inequalities

Strictly zero-`Real` (`assert_not_exists Real`), purely combinatorial and algebraic formalization
of three pillars of finite-field additive combinatorics:

1. **Part A — Division-free `ℕ` Ruzsa, Petridis (2012) Plünnecke–Ruzsa, and Relative Petridis:**
   Provides self-contained, division-free `ℕ` zero-`Real` formulations of the non-abelian Ruzsa
   triangle and covering lemmas (`ruzsa_triangle_div`, `ruzsa_covering_div`), the commutative
   product-quotient Ruzsa triangle inequality (`ruzsa_triangle_mul`), Petridis's submultiplicative
   doubling lemma (`petridis_mul`), the Plünnecke–Ruzsa inequality (`plunnecke_ruzsa_mul`), and
   `card_mul_self_le_sq_card_div` (alongside Mathlib's `RuzsaCovering` and `PluenneckeRuzsa`),
   together with the new Relative-Petridis / Katz–Shen large-subset two-summand Plünnecke lemma
   (`petridis_katz_shen_subset_mul`), all with `@[to_additive]` pairs.
2. **Part B — Character-free, pure-`ℤ` Sárközy (2005) and Garaev (2008) large-set pincer:**
   Proves the exact pure-`ℤ` discrepancy inequality for `a + b = c * d`
   (`sarkozy_card_add_eq_mul_sq_le`), sharpened solvability down to non-strict equality
   `q ^ 3 ≤ #A * #B * #C * #D` (`sarkozy_exists_add_eq_mul`, matched by
   `sarkozy_exists_no_add_eq_mul` at `(q - 1) ^ 2 * (q + 1) / 8`), expansion past `q / 2` and
   two-fold full-field covering from `q ^ 2 < #A * #B * #C`
   (`card_add_mul_gt_half_and_two_eq_univ`, paired with the `q ≡ 3 (mod 4)` quadratic-residue
   obstruction `exists_card_eq_half_not_zero_mem_add_mul`), Garaev's exact large-set sum–product
   inequality (`garaev_sum_product_exact`, `garaev_sum_product_all`), and Garaev's matching
   `< 4 * p * N` extremal construction in `ZMod p` for every `1 ≤ N ≤ p`
   (`garaev_exists_extremal_sum_product`).
3. **Part C — Log-free Katz–Shen (2008) `ZMod p` and Bourgain–Katz–Tao (2004) sum–product:**
   Eliminates the logarithmic loss via a `4 / 5` reverse-dyadic geometric pigeonhole, proving
   `katz_shen_sum_product_ne_zero`, `katz_shen_sum_product`, `katz_shen_diff_product`,
   `katz_shen_pow_fourteen_le`, and the seamless all-scale `15 / 14` bound
   `sum_product_pow_fifteen_le` (`#A ^ 8 ≤ p ^ 7`); establishes the exact all-field subfield-coset
   rigidity characterization `max_card_add_card_mul_eq_iff` (and prime-field specialization
   `max_card_add_card_mul_eq_iff_zmod`); and proves the log-free `25 / 24` subfield-avoiding
   dichotomy over any field `F` with finite exceptional subfield `K` (specializing to every finite
   field; `bourgain_katz_tao_finiteField_sum_product`).

## Main results

* `Cslib.Combinatorics.Additive.ruzsa_triangle_div`,
  `Cslib.Combinatorics.Additive.ruzsa_triangle_mul`,
  `Cslib.Combinatorics.Additive.ruzsa_covering_div`,
  `Cslib.Combinatorics.Additive.petridis_mul`,
  `Cslib.Combinatorics.Additive.plunnecke_ruzsa_mul`,
  `Cslib.Combinatorics.Additive.card_mul_self_le_sq_card_div`,
  `Cslib.Combinatorics.Additive.petridis_katz_shen_subset_mul` (and their `@[to_additive]` pairs).
* `Cslib.Combinatorics.Additive.sum_erase_zero_sq_sum_sub_mul_eq`,
  `Cslib.Combinatorics.Additive.sarkozy_card_add_eq_mul_sq_le`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_add_eq_mul`,
  `Cslib.Combinatorics.Additive.sarkozy_exists_no_add_eq_mul`,
  `Cslib.Combinatorics.Additive.card_add_mul_gt_half_and_two_eq_univ`,
  `Cslib.Combinatorics.Additive.exists_card_eq_half_not_zero_mem_add_mul`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_exact`,
  `Cslib.Combinatorics.Additive.garaev_sum_product_all`,
  `Cslib.Combinatorics.Additive.garaev_exists_extremal_sum_product`.
* `Cslib.Combinatorics.Additive.katz_shen_sum_product_ne_zero`,
  `Cslib.Combinatorics.Additive.katz_shen_sum_product`,
  `Cslib.Combinatorics.Additive.katz_shen_diff_product`,
  `Cslib.Combinatorics.Additive.katz_shen_pow_fourteen_le`,
  `Cslib.Combinatorics.Additive.sum_product_pow_fifteen_le`,
  `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff`,
  `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff_zmod`,
  `Cslib.Combinatorics.Additive.bourgain_katz_tao_finiteField_sum_product`.

## References

* J. Bourgain, N. H. Katz, and T. Tao, *A sum-product estimate in finite fields, and applications*,
  Geom. Funct. Anal. (2004).
* M. Z. Garaev, *An explicit sum-product estimate in `𝔽_p`*, Int. Math. Res. Not. (2007).
* M. Z. Garaev, *The sum-product estimate for large subsets of prime fields*, Proc. Amer. Math.
  Soc. (2008).
* N. H. Katz and C.-Y. Shen, *A slight improvement to Garaev's sum product estimate*, Proc. Amer.
  Math. Soc. (2008).
* G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*, Combinatorica
  (2012).
* I. Z. Ruzsa, *An application of graph theory to additive number theory* (1989); *An analog of
  Freiman's theorem in groups*, Astérisque (1999).
* A. Sárközy, *On sums and products of residues modulo `p`*, Acta Arith. (2005).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

universe u

/-! ### Part A. Ruzsa Triangle, Ruzsa Covering, Petridis Plünnecke–Ruzsa, & Relative Petridis -/

/-- **Ruzsa triangle inequality** over an arbitrary group `G`:
`#A * #(B / C) ≤ #(A / B) * #(A / C)`. -/
@[to_additive
/-- **Ruzsa triangle inequality** over an arbitrary additive group `G`:
`#A * #(B - C) ≤ #(A - B) * #(A - C)`. -/]
theorem ruzsa_triangle_div {G : Type u} [Group G] [DecidableEq G] (A B C : Finset G) :
    #A * #(B / C) ≤ #(A / B) * #(A / C) := by
  classical
  have hex : ∀ x : G, x ∈ B / C → ∃ b ∈ B, ∃ c ∈ C, b / c = x := fun x hx => by
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.mem_div.1 hx
    exact ⟨b, hb, c, hc, hbc⟩
  let bOf : G → G := fun x => if hx : x ∈ B / C then (hex x hx).choose else 1
  let cOf : G → G := fun x => if hx : x ∈ B / C then (hex x hx).choose_spec.right.choose else 1
  have hbOf : ∀ {x}, x ∈ B / C → bOf x ∈ B := fun hx => by
    simp only [bOf, hx, ↓reduceDIte]
    exact (hex _ hx).choose_spec.left
  have hcOf : ∀ {x}, x ∈ B / C → cOf x ∈ C := fun hx => by
    simp only [cOf, hx, ↓reduceDIte]
    exact (hex _ hx).choose_spec.right.choose_spec.left
  have hdiv : ∀ {x}, x ∈ B / C → bOf x / cOf x = x := fun hx => by
    simp only [bOf, cOf, hx, ↓reduceDIte]
    exact (hex _ hx).choose_spec.right.choose_spec.right
  rw [← Finset.card_product, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : G × G => (p.fst / bOf p.snd, p.fst / cOf p.snd))
    ?_ ?_
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨ha, hx⟩
    exact Finset.mem_product.2
      ⟨Finset.div_mem_div ha (hbOf hx), Finset.div_mem_div ha (hcOf hx)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.1 hp₁ with ⟨_, hx₁⟩
    rcases Finset.mem_product.1 hp₂ with ⟨_, hx₂⟩
    have hfst : p₁.fst / bOf p₁.snd = p₂.fst / bOf p₂.snd := congrArg Prod.fst heq
    have hsnd : p₁.fst / cOf p₁.snd = p₂.fst / cOf p₂.snd := congrArg Prod.snd heq
    have hx_eq : p₁.snd = p₂.snd := by
      have h1 : (p₁.fst / bOf p₁.snd)⁻¹ * (p₁.fst / cOf p₁.snd) = p₁.snd := by
        calc (p₁.fst / bOf p₁.snd)⁻¹ * (p₁.fst / cOf p₁.snd)
            = (bOf p₁.snd * p₁.fst⁻¹) * (p₁.fst * (cOf p₁.snd)⁻¹) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
          _ = bOf p₁.snd * (p₁.fst⁻¹ * (p₁.fst * (cOf p₁.snd)⁻¹)) := mul_assoc _ _ _
          _ = bOf p₁.snd * (cOf p₁.snd)⁻¹ := by rw [inv_mul_cancel_left]
          _ = p₁.snd := by rw [← div_eq_mul_inv, hdiv hx₁]
      have h2 : (p₂.fst / bOf p₂.snd)⁻¹ * (p₂.fst / cOf p₂.snd) = p₂.snd := by
        calc (p₂.fst / bOf p₂.snd)⁻¹ * (p₂.fst / cOf p₂.snd)
            = (bOf p₂.snd * p₂.fst⁻¹) * (p₂.fst * (cOf p₂.snd)⁻¹) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
          _ = bOf p₂.snd * (p₂.fst⁻¹ * (p₂.fst * (cOf p₂.snd)⁻¹)) := mul_assoc _ _ _
          _ = bOf p₂.snd * (cOf p₂.snd)⁻¹ := by rw [inv_mul_cancel_left]
          _ = p₂.snd := by rw [← div_eq_mul_inv, hdiv hx₂]
      rw [← h1, ← h2, hfst, hsnd]
    have ha_eq : p₁.fst = p₂.fst := by
      rw [hx_eq] at hfst
      exact div_left_injective hfst
    exact Prod.ext ha_eq hx_eq

/-- **Product-quotient Ruzsa triangle inequality** over a commutative group `G`:
`#A * #(B * C) ≤ #(A * B) * #(A / C)`. -/
@[to_additive
/-- **Sum-difference Ruzsa triangle inequality** over an additive commutative group `G`:
`#A * #(B + C) ≤ #(A + B) * #(A - C)`. -/]
theorem ruzsa_triangle_mul {G : Type u} [CommGroup G] [DecidableEq G] (A B C : Finset G) :
    #A * #(B * C) ≤ #(A * B) * #(A / C) := by
  have h := ruzsa_triangle_div A C B⁻¹
  have h1 : C / B⁻¹ = B * C := by
    rw [div_inv_eq_mul, mul_comm]
  have h2 : A / B⁻¹ = A * B := div_inv_eq_mul A B
  rw [h1, h2, mul_comm #(A / C)] at h
  exact h

/-- **Ruzsa covering lemma** over an arbitrary group `G`: `A ⊆ Y * (B / B)` for some `Y ⊆ A`
with `#Y * #B ≤ #(A * B)`. -/
@[to_additive
/-- **Ruzsa covering lemma** over an arbitrary additive group `G`: `A ⊆ Y + (B - B)` for some
`Y ⊆ A` with `#Y * #B ≤ #(A + B)`. -/]
theorem ruzsa_covering_div {G : Type u} [Group G] [DecidableEq G] (A B : Finset G)
    (hB : B.Nonempty) :
    ∃ Y : Finset G, Y ⊆ A ∧ (A.Nonempty → Y.Nonempty) ∧
      A ⊆ Y * (B / B) ∧ #Y * #B ≤ #(A * B) := by
  classical
  let ℱ : Finset (Finset G) :=
    A.powerset.filter fun Y => ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → Disjoint (y₁ • B) (y₂ • B)
  have hℱ : ℱ.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset A, by simp⟩⟩
  obtain ⟨Y, hYℱ, hYmax⟩ := Finset.exists_max_image ℱ Finset.card hℱ
  have hYA : Y ⊆ A := Finset.mem_powerset.1 (Finset.mem_filter.1 hYℱ).left
  have hYdisj : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → Disjoint (y₁ • B) (y₂ • B) :=
    (Finset.mem_filter.1 hYℱ).right
  have hcover : A ⊆ Y * (B / B) := by
    intro a ha
    by_cases haY : a ∈ Y
    · obtain ⟨b₀, hb₀⟩ := hB
      have h1 : (1 : G) ∈ B / B := by
        rw [← div_self' b₀]
        exact Finset.div_mem_div hb₀ hb₀
      simpa only [mul_one] using Finset.mul_mem_mul haY h1
    · have hnotℱ : insert a Y ∉ ℱ := fun hins => by
        have hle := hYmax (insert a Y) hins
        rw [Finset.card_insert_of_notMem haY] at hle
        omega
      have hex : ∃ y ∈ Y, ¬ Disjoint (a • B) (y • B) := by
        by_contra hall
        push Not at hall
        apply hnotℱ
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset ha hYA), ?_⟩
        intro y₁ hy₁ y₂ hy₂ hne
        rcases Finset.mem_insert.1 hy₁ with rfl | hy₁' <;>
          rcases Finset.mem_insert.1 hy₂ with rfl | hy₂'
        · exact absurd rfl hne
        · exact hall y₂ hy₂'
        · exact (hall y₁ hy₁').symm
        · exact hYdisj y₁ hy₁' y₂ hy₂' hne
      obtain ⟨y, hyY, hnd⟩ := hex
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hz1, hz2⟩ := hnd
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_smul_finset.1 hz1
      obtain ⟨b₂, hb₂, heq⟩ := Finset.mem_smul_finset.1 hz2
      have ha_eq : a = y * (b₂ / b₁) := by
        have hmul : y * b₂ = a * b₁ := heq
        rw [div_eq_mul_inv, ← mul_assoc, hmul, mul_inv_cancel_right]
      rw [ha_eq]
      exact Finset.mul_mem_mul hyY (Finset.div_mem_div hb₂ hb₁)
  have hne : A.Nonempty → Y.Nonempty := by
    intro ⟨a, ha⟩
    have hmem := hcover ha
    obtain ⟨y, hy, _, _, _⟩ := Finset.mem_mul.1 hmem
    exact ⟨y, hy⟩
  have hcard : #Y * #B ≤ #(A * B) := by
    have hsub : Y.biUnion (fun y => y • B) ⊆ A * B := by
      intro z hz
      obtain ⟨y, hyY, hzy⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_smul_finset.1 hzy
      exact Finset.mul_mem_mul (hYA hyY) hbB
    have hbi : #(Y.biUnion fun y => y • B) = #Y * #B := by
      rw [Finset.card_biUnion (fun y₁ hy₁ y₂ hy₂ hne => hYdisj y₁ hy₁ y₂ hy₂ hne)]
      have hsmul (y : G) : #(y • B) = #B := by
        rw [Finset.smul_finset_def]
        exact Finset.card_image_of_injective B (mul_right_injective y)
      simp only [hsmul, Finset.sum_const, smul_eq_mul]
    rw [← hbi]
    exact Finset.card_le_card hsub
  exact ⟨Y, hYA, hne, hcover, hcard⟩

private lemma exists_min_ratio {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f g : α → ℕ) (hg : ∀ x ∈ S, 0 < g x) :
    ∃ x ∈ S, ∀ y ∈ S, f x * g y ≤ f y * g x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx, hxmin⟩ := ih hs fun z hz => hg z (Finset.mem_insert_of_mem hz)
      by_cases hcmp : f a * g x ≤ f x * g a
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hys
        · exact le_rfl
        · have hgx : 0 < g x := hg x (Finset.mem_insert_of_mem hx)
          have hxy := hxmin y hys
          have hmul : f a * g y * g x ≤ f y * g a * g x := by
            calc f a * g y * g x = (f a * g x) * g y := by ring
              _ ≤ (f x * g a) * g y := Nat.mul_le_mul_right (g y) hcmp
              _ = (f x * g y) * g a := by ring
              _ ≤ (f y * g x) * g a := Nat.mul_le_mul_right (g a) hxy
              _ = f y * g a * g x := by ring
          exact Nat.le_of_mul_le_mul_right hmul hgx
      · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hys
        · omega
        · exact hxmin y hys
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => by
        rw [Finset.mem_singleton.1 hy]⟩

@[to_additive]
private lemma petridis_relative_mul {G : Type u} [CommGroup G] [DecidableEq G]
    {X B M N : Finset G} (hmin : ∀ U, U ⊆ X → U.Nonempty → #(X * B) * #U ≤ #(U * B) * #X)
    (hMN : M * B ⊆ N) (C : Finset G) :
    #((X * B * C) \ N) * #X ≤ #(X * B) * #((X * C) \ M) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C hc ih =>
    let U : Finset G := X.filter fun x => x * c ∈ X * C ∨ x * c ∈ M
    have hUX : U ⊆ X := Finset.filter_subset _ X
    have hUB : U * B ⊆ X * B := Finset.mul_subset_mul_right hUX
    have hcard_rhs :
        #((X * insert c C) \ M) = #((X * C) \ M) + (#X - #U) := by
      have hunion :
          (X * insert c C) \ M = ((X * C) \ M) ∪ (X \ U).image (· * c) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_mul,
          Finset.mem_insert, U, Finset.mem_filter]
        constructor
        · rintro ⟨⟨x, hx, d, hdc | hd, rfl⟩, hyM⟩
          · rw [hdc] at hyM ⊢
            by_cases hxc : x * c ∈ X * C
            · exact Or.inl ⟨Finset.mem_mul.1 hxc, hyM⟩
            · refine Or.inr ⟨x, ⟨hx, fun h => ?_⟩, rfl⟩
              rcases h.right with h1 | h2
              · exact hxc (Finset.mem_mul.2 h1)
              · exact hyM h2
          · exact Or.inl ⟨⟨x, hx, d, hd, rfl⟩, hyM⟩
        · rintro (⟨⟨x, hx, d, hd, rfl⟩, hyM⟩ | ⟨x, ⟨hx, hnot⟩, rfl⟩)
          · exact ⟨⟨x, hx, d, Or.inr hd, rfl⟩, hyM⟩
          · refine ⟨⟨x, hx, c, Or.inl rfl, rfl⟩, fun hM => hnot ⟨hx, Or.inr hM⟩⟩
      have hdisj : Disjoint ((X * C) \ M) ((X \ U).image (· * c)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy2
        have hxX : x ∈ X := (Finset.mem_sdiff.1 hx).left
        have hxU : x ∉ U := (Finset.mem_sdiff.1 hx).right
        exact hxU (Finset.mem_filter.2 ⟨hxX, Or.inl (Finset.mem_sdiff.1 hy1).left⟩)
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (mul_left_injective c), Finset.card_sdiff_of_subset hUX]
    have hcard_lhs :
        #((X * B * insert c C) \ N) ≤ #((X * B * C) \ N) + (#(X * B) - #(U * B)) := by
      have hsub :
          (X * B * insert c C) \ N ⊆ ((X * B * C) \ N) ∪ ((X * B) \ (U * B)).image (· * c) := by
        intro z hz
        obtain ⟨hz1, hzN⟩ := Finset.mem_sdiff.1 hz
        obtain ⟨w, hw, d, hd, rfl⟩ := Finset.mem_mul.1 hz1
        rcases Finset.mem_insert.1 hd with hdc | hdC
        · rw [hdc] at hzN ⊢
          by_cases hwUB : w ∈ U * B
          · obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_mul.1 hwUB
            rcases (Finset.mem_filter.1 hu).right with hucC | hucM
            · obtain ⟨x', hx', c', hc', hEq⟩ := Finset.mem_mul.1 hucC
              have hmem : u * b * c ∈ X * B * C := by
                have hrew : u * b * c = (x' * b) * c' := by
                  calc u * b * c = (u * c) * b := by ac_rfl
                    _ = (x' * c') * b := by rw [hEq]
                    _ = (x' * b) * c' := by ac_rfl
                rw [hrew]
                exact Finset.mul_mem_mul (Finset.mul_mem_mul hx' hb) hc'
              exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hmem, hzN⟩)
            · exfalso
              have hmemN : u * b * c ∈ N := by
                have hrew : u * b * c = (u * c) * b := by ac_rfl
                rw [hrew]
                exact hMN (Finset.mul_mem_mul hucM hb)
              exact hzN hmemN
          · exact Finset.mem_union_right _
              (Finset.mem_image.2 ⟨w, Finset.mem_sdiff.2 ⟨hw, hwUB⟩, rfl⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.2 ⟨Finset.mul_mem_mul hw hdC, hzN⟩)
      calc #((X * B * insert c C) \ N)
          ≤ #(((X * B * C) \ N) ∪ ((X * B) \ (U * B)).image (· * c)) :=
            Finset.card_le_card hsub
        _ ≤ #((X * B * C) \ N) + #(((X * B) \ (U * B)).image (· * c)) :=
            Finset.card_union_le _ _
        _ = #((X * B * C) \ N) + (#(X * B) - #(U * B)) := by
            rw [Finset.card_image_of_injective _ (mul_left_injective c),
              Finset.card_sdiff_of_subset hUB]
    have hstep : (#(X * B) - #(U * B)) * #X ≤ #(X * B) * (#X - #U) := by
      have hU_le : #U ≤ #X := Finset.card_le_card hUX
      have hUB_le : #(U * B) ≤ #(X * B) := Finset.card_le_card hUB
      have hratio : #(X * B) * #U ≤ #(U * B) * #X := by
        rcases U.eq_empty_or_nonempty with hU0 | hUne
        · simp [hU0]
        · exact hmin U hUX hUne
      rw [Nat.sub_mul, Nat.mul_sub]
      exact Nat.sub_le_sub_left hratio (#(X * B) * #X)
    rw [hcard_rhs, Nat.mul_add]
    calc #((X * B * insert c C) \ N) * #X
        ≤ (#((X * B * C) \ N) + (#(X * B) - #(U * B))) * #X :=
          Nat.mul_le_mul_right #X hcard_lhs
      _ = #((X * B * C) \ N) * #X + (#(X * B) - #(U * B)) * #X := Nat.add_mul _ _ _
      _ ≤ #(X * B) * #((X * C) \ M) + #(X * B) * (#X - #U) := Nat.add_le_add ih hstep

/-- **Petridis's submultiplicative doubling lemma** in exact division-free `ℕ` arithmetic. -/
@[to_additive
/-- **Petridis's submultiplicative sumset lemma** in exact division-free `ℕ` arithmetic. -/]
theorem petridis_mul {G : Type u} [CommGroup G] [DecidableEq G] {A : Finset G}
    (hA : A.Nonempty) (B : Finset G) :
    ∃ X : Finset G, X ⊆ A ∧ X.Nonempty ∧ #(X * B) * #A ≤ #(A * B) * #X ∧
      (∀ C : Finset G, #(X * B * C) * #X ≤ #(X * B) * #(X * C)) ∧
      (∀ h : ℕ, #(X * B ^ h) * #A ^ h ≤ #(A * B) ^ h * #X) := by
  classical
  let 𝒮 : Finset (Finset G) := A.powerset.filter Finset.Nonempty
  have hA𝒮 : A ∈ 𝒮 := Finset.mem_filter.2 ⟨Finset.mem_powerset_self A, hA⟩
  obtain ⟨X, hX𝒮, hXmin⟩ := exists_min_ratio 𝒮 ⟨A, hA𝒮⟩ (fun U => #(U * B)) Finset.card
    fun U hU => (Finset.mem_filter.1 hU).right.card_pos
  have hXA : X ⊆ A := Finset.mem_powerset.1 (Finset.mem_filter.1 hX𝒮).left
  have hXne : X.Nonempty := (Finset.mem_filter.1 hX𝒮).right
  have hmin : ∀ U, U ⊆ X → U.Nonempty → #(X * B) * #U ≤ #(U * B) * #X := fun U hUX hUne =>
    hXmin U (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hUX.trans hXA), hUne⟩)
  have hratioA : #(X * B) * #A ≤ #(A * B) * #X := hXmin A hA𝒮
  have hC : ∀ C : Finset G, #(X * B * C) * #X ≤ #(X * B) * #(X * C) := fun C => by
    simpa only [Finset.sdiff_empty] using
      petridis_relative_mul hmin (by simp : (∅ : Finset G) * B ⊆ ∅) C
  have hpow : ∀ h : ℕ, #(X * B ^ h) * #A ^ h ≤ #(A * B) ^ h * #X := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      have hrew : X * B ^ (h + 1) = X * B * B ^ h := by
        rw [pow_succ', mul_assoc]
      rw [hrew, pow_succ', pow_succ']
      have h1 : #(X * B * B ^ h) * #X * #A ^ (h + 1) ≤
          #(A * B) * #(A * B) ^ h * #X * #X := by
        calc #(X * B * B ^ h) * #X * #A ^ (h + 1)
            ≤ (#(X * B) * #(X * B ^ h)) * #A ^ (h + 1) :=
              Nat.mul_le_mul_right _ (hC (B ^ h))
          _ = (#(X * B) * #A) * (#(X * B ^ h) * #A ^ h) := by rw [pow_succ']; ring
          _ ≤ (#(A * B) * #X) * (#(A * B) ^ h * #X) :=
              Nat.mul_le_mul hratioA ih
          _ = #(A * B) * #(A * B) ^ h * #X * #X := by ring
      have h2 : (#(X * B * B ^ h) * (#A * #A ^ h)) * #X ≤
          (#(A * B) * #(A * B) ^ h * #X) * #X := by
        calc (#(X * B * B ^ h) * (#A * #A ^ h)) * #X
            = #(X * B * B ^ h) * #X * #A ^ (h + 1) := by rw [pow_succ']; ring
          _ ≤ #(A * B) * #(A * B) ^ h * #X * #X := h1
      exact Nat.le_of_mul_le_mul_right h2 hXne.card_pos
  exact ⟨X, hXA, hXne, hratioA, hC, hpow⟩

/-- **Plünnecke–Ruzsa inequality** in exact division-free `ℕ` arithmetic. -/
@[to_additive
/-- **Plünnecke–Ruzsa inequality** over any additive commutative group `G` in exact `ℕ`. -/]
theorem plunnecke_ruzsa_mul {G : Type u} [CommGroup G] [DecidableEq G] {A : Finset G}
    (hA : A.Nonempty) (B : Finset G) (k l : ℕ) :
    #(B ^ k / B ^ l) * #A ^ (k + l) ≤ #(A * B) ^ (k + l) * #A ∧
      (1 ≤ k + l → #(B ^ k / B ^ l) * #A ^ (k + l - 1) ≤ #(A * B) ^ (k + l)) := by
  obtain ⟨X, hXA, hXne, _, _, hpow⟩ := petridis_mul hA B
  have htri := ruzsa_triangle_div X⁻¹ (B ^ k) (B ^ l)
  have hinv_div (S : Finset G) : #(X⁻¹ / S) = #(X * S) := by
    have heq : X⁻¹ / S = (X * S)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv_rev, mul_comm]
    rw [heq, Finset.card_inv]
  rw [Finset.card_inv, hinv_div, hinv_div] at htri
  have hmain : #(B ^ k / B ^ l) * #A ^ (k + l) ≤ #(A * B) ^ (k + l) * #X := by
    have hmul : (#(B ^ k / B ^ l) * #A ^ (k + l)) * #X ≤
        (#(A * B) ^ (k + l) * #X) * #X := by
      calc (#(B ^ k / B ^ l) * #A ^ (k + l)) * #X
          = (#X * #(B ^ k / B ^ l)) * #A ^ (k + l) := by ring
        _ ≤ (#(X * B ^ k) * #(X * B ^ l)) * #A ^ (k + l) :=
            Nat.mul_le_mul_right _ htri
        _ = (#(X * B ^ k) * #A ^ k) * (#(X * B ^ l) * #A ^ l) := by rw [pow_add]; ring
        _ ≤ (#(A * B) ^ k * #X) * (#(A * B) ^ l * #X) :=
            Nat.mul_le_mul (hpow k) (hpow l)
        _ = (#(A * B) ^ (k + l) * #X) * #X := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_right hmul hXne.card_pos
  have h1 : #(B ^ k / B ^ l) * #A ^ (k + l) ≤ #(A * B) ^ (k + l) * #A :=
    hmain.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hXA))
  refine ⟨h1, fun hkl => ?_⟩
  have hpow_split : #A ^ (k + l) = #A ^ (k + l - 1) * #A := by
    rw [← pow_succ, Nat.sub_add_cancel hkl]
  rw [hpow_split, ← mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_right h1 hA.card_pos

/-- Product-set bound from quotient set (`#A * #(A * A) ≤ #(A / A) ^ 2`), valid for all `A`. -/
@[to_additive
/-- Sumset bound from difference set (`#A * #(A + A) ≤ #(A - A) ^ 2`), valid for all `A`. -/]
theorem card_mul_self_le_sq_card_div {G : Type u} [CommGroup G] [DecidableEq G] (A : Finset G) :
    #A * #(A * A) ≤ #(A / A) ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have h := (plunnecke_ruzsa_mul hA A⁻¹ 2 0).right (by omega)
    have h1 : (A⁻¹) ^ 2 / (A⁻¹) ^ 0 = (A * A)⁻¹ := by
      simp [pow_two, div_one, mul_inv_rev]
    have h2 : A * A⁻¹ = A / A := (div_eq_mul_inv A A).symm
    rw [h1, Finset.card_inv, h2] at h
    simpa [mul_comm] using h

/-- **Relative Petridis / Katz–Shen large-subset two-summand Plünnecke lemma** in exact `ℕ`. -/
@[to_additive
/-- **Relative Petridis / Katz–Shen large-subset two-summand Plünnecke lemma** in exact `ℕ`. -/]
theorem petridis_katz_shen_subset_mul {G : Type u} [CommGroup G] [DecidableEq G]
    (X B₁ B₂ : Finset G) {r s : ℕ} :
    ∃ X' : Finset G, X' ⊆ X ∧ (s - r) * #X ≤ s * #X' ∧
      r * #X * #(X' * B₁ * B₂) ≤ s * #(X * B₁) * #(X * B₂) := by
  classical
  have hstrong : ∀ m : ℕ, ∀ S : Finset G, S ⊆ X → #(X \ S) = m →
      r * #X * #(S * B₁ * B₂) ≤ s * #(X * B₁) * #(S * B₂) →
      ∃ X' : Finset G, X' ⊆ X ∧ (s - r) * #X ≤ s * #X' ∧
        r * #X * #(X' * B₁ * B₂) ≤ s * #(X * B₁) * #(X' * B₂) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hSX hm hinv
      by_cases hdone : s * #(X \ S) ≤ r * #X
      · refine ⟨S, hSX, ?_, hinv⟩
        have hsum : #(X \ S) + #S = #X := Finset.card_sdiff_add_card_eq_card hSX
        have hmul : s * #(X \ S) + s * #S = s * #X := by rw [← Nat.mul_add, hsum]
        rw [Nat.sub_mul]
        omega
      · have hgt : r * #X < s * #(X \ S) := Nat.lt_of_not_ge hdone
        have hXS_pos : 0 < #(X \ S) := by
          by_contra h0
          have heq : #(X \ S) = 0 := Nat.eq_zero_of_not_pos h0
          rw [heq, mul_zero] at hgt
          exact Nat.not_lt_zero _ hgt
        have hXS_ne : (X \ S).Nonempty := Finset.card_pos.1 hXS_pos
        let 𝒮 : Finset (Finset G) := (X \ S).powerset.filter Finset.Nonempty
        have hXS_mem : X \ S ∈ 𝒮 :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset_self (X \ S), hXS_ne⟩
        obtain ⟨Z, hZ𝒮, hZmin⟩ := exists_min_ratio 𝒮 ⟨X \ S, hXS_mem⟩
          (fun U => #(U * B₁)) Finset.card
          fun U hU => (Finset.mem_filter.1 hU).right.card_pos
        have hZXS : Z ⊆ X \ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hZ𝒮).left
        have hZne : Z.Nonempty := (Finset.mem_filter.1 hZ𝒮).right
        have hZmin' : ∀ U, U ⊆ Z → U.Nonempty → #(Z * B₁) * #U ≤ #(U * B₁) * #Z :=
          fun U hUZ hUne => hZmin U
            (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hUZ.trans hZXS), hUne⟩)
        have hZratio : r * #X * #(Z * B₁) ≤ s * #(X * B₁) * #Z := by
          have h1 : #(Z * B₁) * #(X \ S) ≤ #((X \ S) * B₁) * #Z := hZmin (X \ S) hXS_mem
          have h2 : #((X \ S) * B₁) ≤ #(X * B₁) :=
            Finset.card_le_card (Finset.mul_subset_mul_right Finset.sdiff_subset)
          have h3 : #(Z * B₁) * #(X \ S) ≤ #(X * B₁) * #Z :=
            h1.trans (Nat.mul_le_mul_right #Z h2)
          have h4 : (r * #X * #(Z * B₁)) * #(X \ S) ≤ (s * #(X * B₁) * #Z) * #(X \ S) := by
            calc (r * #X * #(Z * B₁)) * #(X \ S)
                = r * #X * (#(Z * B₁) * #(X \ S)) := by ring
              _ ≤ (s * #(X \ S)) * (#(X * B₁) * #Z) := Nat.mul_le_mul hgt.le h3
              _ = (s * #(X * B₁) * #Z) * #(X \ S) := by ring
          exact Nat.le_of_mul_le_mul_right h4 hXS_pos
        have hMN : (S * B₂) * B₁ ⊆ S * B₁ * B₂ := by
          rw [mul_assoc, mul_comm B₂ B₁, ← mul_assoc]
        have hrel := petridis_relative_mul hZmin' hMN B₂
        have hstep :
            r * #X * #((Z * B₁ * B₂) \ (S * B₁ * B₂)) ≤
              s * #(X * B₁) * #((Z * B₂) \ (S * B₂)) := by
          have hmul : (r * #X * #((Z * B₁ * B₂) \ (S * B₁ * B₂))) * #Z ≤
              (s * #(X * B₁) * #((Z * B₂) \ (S * B₂))) * #Z := by
            calc (r * #X * #((Z * B₁ * B₂) \ (S * B₁ * B₂))) * #Z
                = r * #X * (#((Z * B₁ * B₂) \ (S * B₁ * B₂)) * #Z) := by ring
              _ ≤ r * #X * (#(Z * B₁) * #((Z * B₂) \ (S * B₂))) :=
                  Nat.mul_le_mul_left _ hrel
              _ = (r * #X * #(Z * B₁)) * #((Z * B₂) \ (S * B₂)) := by ring
              _ ≤ (s * #(X * B₁) * #Z) * #((Z * B₂) \ (S * B₂)) :=
                  Nat.mul_le_mul_right _ hZratio
              _ = (s * #(X * B₁) * #((Z * B₂) \ (S * B₂))) * #Z := by ring
          exact Nat.le_of_mul_le_mul_right hmul hZne.card_pos
        have hSZ_sub : S ∪ Z ⊆ X :=
          Finset.union_subset hSX (hZXS.trans Finset.sdiff_subset)
        have hcard_lt : #(X \ (S ∪ Z)) < m := by
          rw [← hm]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
          · intro x hx
            exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx).left,
              fun hxS => (Finset.mem_sdiff.1 hx).right (Finset.mem_union_left Z hxS)⟩
          · intro heq
            obtain ⟨z, hz⟩ := hZne
            have hz1 : z ∈ X \ S := hZXS hz
            rw [← heq] at hz1
            exact (Finset.mem_sdiff.1 hz1).right (Finset.mem_union_right S hz)
        have hunion_card (A₁ A₂ : Finset G) : #(A₁ ∪ A₂) = #A₁ + #(A₂ \ A₁) := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_self_eq_union]
        have hinv' :
            r * #X * #((S ∪ Z) * B₁ * B₂) ≤ s * #(X * B₁) * #((S ∪ Z) * B₂) := by
          rw [Finset.union_mul, Finset.union_mul, Finset.union_mul, hunion_card, hunion_card,
            Nat.mul_add, Nat.mul_add]
          exact Nat.add_le_add hinv hstep
        exact ih #(X \ (S ∪ Z)) hcard_lt (S ∪ Z) hSZ_sub rfl hinv'
  obtain ⟨X', hX'X, hX'card, hX'bound⟩ := hstrong #X ∅ (Finset.empty_subset X) (by simp) (by simp)
  exact ⟨X', hX'X, hX'card,
    hX'bound.trans (Nat.mul_le_mul_left _
      (Finset.card_le_card (Finset.mul_subset_mul_right hX'X)))⟩

/-! ### Part B. Pure-`ℤ` Sárközy (2005) & Garaev (2008) All-Field Large-Set Pincer -/

private lemma sum_mul_sq_le_sq_mul_sq_int {ι : Type*} (s : Finset ι) (f g : ι → ℤ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
        2 * ((∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have hpt (i j : ι) :
        (f i * g j - f j * g i) ^ 2 =
          f i ^ 2 * g j ^ 2 + f j ^ 2 * g i ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ s, ∑ j ∈ s, f i ^ 2 * g j ^ 2 = (∑ i ∈ s, f i ^ 2) * ∑ j ∈ s, g j ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i ∈ s, ∑ j ∈ s, f j ^ 2 * g i ^ 2 = (∑ j ∈ s, f j ^ 2) * ∑ i ∈ s, g i ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * ((f i * g i) * (f j * g j)) =
        2 * (∑ i ∈ s, f i * g i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [h1, h2, h3]; ring
  linarith

/-- **Pure-`ℤ` multiplicative shift-orthogonality identity** over every finite field `F`: for any
zero-sum function `u : F → ℤ` and any `D : Finset F`, averaging the squared shift sum
`(∑ d ∈ D, u (x - c * d)) ^ 2` over all nonzero dilates `c ∈ F \ {0}` and `x ∈ F` equals
`#D * (|F| - #D) * ∑ y, u y ^ 2`. -/
theorem sum_erase_zero_sq_sum_sub_mul_eq (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (D : Finset F) (u : F → ℤ) (hu : ∑ x : F, u x = 0) :
    ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 =
      (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ y : F, u y ^ 2 := by
  let q : ℤ := Fintype.card F
  have hexp (c : F) (x : F) :
      (∑ d ∈ D, u (x - c * d)) ^ 2 = ∑ d₁ ∈ D, ∑ d₂ ∈ D, u (x - c * d₁) * u (x - c * d₂) := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
  simp_rw [hexp]
  have hswap :
      ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          u (x - c * d₁) * u (x - c * d₂) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ y : F, u y * ∑ c ∈ Finset.univ.erase (0 : F),
          u (y + c * (d₁ - d₂)) := by
    calc ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
            u (x - c * d₁) * u (x - c * d₂)
        = ∑ c ∈ Finset.univ.erase (0 : F), ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ x : F,
            u (x - c * d₁) * u (x - c * d₂) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F,
            u (x - c * d₁) * u (x - c * d₂) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ c ∈ Finset.univ.erase (0 : F), ∑ y : F,
            u y * u (y + c * (d₁ - d₂)) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ =>
            Finset.sum_congr rfl fun c _ => ?_
          have hbij := Equiv.sum_comp (Equiv.addRight (c * d₁))
            (fun x : F => u (x - c * d₁) * u (x - c * d₂))
          rw [← hbij]
          refine Finset.sum_congr rfl fun y _ => ?_
          change u ((y + c * d₁) - c * d₁) * u ((y + c * d₁) - c * d₂) = _
          rw [add_sub_cancel_right]
          congr 2; ring
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ y : F, u y * ∑ c ∈ Finset.univ.erase (0 : F),
            u (y + c * (d₁ - d₂)) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hinner (d₁ d₂ : F) :
      ∑ y : F, u y * ∑ c ∈ Finset.univ.erase (0 : F), u (y + c * (d₁ - d₂)) =
        (if d₁ = d₂ then q - 1 else -1) * ∑ y : F, u y ^ 2 := by
    by_cases hd : d₁ = d₂
    · subst hd
      simp only [sub_self, mul_zero, add_zero, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_one]
      dsimp only [q]; ring
    · simp only [hd, ↓reduceIte, neg_one_mul, ← Finset.sum_neg_distrib]
      have hdiff : d₁ - d₂ ≠ 0 := sub_ne_zero.2 hd
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsum_c : ∑ c ∈ Finset.univ.erase (0 : F), u (y + c * (d₁ - d₂)) = -u y := by
        have hbij :
            ∑ c ∈ Finset.univ.erase (0 : F), u (y + c * (d₁ - d₂)) =
              ∑ z ∈ Finset.univ.erase y, u z := by
          refine Finset.sum_bij (fun c _ => y + c * (d₁ - d₂)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro c hc
            refine Finset.mem_erase.2 ⟨fun heq => ?_, Finset.mem_univ _⟩
            have hc0 : c * (d₁ - d₂) = 0 := by
              have := congrArg (· - y) heq
              simpa using this
            exact (Finset.mem_erase.1 hc).left ((mul_eq_zero.1 hc0).resolve_right hdiff)
          · intro c₁ _ c₂ _ heq
            have h1 : c₁ * (d₁ - d₂) = c₂ * (d₁ - d₂) := add_left_cancel heq
            exact mul_right_cancel₀ hdiff h1
          · intro z hz
            refine ⟨(z - y) * (d₁ - d₂)⁻¹, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · exact mul_ne_zero (sub_ne_zero.2 (Finset.mem_erase.1 hz).left) (inv_ne_zero hdiff)
            · rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one, add_sub_cancel]
        rw [hbij]
        have hadd := Finset.add_sum_erase Finset.univ u (Finset.mem_univ y)
        linarith
      rw [hsum_c]; ring
  simp_rw [hinner, ← Finset.sum_mul]
  congr 1
  have hsum_ite :
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, (if d₁ = d₂ then q - 1 else (-1 : ℤ)) =
        (#D : ℤ) * (q - (#D : ℤ)) := by
    have hrow (d₁ : F) (hd₁ : d₁ ∈ D) :
        ∑ d₂ ∈ D, (if d₁ = d₂ then q - 1 else (-1 : ℤ)) = q - (#D : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hf1 : #(D.filter fun d₂ => d₁ = d₂) = 1 := by
        have : (D.filter fun d₂ => d₁ = d₂) = {d₁} := by
          ext d₂
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.right.symm, fun h => ⟨h ▸ hd₁, h.symm⟩⟩
        rw [this, Finset.card_singleton]
      have hf2 : #(D.filter fun d₂ => ¬ d₁ = d₂) = #D - 1 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := D) (p := fun d₂ => d₁ = d₂)
        rw [hf1] at hpart
        omega
      have hD1 : 1 ≤ #D := Finset.card_pos.2 ⟨d₁, hd₁⟩
      rw [hf1, hf2, Nat.cast_sub hD1, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ite, Nat.cast_sub (Finset.card_le_univ D)]

private lemma sarkozy_zero_sum_operator_sq_le (F : Type u) [Field F] [Fintype F]
    (A C D : Finset F) (hC0 : (0 : F) ∉ C) (u : F → ℤ) (hu : ∑ x : F, u x = 0) :
    ((Fintype.card F : ℤ) * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d)) ^ 2 ≤
      ((Fintype.card F : ℤ) * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
        ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ x : F, u x ^ 2) := by
  classical
  let q : ℤ := Fintype.card F
  let φ : F → ℤ := fun x => if x ∈ A then q - (#A : ℤ) else -(#A : ℤ)
  let ψ : F → ℤ := fun x => ∑ c ∈ C, ∑ d ∈ D, u (x - c * d)
  have hL : ∑ x : F, φ x * ψ x = q * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d) := by
    have hsplit : ∀ x : F, φ x * ψ x =
        (if x ∈ A then q * ψ x else 0) - (#A : ℤ) * ψ x := fun x => by
      dsimp only [φ]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum]
    have hzero : ∑ x : F, ψ x = 0 := by
      simp only [ψ]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      have heq := Equiv.sum_comp (Equiv.subRight (c * d)) u
      exact heq.trans hu
    rw [hzero, mul_zero, sub_zero]
  have hφ_sq : ∑ x : F, φ x ^ 2 = q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ) := by
    have hA_le : #A ≤ Fintype.card F := Finset.card_le_univ A
    have hsplit : ∀ x : F, φ x ^ 2 =
        if x ∈ A then (q - (#A : ℤ)) ^ 2 else (#A : ℤ) ^ 2 := fun x => by
      dsimp only [φ]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hc1 : #(Finset.univ.filter fun x : F => x ∈ A) = #A := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hc2 : #(Finset.univ.filter fun x : F => x ∉ A) = Fintype.card F - #A := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (p := fun x => x ∈ A)
      rw [hc1, Finset.card_univ] at hpart
      omega
    rw [hc1, hc2, Nat.cast_sub hA_le]
    dsimp only [q]
    ring
  have hψ_cs :
      ∑ x : F, ψ x ^ 2 ≤
        (#C : ℤ) * ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
    have hx_cs (x : F) :
        ψ x ^ 2 ≤ (#C : ℤ) * ∑ c ∈ C, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
      have h := sum_mul_sq_le_sq_mul_sq_int C (fun _ => (1 : ℤ)) (fun c => ∑ d ∈ D, u (x - c * d))
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ψ] using h
    calc ∑ x : F, ψ x ^ 2
        ≤ ∑ x : F, (#C : ℤ) * ∑ c ∈ C, (∑ d ∈ D, u (x - c * d)) ^ 2 :=
          Finset.sum_le_sum fun x _ => hx_cs x
      _ = (#C : ℤ) * ∑ c ∈ C, ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (#C : ℤ) * ∑ c ∈ Finset.univ.erase (0 : F), ∑ x : F, (∑ d ∈ D, u (x - c * d)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun c hc => Finset.mem_erase.2 ⟨fun h0 => hC0 (h0 ▸ hc), Finset.mem_univ c⟩)
            fun c _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_eq := sum_erase_zero_sq_sum_sub_mul_eq F D u hu
  have hcs := sum_mul_sq_le_sq_mul_sq_int Finset.univ φ ψ
  rw [hL, hφ_sq] at hcs
  have hφ_nn : 0 ≤ q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ) := by positivity
  calc (q * ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d)) ^ 2
      ≤ (q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) * ∑ x : F, ψ x ^ 2 := hcs
    _ ≤ (q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
          ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) * ∑ y : F, u y ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hφ_nn
        rw [hE_eq] at hψ_cs
        simpa only [mul_assoc] using hψ_cs

/-- **Pure-`ℤ` Sárközy `a + b = c * d` discrepancy inequality** over every finite field `F`. -/
theorem sarkozy_card_add_eq_mul_sq_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A B C D : Finset F) (hC0 : (0 : F) ∉ C) :
    (((Fintype.card F *
        ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd} : ℕ) : ℤ) -
      (#A * #B * #C * #D : ℤ)) ^ 2 ≤
      ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
        #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
  let q : ℤ := Fintype.card F
  let u : F → ℤ := fun y => if -y ∈ B then q - (#B : ℤ) else -(#B : ℤ)
  have hu_sum : ∑ y : F, u y = 0 := by
    have hsplit : ∀ y : F, u y = (if -y ∈ B then q else 0) - (#B : ℤ) := fun y => by
      dsimp only [u]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hneg : ∑ y : F, (if -y ∈ B then q else 0) = (#B : ℤ) * q := by
      have hbij := Equiv.sum_comp (Equiv.neg F) (fun y : F => if y ∈ B then q else 0)
      simpa only [Equiv.neg_apply, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul] using hbij
    rw [hneg]; dsimp only [q]; ring
  have hu_sq : ∑ y : F, u y ^ 2 = q * (#B : ℤ) * ((Fintype.card F - #B : ℕ) : ℤ) := by
    have hB_le : #B ≤ Fintype.card F := Finset.card_le_univ B
    have heq : ∑ y : F, u y ^ 2 =
        ∑ y : F, (if y ∈ B then (q - (#B : ℤ)) ^ 2 else (#B : ℤ) ^ 2) := by
      rw [← Equiv.sum_comp (Equiv.neg F)
        (fun y : F => if y ∈ B then (q - (#B : ℤ)) ^ 2 else (#B : ℤ) ^ 2)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [u, Equiv.neg_apply]
      split_ifs <;> ring
    rw [heq, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : #(Finset.univ.filter fun y : F => y ∈ B) = #B := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hc2 : #(Finset.univ.filter fun y : F => y ∉ B) = Fintype.card F - #B := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (p := fun y => y ∈ B)
      rw [hc1, Finset.card_univ] at hpart
      omega
    rw [hc1, hc2, Nat.cast_sub hB_le]
    dsimp only [q]; ring
  let N : ℕ := ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd}
  have hN_eq :
      ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, (if -(a - c * d) ∈ B then (1 : ℤ) else 0) = (N : ℤ) := by
    have h1 : ∀ a ∈ A, ∀ c ∈ C, ∀ d ∈ D,
        (if -(a - c * d) ∈ B then (1 : ℤ) else 0) =
          ∑ b ∈ B, if a + b = c * d then (1 : ℤ) else 0 := fun a _ c _ d _ => by
      by_cases hmem : -(a - c * d) ∈ B
      · rw [ite_eq_left hmem, Finset.sum_eq_single (-(a - c * d))]
        · simp
        · intro b _ hne
          rw [ite_eq_right]
          intro heq
          apply hne
          linear_combination heq
        · intro h; exact absurd hmem h
      · rw [ite_eq_right hmem]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [ite_eq_right]
        intro heq
        have hb_eq : b = -(a - c * d) := by linear_combination heq
        exact hmem (hb_eq ▸ hb)
    calc ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, (if -(a - c * d) ∈ B then (1 : ℤ) else 0)
        = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, if a + b = c * d then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc =>
            Finset.sum_congr rfl fun d hd => h1 a ha c hc d hd
      _ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, if a + b = c * d then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hinner (c : F) :
              ∑ d ∈ D, ∑ b ∈ B, (if a + b = c * d then (1 : ℤ) else 0) =
                ∑ b ∈ B, ∑ d ∈ D, (if a + b = c * d then (1 : ℤ) else 0) := Finset.sum_comm
          rw [Finset.sum_congr rfl fun c _ => hinner c, Finset.sum_comm]
      _ = ∑ ab ∈ A ×ˢ B, ∑ cd ∈ C ×ˢ D,
            if ab.fst + ab.snd = cd.fst * cd.snd then (1 : ℤ) else 0 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          exact (Finset.sum_product (s := C) (t := D)
            (f := fun cd : F × F => if a + b = cd.fst * cd.snd then (1 : ℤ) else 0)).symm
      _ = (N : ℤ) := by
          simp only [N, Nat.cast_sum, Finset.sum_boole]
  have hsum_u :
      ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, u (a - c * d) = q * (N : ℤ) - (#A * #B * #C * #D : ℤ) := by
    have hpt (a c d : F) :
        u (a - c * d) = q * (if -(a - c * d) ∈ B then (1 : ℤ) else 0) - (#B : ℤ) := by
      dsimp only [u]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hN_eq]
    ring
  have hop := sarkozy_zero_sum_operator_sq_le F A C D hC0 u hu_sum
  rw [hsum_u, hu_sq] at hop
  have hq2_pos : (0 : ℤ) < q ^ 2 := by
    have hq_pos : (0 : ℤ) < q := Int.natCast_pos.2 Fintype.card_pos
    positivity
  have hmul :
      q ^ 2 * (((Fintype.card F * N : ℕ) : ℤ) - (#A * #B * #C * #D : ℤ)) ^ 2 ≤
        q ^ 2 * ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
          #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
    calc q ^ 2 * (((Fintype.card F * N : ℕ) : ℤ) - (#A * #B * #C * #D : ℤ)) ^ 2
        = (q * (q * (N : ℤ) - (#A * #B * #C * #D : ℤ))) ^ 2 := by
          simp only [q, Nat.cast_mul]; ring
      _ ≤ (q * (#A : ℤ) * ((Fintype.card F - #A : ℕ) : ℤ)) *
            ((#C : ℤ) * (#D : ℤ) * ((Fintype.card F - #D : ℕ) : ℤ) *
              (q * (#B : ℤ) * ((Fintype.card F - #B : ℕ) : ℤ))) := hop
      _ = q ^ 2 * ((#A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) *
            #C * #D * (Fintype.card F - #D) : ℕ) : ℤ) := by
          simp only [Nat.cast_mul]; ring
  exact le_of_mul_le_mul_left hmul hq2_pos

private lemma sarkozy_zero_free_bound (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hC0 : (0 : F) ∉ C)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d)
    (hA : 0 < #A) (hB : 0 < #B) (hC : 0 < #C) (hD : 0 < #D) :
    #A * #B * #C * #D ≤ (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) := by
  classical
  have hN0 : ∑ ab ∈ A ×ˢ B, #{cd ∈ C ×ˢ D | ab.fst + ab.snd = cd.fst * cd.snd} = 0 := by
    refine Finset.sum_eq_zero fun ab hab => Finset.card_eq_zero.2 ?_
    ext cd
    simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hc, hd⟩ heq
    exact hno ab.fst (Finset.mem_product.1 hab).left ab.snd (Finset.mem_product.1 hab).right
      cd.fst hc cd.snd hd heq
  have hsq := sarkozy_card_add_eq_mul_sq_le F A B C D hC0
  rw [hN0, mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hsq
  have hnat :
      (#A * #B * #C * #D) ^ 2 ≤
        #A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) * #C * #D *
          (Fintype.card F - #D) := by
    exact_mod_cast hsq
  have hpos : 0 < #A * #B * #C * #D := by positivity
  have hmul :
      (#A * #B * #C * #D) * (#A * #B * #C * #D) ≤
        ((Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D)) *
          (#A * #B * #C * #D) := by
    calc (#A * #B * #C * #D) * (#A * #B * #C * #D)
        = (#A * #B * #C * #D) ^ 2 := (sq _).symm
      _ ≤ #A * (Fintype.card F - #A) * #B * (Fintype.card F - #B) * #C * #D *
            (Fintype.card F - #D) := hnat
      _ = ((Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D)) *
            (#A * #B * #C * #D) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Sharpened all-field Sárközy solvability of `a + b = c * d`** down to `q ^ 3 ≤ ∏ #`. -/
theorem sarkozy_exists_add_eq_mul (F : Type u) [Field F] [Fintype F]
    {A B C D : Finset F} (hcard : Fintype.card F ^ 3 ≤ #A * #B * #C * #D) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a + b = c * d := by
  classical
  by_contra hno
  push Not at hno
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq3_pos : 0 < Fintype.card F ^ 3 := by positivity
  have hprod_pos : 0 < #A * #B * #C * #D := hq3_pos.trans_le hcard
  have hA_pos : 0 < #A := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hprod_pos; simp at hprod_pos
  have hB_pos : 0 < #B := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hprod_pos; simp at hprod_pos
  have hC_pos : 0 < #C := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hprod_pos; simp at hprod_pos
  have hD_pos : 0 < #D := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hprod_pos; simp at hprod_pos
  have hA_le : #A ≤ Fintype.card F := Finset.card_le_univ A
  have hB_le : #B ≤ Fintype.card F := Finset.card_le_univ B
  have hC_le : #C ≤ Fintype.card F := Finset.card_le_univ C
  have hD_le : #D ≤ Fintype.card F := Finset.card_le_univ D
  by_cases hC0 : (0 : F) ∉ C
  · have hle := sarkozy_zero_free_bound F hC0 hno hA_pos hB_pos hC_pos hD_pos
    have hlt : (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) <
        Fintype.card F ^ 3 := by
      have h1 : Fintype.card F - #A < Fintype.card F := by omega
      have h2 : Fintype.card F - #B ≤ Fintype.card F := Nat.sub_le _ _
      have h3 : Fintype.card F - #D ≤ Fintype.card F := Nat.sub_le _ _
      calc (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D)
          ≤ (Fintype.card F - #A) * Fintype.card F * Fintype.card F := by gcongr
        _ < Fintype.card F * Fintype.card F * Fintype.card F := by nlinarith
        _ = Fintype.card F ^ 3 := by ring
    omega
  · push Not at hC0
    by_cases hD0 : (0 : F) ∉ D
    · have hno' : ∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ D, ∀ c ∈ C, a + b ≠ d * c := fun a ha b hb d hd c hc => by
        rw [mul_comm]; exact hno a ha b hb c hc d hd
      have hle := sarkozy_zero_free_bound F hD0 hno' hA_pos hB_pos hD_pos hC_pos
      have hcard' : Fintype.card F ^ 3 ≤ #A * #B * #D * #C := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hcard
      have hlt : (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #C) <
          Fintype.card F ^ 3 := by
        have h1 : Fintype.card F - #A < Fintype.card F := by omega
        have h2 : Fintype.card F - #B ≤ Fintype.card F := Nat.sub_le _ _
        have h3 : Fintype.card F - #C ≤ Fintype.card F := Nat.sub_le _ _
        calc (Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #C)
            ≤ (Fintype.card F - #A) * Fintype.card F * Fintype.card F := by gcongr
          _ < Fintype.card F * Fintype.card F * Fintype.card F := by nlinarith
          _ = Fintype.card F ^ 3 := by ring
      omega
    · push Not at hD0
      have hdisj : Disjoint A (-B) := by
        rw [Finset.disjoint_left]
        intro a ha hneg
        obtain ⟨b, hb, hba⟩ := Finset.mem_neg.1 hneg
        exact hno a ha b hb 0 hC0 0 hD0 (by rw [← hba, neg_add_cancel, mul_zero])
      have hAB_le : #A + #B ≤ Fintype.card F := by
        have h := Finset.card_le_univ (A ∪ -B)
        rwa [Finset.card_union_of_disjoint hdisj, Finset.card_neg] at h
      let C' := C.erase 0
      have hC'_card : #C' = #C - 1 := Finset.card_erase_of_mem hC0
      rcases C'.eq_empty_or_nonempty with hC'0 | hC'ne
      · have hC1 : #C = 1 := by
          have : #C' = 0 := Finset.card_eq_zero.2 hC'0
          omega
        rw [hC1, mul_one] at hcard
        have h4 : 4 * (#A * #B) ≤ (#A + #B) ^ 2 := by
          have : ((#A : ℤ) - (#B : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
          zify; nlinarith
        have h4q : 4 * (#A * #B) ≤ Fintype.card F ^ 2 :=
          h4.trans (Nat.pow_le_pow_left hAB_le 2)
        have h4q3 : 4 * (#A * #B * #D) ≤ Fintype.card F ^ 3 := by
          calc 4 * (#A * #B * #D) = (4 * (#A * #B)) * #D := by ring
            _ ≤ Fintype.card F ^ 2 * Fintype.card F := Nat.mul_le_mul h4q hD_le
            _ = Fintype.card F ^ 3 := by ring
        omega
      · have hC'_no : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C', ∀ d ∈ D, a + b ≠ c * d :=
          fun a ha b hb c hc d hd => hno a ha b hb c (Finset.mem_of_mem_erase hc) d hd
        have hle := sarkozy_zero_free_bound F (Finset.notMem_erase 0 C) hC'_no hA_pos hB_pos
          hC'ne.card_pos hD_pos
        rw [hC'_card] at hle
        have hident :
            ((Fintype.card F - #A) * (Fintype.card F - #B) * (Fintype.card F - #D) +
              #A * #B * #D : ℕ) < Fintype.card F ^ 3 := by
          zify [hA_le, hB_le, hD_le]
          have hqZ : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq2
          have hAZ : (1 : ℤ) ≤ #A := by exact_mod_cast hA_pos
          have hBZ : (1 : ℤ) ≤ #B := by exact_mod_cast hB_pos
          have hDZ : (1 : ℤ) ≤ #D := by exact_mod_cast hD_pos
          have hABZ : (#A : ℤ) + #B ≤ Fintype.card F := by exact_mod_cast hAB_le
          have h1 : (0 : ℤ) ≤ (Fintype.card F : ℤ) * (#D : ℤ) *
              ((Fintype.card F : ℤ) - #A - #B) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          have h2 : (0 : ℤ) < (Fintype.card F : ℤ) *
              ((Fintype.card F : ℤ) * #A + #B * ((Fintype.card F : ℤ) - #A)) :=
            mul_pos (by linarith) (by nlinarith)
          nlinarith
        have hsplit : #A * #B * #C * #D = #A * #B * (#C - 1) * #D + #A * #B * #D := by
          calc #A * #B * #C * #D = #A * #B * ((#C - 1) + 1) * #D := by
                rw [Nat.sub_add_cancel hC_pos]
            _ = #A * #B * (#C - 1) * #D + #A * #B * #D := by ring
        omega

private lemma card_nonzero_squares (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
    2 * #H = Fintype.card F - 1 := by
  classical
  intro H
  have h2_ne : (2 : F) ≠ 0 := by
    intro h20
    have hdvd : ringChar F ∣ 2 := ringChar.dvd h20
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · have h10 : (1 : F) = 0 := by
        rw [← Nat.cast_one, ← h1]
        exact ringChar.Nat.cast_ringChar
      exact one_ne_zero h10
    · exact hchar h2
  have hneg1_ne : (-1 : Fˣ) ≠ 1 := fun h => by
    have hF : (-1 : F) = 1 := congrArg Units.val h
    apply h2_ne
    linear_combination -hF
  let sqU : Fˣ → F := fun u => (u : F) ^ 2
  have hH_eq : H = Finset.univ.image sqU := by
    ext x
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, sqU]
    constructor
    · rintro ⟨hx0, ⟨y, rfl⟩⟩
      have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
      exact ⟨Units.mk0 y hy0, by simp [sq]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨pow_ne_zero 2 u.ne_zero, ⟨u.val, sq u.val⟩⟩
  have hfib : ∀ y ∈ H, #(Finset.univ.filter fun u : Fˣ => sqU u = y) = 2 := by
    intro y hy
    rw [hH_eq] at hy
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
    have hset : (Finset.univ.filter fun v : Fˣ => sqU v = sqU u) = {u, -u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hsq
        dsimp only [sqU] at hsq
        have hdiff : ((v : F) - u) * ((v : F) + u) = 0 := by linear_combination hsq
        rcases mul_eq_zero.1 hdiff with h1 | h2
        · left; exact Units.ext (sub_eq_zero.1 h1)
        · right; exact Units.ext (by rw [Units.val_neg]; linear_combination h2)
      · rintro (rfl | rfl) <;> simp [sqU]
    have hne : u ≠ -u := fun h => hneg1_ne (by
      have h1 : (1 : Fˣ) * u = (-1 : Fˣ) * u := by simpa using h
      exact (mul_right_cancel h1).symm)
    rw [hset, Finset.card_pair hne]
  have htot := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset Fˣ)) (t := H) (f := sqU)
    fun u _ => hH_eq ▸ Finset.mem_image_of_mem sqU (Finset.mem_univ u)
  rw [Finset.card_univ, Fintype.card_units, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, mul_comm] at htot
  exact htot.symm

/-- **Sharpness of Sárközy's `q ^ 3` threshold** over every odd-characteristic finite field `F`. -/
theorem sarkozy_exists_no_add_eq_mul (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    ∃ A B C D : Finset F,
      8 * (#A * #B * #C * #D) = (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, a + b ≠ c * d := by
  classical
  let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
  have hH : 2 * #H = Fintype.card F - 1 := card_nonzero_squares F hchar
  let B : Finset F := Finset.univ \ H
  have hB : 2 * #B = Fintype.card F + 1 := by
    have hsub : H ⊆ Finset.univ := Finset.subset_univ H
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_univ] at hcard
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    change 2 * #(Finset.univ \ H) = Fintype.card F + 1
    omega
  refine ⟨{0}, B, H, H, ?_, ?_⟩
  · calc 8 * (#({0} : Finset F) * #B * #H * #H)
        = (2 * #H) ^ 2 * (2 * #B) := by rw [Finset.card_singleton]; ring
      _ = (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) := by rw [hH, hB]
  · intro a ha b hb c hc d hd heq
    rw [Finset.mem_singleton.1 ha, zero_add] at heq
    have hc' := (Finset.mem_filter.1 hc).right
    have hd' := (Finset.mem_filter.1 hd).right
    have hbH : b ∈ H := Finset.mem_filter.2
      ⟨Finset.mem_univ b, heq ▸ mul_ne_zero hc'.left hd'.left, heq ▸ hc'.right.mul hd'.right⟩
    exact (Finset.mem_sdiff.1 hb).right hbH

/-- **Sum-product expansion past `|F| / 2` and two-fold full-field covering** from
`|F| ^ 2 < #A * #B * #C`. -/
theorem card_add_mul_gt_half_and_two_eq_univ (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {A B C : Finset F} (hcard : Fintype.card F ^ 2 < #A * #B * #C) :
    Fintype.card F < 2 * #(A + B * C) ∧
      (A + B * C) + (A + B * C) = univ ∧ (A + B * C) - (A + B * C) = univ := by
  let S : Finset F := A + B * C
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hA_le : #A ≤ Fintype.card F := Finset.card_le_univ A
  have hC_le : #C ≤ Fintype.card F := Finset.card_le_univ C
  have hB_ge2 : 2 ≤ #B := by
    by_contra hlt
    have hB1 : #B ≤ 1 := by omega
    have hmul : #A * #B * #C ≤ Fintype.card F ^ 2 := by
      calc #A * #B * #C ≤ Fintype.card F * 1 * Fintype.card F :=
            Nat.mul_le_mul (Nat.mul_le_mul hA_le hB1) hC_le
        _ = Fintype.card F ^ 2 := by ring
    omega
  have hA_pos : 0 < #A := by by_contra h; rw [Nat.eq_zero_of_not_pos h] at hcard; simp at hcard
  have hC_pos : 0 < #C := by by_contra h; rw [Nat.eq_zero_of_not_pos h] at hcard; simp at hcard
  let B₀ : Finset F := B.erase 0
  have hB₀_ge : #B - 1 ≤ #B₀ := by
    dsimp only [B₀]
    by_cases h0 : (0 : F) ∈ B
    · rw [Finset.card_erase_of_mem h0]
    · rw [Finset.erase_eq_of_notMem h0]; omega
  have hB₀_pos : 0 < #B₀ := by omega
  have hS_gt : Fintype.card F < 2 * #S := by
    by_contra hle
    have hle' : 2 * #S ≤ Fintype.card F := Nat.le_of_not_gt hle
    have hS_pos : 0 < #S := by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 hA_pos
      obtain ⟨b, hb⟩ := Finset.card_pos.1 hB₀_pos
      obtain ⟨c, hc⟩ := Finset.card_pos.1 hC_pos
      exact Finset.card_pos.2 ⟨a + b * c,
        Finset.add_mem_add ha (Finset.mul_mem_mul (Finset.mem_of_mem_erase hb) hc)⟩
    let T : Finset F := -(Finset.univ \ S)
    have hT_card : #T = Fintype.card F - #S := by
      rw [Finset.card_neg, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    have hT_pos : 0 < #T := by omega
    have hno : ∀ a ∈ A, ∀ t ∈ T, ∀ b ∈ B₀, ∀ d ∈ -C, a + t ≠ b * d := by
      intro a ha t ht b hb d hd heq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.1 ht
      obtain ⟨c, hc, rfl⟩ := Finset.mem_neg.1 hd
      have hy_eq : y = a + b * c := by linear_combination -heq
      have hyS : y ∈ S :=
        hy_eq ▸ Finset.add_mem_add ha (Finset.mul_mem_mul (Finset.mem_of_mem_erase hb) hc)
      exact (Finset.mem_sdiff.1 hy).right hyS
    have hbound := sarkozy_zero_free_bound F (Finset.notMem_erase 0 B) hno hA_pos hT_pos hB₀_pos
      (by rwa [Finset.card_neg])
    rw [hT_card, Finset.card_neg, Nat.sub_sub_self (Finset.card_le_univ S)] at hbound
    have hS_le_diff : #S ≤ Fintype.card F - #S := by omega
    have hmul : #S * (#A * #B₀ * #C) ≤ #S * ((Fintype.card F - #A) * (Fintype.card F - #C)) := by
      calc #S * (#A * #B₀ * #C)
          ≤ (Fintype.card F - #S) * (#A * #B₀ * #C) := Nat.mul_le_mul_right _ hS_le_diff
        _ = #A * (Fintype.card F - #S) * #B₀ * #C := by ring
        _ ≤ (Fintype.card F - #A) * #S * (Fintype.card F - #C) := hbound
        _ = #S * ((Fintype.card F - #A) * (Fintype.card F - #C)) := by ring
    have hABC₀ : #A * #B₀ * #C ≤ (Fintype.card F - #A) * (Fintype.card F - #C) :=
      Nat.le_of_mul_le_mul_left hmul hS_pos
    have hABC : #A * #B * #C ≤ Fintype.card F ^ 2 := by
      have h1 : #A * #B * #C ≤ #A * #B₀ * #C + #A * #C := by
        calc #A * #B * #C ≤ #A * (#B₀ + 1) * #C :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ = #A * #B₀ * #C + #A * #C := by ring
      have h2 : ((Fintype.card F - #A) * (Fintype.card F - #C) + #A * #C : ℕ) ≤
          Fintype.card F ^ 2 := by
        zify [hA_le, hC_le]
        have hAZ : (0 : ℤ) ≤ #A := Int.natCast_nonneg _
        have hCZ : (0 : ℤ) ≤ #C := Int.natCast_nonneg _
        have hAq : (#A : ℤ) ≤ Fintype.card F := by exact_mod_cast hA_le
        have hCq : (#C : ℤ) ≤ Fintype.card F := by exact_mod_cast hC_le
        nlinarith
      omega
    omega
  refine ⟨hS_gt, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_univ, iff_true]
    let Sz : Finset F := S.image fun y => z - y
    have hSz : #Sz = #S := Finset.card_image_of_injective S fun _ _ h => sub_right_injective h
    have hnd : ¬ Disjoint S Sz := fun hd => by
      have hle := Finset.card_le_univ (S ∪ Sz)
      rw [Finset.card_union_of_disjoint hd, hSz] at hle
      omega
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxS, hxSz⟩ := hnd
    obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.1 hxSz
    have hz : x + y = z := by linear_combination -hyx
    rw [← hz]
    exact Finset.add_mem_add hxS hyS
  · ext z
    simp only [Finset.mem_univ, iff_true]
    let Sz : Finset F := S.image fun y => y + z
    have hSz : #Sz = #S := Finset.card_image_of_injective S fun _ _ h => add_left_injective z h
    have hnd : ¬ Disjoint S Sz := fun hd => by
      have hle := Finset.card_le_univ (S ∪ Sz)
      rw [Finset.card_union_of_disjoint hd, hSz] at hle
      omega
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxS, hxSz⟩ := hnd
    obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.1 hxSz
    have hz : x - y = z := by linear_combination -hyx
    rw [← hz]
    exact Finset.sub_mem_sub hxS hyS

/-- **Quadratic-residue obstruction** over every finite field `F` with `|F| % 4 = 3`. -/
theorem exists_card_eq_half_not_zero_mem_add_mul (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 3) :
    ∃ H : Finset F, 2 * #H = Fintype.card F - 1 ∧ (0 : F) ∉ H + H * H := by
  classical
  have hchar : ringChar F ≠ 2 := by
    intro h2
    have : CharP F 2 := h2 ▸ ringChar.charP F
    obtain ⟨n, hcard⟩ := FiniteField.card F 2
    have hpow : ∀ k : ℕ, 0 < k → 2 ^ k % 4 ≠ 3 := fun k hk => by
      rcases k with _ | _ | k
      · omega
      · decide
      · rw [pow_succ, pow_succ]; omega
    rw [hcard.right] at hmod
    exact hpow n n.pos hmod
  let H : Finset F := Finset.univ.filter fun x : F => x ≠ 0 ∧ IsSquare x
  have hH := card_nonzero_squares F hchar
  refine ⟨H, hH, ?_⟩
  intro h0
  obtain ⟨h₁, hh₁, w, hw, hsum⟩ := Finset.mem_add.1 h0
  obtain ⟨h₂, hh₂, h₃, hh₃, rfl⟩ := Finset.mem_mul.1 hw
  have h1' := (Finset.mem_filter.1 hh₁).right
  have h2' := (Finset.mem_filter.1 hh₂).right
  have h3' := (Finset.mem_filter.1 hh₃).right
  have hneg1_sq : IsSquare (-1 : F) := by
    have hEq : (-1 : F) = h₂ * h₃ * h₁⁻¹ := by
      have h1 : h₂ * h₃ = -h₁ := by linear_combination hsum
      rw [h1, neg_mul, mul_inv_cancel₀ h1'.left]
    rw [hEq]
    exact (h2'.right.mul h3'.right).mul h1'.right.inv
  obtain ⟨i, hi⟩ := hneg1_sq
  have hi0 : i ≠ 0 := fun h => by rw [h, mul_zero] at hi; exact neg_ne_zero.2 one_ne_zero hi
  let u : Fˣ := Units.mk0 i hi0
  have hu2 : u ^ 2 = -1 := Units.ext (by simp [u, sq, ← hi])
  have hu4 : u ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hu2]; simp
  have hu2_ne : u ^ 2 ≠ 1 := by
    rw [hu2]
    intro h
    have hF : (-1 : F) = 1 := congrArg Units.val h
    have h20 : (2 : F) = 0 := by linear_combination -hF
    have hdvd : ringChar F ∣ 2 := ringChar.dvd h20
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · have h10 : (1 : F) = 0 := by
        rw [← Nat.cast_one, ← h1]
        exact ringChar.Nat.cast_ringChar
      exact one_ne_zero h10
    · exact hchar h2
  have hord : orderOf u = 4 := by
    have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hpos : 0 < orderOf u := orderOf_pos u
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : orderOf u ≠ 1 := fun h1 => by
      have := orderOf_eq_one_iff.1 h1
      rw [this, one_pow] at hu2_ne; exact hu2_ne rfl
    have hne2 : orderOf u ≠ 2 := fun h2 => hu2_ne (h2 ▸ pow_orderOf_eq_one u)
    have hne3 : orderOf u ≠ 3 := fun h3 => by rw [h3] at hdvd; exact absurd hdvd (by decide)
    omega
  have hdvd_card : 4 ∣ Fintype.card F - 1 := by
    rw [← hord, ← Fintype.card_units]
    exact orderOf_dvd_card
  omega

/-- **Garaev's exact zero-slack large-set sum–product inequality** over every finite field `F`. -/
theorem garaev_sum_product_exact (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) (hlt : #(A + A) * #(A * A) < Fintype.card F * #A) :
    #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 ≤
      (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
        #(A * A) * (Fintype.card F - #(A * A)) := by
  have hA_pos : 0 < #A := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, mul_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  have hC0 : (0 : F) ∉ A⁻¹ := fun h => by
    obtain ⟨a, ha, ha0⟩ := Finset.mem_inv.1 h
    exact h0 ((inv_eq_zero.1 ha0) ▸ ha)
  let N : ℕ :=
    ∑ ab ∈ (A + A) ×ˢ (-A), #{cd ∈ A⁻¹ ×ˢ (A * A) | ab.fst + ab.snd = cd.fst * cd.snd}
  have hN_ge : #A ^ 3 ≤ N := by
    let S : Finset ((F × F) × (F × F)) :=
      (((A + A) ×ˢ (-A)) ×ˢ (A⁻¹ ×ˢ (A * A))).filter fun p =>
        p.fst.fst + p.fst.snd = p.snd.fst * p.snd.snd
    have hS_eq : #S = N := by
      dsimp only [S, N]
      rw [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun ab _ => (Finset.card_filter _ _).symm
    rw [← hS_eq, show #A ^ 3 = #(A ×ˢ (A ×ˢ A)) by
      rw [Finset.card_product, Finset.card_product]; ring]
    refine Finset.card_le_card_of_injOn
      (fun t : F × (F × F) => ((t.fst + t.snd.fst, -t.fst), (t.snd.snd⁻¹, t.snd.snd * t.snd.fst)))
      ?_ ?_
    · intro t ht
      rcases Finset.mem_product.1 ht with ⟨ha₁, ht2⟩
      rcases Finset.mem_product.1 ht2 with ⟨ha₂, hc⟩
      have hc0 : t.snd.snd ≠ 0 := fun h => h0 (h ▸ hc)
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_product.2 ⟨Finset.add_mem_add ha₁ ha₂, Finset.neg_mem_neg ha₁⟩,
         Finset.mem_product.2 ⟨Finset.inv_mem_inv hc, Finset.mul_mem_mul hc ha₂⟩⟩, ?_⟩
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      ring
    · intro t₁ _ t₂ _ heq
      have h1 : t₁.fst = t₂.fst := neg_injective (congrArg (fun p => p.fst.snd) heq)
      have h2 : t₁.snd.fst = t₂.snd.fst := by
        have hsum := congrArg (fun p => p.fst.fst) heq
        dsimp only at hsum
        rw [h1] at hsum
        exact add_left_cancel hsum
      have h3 : t₁.snd.snd = t₂.snd.snd := inv_injective (congrArg (fun p => p.snd.fst) heq)
      exact Prod.ext h1 (Prod.ext h2 h3)
  have hsq := sarkozy_card_add_eq_mul_sq_le F (A + A) (-A) A⁻¹ (A * A) hC0
  rw [Finset.card_neg, Finset.card_inv] at hsq
  have hdiff_le :
      ((#A : ℤ) ^ 2 * ((Fintype.card F * #A - #(A + A) * #(A * A) : ℕ) : ℤ)) ≤
        ((Fintype.card F * N : ℕ) : ℤ) - (#(A + A) * #A * #A * #(A * A) : ℤ) := by
    rw [Nat.cast_sub hlt.le]
    have hqN : ((Fintype.card F : ℤ) * (#A : ℤ) ^ 3) ≤ ((Fintype.card F * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (Fintype.card F) hN_ge
    push_cast at hqN ⊢
    nlinarith
  have hdiff_nn : 0 ≤ (#A : ℤ) ^ 2 * ((Fintype.card F * #A - #(A + A) * #(A * A) : ℕ) : ℤ) := by
    positivity
  have hsq_le :
      ((#A : ℤ) ^ 2 * ((Fintype.card F * #A - #(A + A) * #(A * A) : ℕ) : ℤ)) ^ 2 ≤
        ((#(A + A) * (Fintype.card F - #(A + A)) * #A * (Fintype.card F - #A) *
          #A * #(A * A) * (Fintype.card F - #(A * A)) : ℕ) : ℤ) :=
    (pow_le_pow_left₀ hdiff_nn hdiff_le 2).trans hsq
  have hnat :
      (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A))) ^ 2 ≤
        #(A + A) * (Fintype.card F - #(A + A)) * #A * (Fintype.card F - #A) *
          #A * #(A * A) * (Fintype.card F - #(A * A)) := by
    exact_mod_cast hsq_le
  have hmul :
      (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2) * #A ^ 2 ≤
        ((Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
          #(A * A) * (Fintype.card F - #(A * A))) * #A ^ 2 := by
    calc (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2) * #A ^ 2
        = (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A))) ^ 2 := by ring
      _ ≤ #(A + A) * (Fintype.card F - #(A + A)) * #A * (Fintype.card F - #A) *
            #A * #(A * A) * (Fintype.card F - #(A * A)) := hnat
      _ = ((Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
            #(A * A) * (Fintype.card F - #(A * A))) * #A ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < #A ^ 2)

private lemma garaev_sum_product_ne_zero (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) :
    Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 4 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases h1 : Fintype.card F * #A ≤ 2 * #(A + A) * #(A * A)
  · exact Or.inl h1
  · right
    have hlt : #(A + A) * #(A * A) < Fintype.card F * #A := by
      have hgt : 2 * (#(A + A) * #(A * A)) < Fintype.card F * #A := by
        rw [← mul_assoc]; exact Nat.lt_of_not_ge h1
      omega
    have hex := garaev_sum_product_exact F A h0 hlt
    have hhalf : Fintype.card F * #A ≤ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) := by
      have hgt : 2 * (#(A + A) * #(A * A)) < Fintype.card F * #A := by
        rw [← mul_assoc]; exact Nat.lt_of_not_ge h1
      omega
    have hsq :
        Fintype.card F ^ 2 * #A ^ 4 ≤
          4 * #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 := by
      have := Nat.pow_le_pow_left hhalf 2
      have hmul := Nat.mul_le_mul_left (#A ^ 2) this
      calc Fintype.card F ^ 2 * #A ^ 4
          = #A ^ 2 * (Fintype.card F * #A) ^ 2 := by ring
        _ ≤ #A ^ 2 * (2 * (Fintype.card F * #A - #(A + A) * #(A * A))) ^ 2 := hmul
        _ = 4 * #A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2 := by ring
    have hrhs :
        (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
            #(A * A) * (Fintype.card F - #(A * A)) ≤
          Fintype.card F ^ 3 * #(A + A) * #(A * A) := by
      have h1' : Fintype.card F - #A ≤ Fintype.card F := Nat.sub_le _ _
      have h2' : Fintype.card F - #(A + A) ≤ Fintype.card F := Nat.sub_le _ _
      have h3' : Fintype.card F - #(A * A) ≤ Fintype.card F := Nat.sub_le _ _
      calc (Fintype.card F - #A) * #(A + A) * (Fintype.card F - #(A + A)) *
              #(A * A) * (Fintype.card F - #(A * A))
          ≤ Fintype.card F * #(A + A) * Fintype.card F * #(A * A) * Fintype.card F := by
            gcongr
        _ = Fintype.card F ^ 3 * #(A + A) * #(A * A) := by ring
    have htot :
        #A ^ 4 * Fintype.card F ^ 2 ≤
          (4 * Fintype.card F * #(A + A) * #(A * A)) * Fintype.card F ^ 2 := by
      calc #A ^ 4 * Fintype.card F ^ 2
          = Fintype.card F ^ 2 * #A ^ 4 := mul_comm _ _
        _ ≤ 4 * (#A ^ 2 * (Fintype.card F * #A - #(A + A) * #(A * A)) ^ 2) := by
            simpa [mul_assoc] using hsq
        _ ≤ 4 * (Fintype.card F ^ 3 * #(A + A) * #(A * A)) :=
            Nat.mul_le_mul_left 4 (hex.trans hrhs)
        _ = (4 * Fintype.card F * #(A + A) * #(A * A)) * Fintype.card F ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right htot (by positivity : 0 < Fintype.card F ^ 2)

/-- **Unrestricted all-field Garaev sum–product dichotomy** for every `A : Finset F`. -/
theorem garaev_sum_product_all (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) :
    Fintype.card F * #A ≤ 3 * #(A + A) * #(A * A) ∨
      #A ^ 4 ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by
  by_cases hsmall : #A ≤ 9
  · right
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    · by_cases h1 : #A = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        have hq : 1 ≤ Fintype.card F := Fintype.card_pos
        simp only [Finset.card_singleton, one_pow, Finset.singleton_add_singleton,
          Finset.singleton_mul_singleton, mul_one]
        omega
      · have hA2 : 2 ≤ #A := by have := hAne.card_pos; omega
        have hne0 : (A.erase 0).Nonempty := Finset.card_pos.1 (by
          by_cases h0 : (0 : F) ∈ A
          · rw [Finset.card_erase_of_mem h0]; omega
          · rw [Finset.erase_eq_of_notMem h0]; omega)
        obtain ⟨a, ha_er⟩ := hne0
        have haA : a ∈ A := Finset.mem_of_mem_erase ha_er
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha_er
        have hS : #A ≤ #(A + A) := by
          have hsub : A.image (a + ·) ⊆ A + A := fun z hz => by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
            exact Finset.add_mem_add haA hb
          rw [← Finset.card_image_of_injective A (add_right_injective a)]
          exact Finset.card_le_card hsub
        have hP : #A ≤ #(A * A) := by
          have hsub : A.image (a * ·) ⊆ A * A := fun z hz => by
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
            exact Finset.mul_mem_mul haA hb
          rw [← Finset.card_image_of_injective A (mul_right_injective₀ ha0)]
          exact Finset.card_le_card hsub
        have hq : #A ≤ Fintype.card F := Finset.card_le_univ A
        calc #A ^ 4 = #A * #A * #A * #A := by ring
          _ ≤ 9 * Fintype.card F * #(A + A) * #(A * A) := by gcongr
  · let A₀ : Finset F := A.erase 0
    have hA₀_sub : A₀ ⊆ A := Finset.erase_subset 0 A
    have hS_le : #(A₀ + A₀) ≤ #(A + A) :=
      Finset.card_le_card (Finset.add_subset_add hA₀_sub hA₀_sub)
    have hP_le : #(A₀ * A₀) ≤ #(A * A) :=
      Finset.card_le_card (Finset.mul_subset_mul hA₀_sub hA₀_sub)
    have h67 : 6 * #A ≤ 7 * #A₀ := by
      have : #A - 1 ≤ #A₀ := by
        dsimp only [A₀]
        by_cases h0 : (0 : F) ∈ A
        · rw [Finset.card_erase_of_mem h0]
        · rw [Finset.erase_eq_of_notMem h0]; omega
      omega
    rcases garaev_sum_product_ne_zero F A₀ (Finset.notMem_erase 0 A) with h1 | h2
    · left
      have hmul : (Fintype.card F * #A) * 6 ≤ (3 * #(A + A) * #(A * A)) * 6 := by
        calc (Fintype.card F * #A) * 6 = Fintype.card F * (6 * #A) := by ring
          _ ≤ Fintype.card F * (7 * #A₀) := Nat.mul_le_mul_left _ h67
          _ = 7 * (Fintype.card F * #A₀) := by ring
          _ ≤ 7 * (2 * #(A₀ + A₀) * #(A₀ * A₀)) := Nat.mul_le_mul_left 7 h1
          _ = 14 * #(A₀ + A₀) * #(A₀ * A₀) := by ring
          _ ≤ 18 * #(A + A) * #(A * A) := by gcongr; omega
          _ = (3 * #(A + A) * #(A * A)) * 6 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    · right
      have hmul : #A ^ 4 * 6 ^ 4 ≤ (9 * Fintype.card F * #(A + A) * #(A * A)) * 6 ^ 4 := by
        calc #A ^ 4 * 6 ^ 4 = (6 * #A) ^ 4 := by ring
          _ ≤ (7 * #A₀) ^ 4 := Nat.pow_le_pow_left h67 4
          _ = 7 ^ 4 * #A₀ ^ 4 := by ring
          _ ≤ 7 ^ 4 * (4 * Fintype.card F * #(A₀ + A₀) * #(A₀ * A₀)) :=
              Nat.mul_le_mul_left _ h2
          _ ≤ (9 * 6 ^ 4) * Fintype.card F * #(A + A) * #(A * A) := by
              have hconst : 7 ^ 4 * 4 ≤ 9 * 6 ^ 4 := by decide
              calc 7 ^ 4 * (4 * Fintype.card F * #(A₀ + A₀) * #(A₀ * A₀))
                  = (7 ^ 4 * 4) * Fintype.card F * #(A₀ + A₀) * #(A₀ * A₀) := by ring
                _ ≤ (9 * 6 ^ 4) * Fintype.card F * #(A + A) * #(A * A) := by gcongr
          _ = (9 * Fintype.card F * #(A + A) * #(A * A)) * 6 ^ 4 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)

/-- **Garaev's matching extremal sum–product construction in `ZMod p`** for every `1 ≤ N ≤ p`. -/
theorem garaev_exists_extremal_sum_product {p : ℕ} [Fact p.Prime] {N : ℕ}
    (hN1 : 1 ≤ N) (hNp : N ≤ p) :
    ∃ A : Finset (ZMod p), #A = N ∧ (N < p → (0 : ZMod p) ∉ A) ∧
      max (#(A + A)) (#(A * A)) ^ 2 < 4 * p * N := by
  have hp : p.Prime := Fact.out
  rcases hNp.eq_or_lt with hEq | hNlt
  · subst hEq
    refine ⟨Finset.univ, by simp [ZMod.card], fun h => absurd h (lt_irrefl _), ?_⟩
    have h1 : #(Finset.univ + Finset.univ : Finset (ZMod N)) ≤ N := by
      simp [ZMod.card]
    have h2 : #(Finset.univ * Finset.univ : Finset (ZMod N)) ≤ N := by
      simp [ZMod.card]
    have hmax : max (#(Finset.univ + Finset.univ : Finset (ZMod N)))
        (#(Finset.univ * Finset.univ : Finset (ZMod N))) ≤ N := max_le h1 h2
    calc max (#(Finset.univ + Finset.univ : Finset (ZMod N)))
            (#(Finset.univ * Finset.univ : Finset (ZMod N))) ^ 2
        ≤ N ^ 2 := Nat.pow_le_pow_left hmax 2
      _ < 4 * N * N := by nlinarith [hp.two_le]
  · let s : ℕ := Nat.sqrt ((p - 1) * (N - 1))
    let L : ℕ := s + 1
    have hL_le : L ≤ p - 1 := by
      have hsq : (p - 1) * (N - 1) < (p - 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := hp.two_le; omega)
      have hs_lt : s < p - 1 := Nat.sqrt_lt'.2 hsq
      omega
    have hL_sq : (p - 1) * (N - 1) < L ^ 2 := by
      simpa [L, sq] using Nat.lt_succ_sqrt ((p - 1) * (N - 1))
    let I : Finset (ZMod p) := (Finset.range L).image fun k => ((k + 1 : ℕ) : ZMod p)
    have hI_card : #I = L := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range L
      · intro a ha b hb heq
        have haL : a < L := Finset.mem_range.1 ha
        have hbL : b < L := Finset.mem_range.1 hb
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).1 heq
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    have hI0 : (0 : ZMod p) ∉ I := by
      intro h0
      obtain ⟨k, hk, hk0⟩ := Finset.mem_image.1 h0
      have hkL : k < L := Finset.mem_range.1 hk
      have hdvd : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).1 hk0
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
        ZMod.card]
    let J : Finset (ZMod p) := (Finset.range L).image fun k => ((g ^ k : (ZMod p)ˣ) : ZMod p)
    have hJ_card : #J = L := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range L
      · intro a ha b hb heq
        have haL : a < L := Finset.mem_range.1 ha
        have hbL : b < L := Finset.mem_range.1 hb
        have hunit : g ^ a = g ^ b := Units.ext heq
        have hmod : a % orderOf g = b % orderOf g := pow_inj_mod.1 hunit
        rw [hord_g, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact hmod
    have hJ0 : (0 : ZMod p) ∉ J := by
      intro h0
      obtain ⟨k, _, hk0⟩ := Finset.mem_image.1 h0
      exact (g ^ k).ne_zero hk0
    have hdouble :
        ∑ t : (ZMod p)ˣ, #(I ∩ ((t : ZMod p) • J)) = L ^ 2 := by
      have hstep :
          ∑ t : (ZMod p)ˣ, #(I ∩ ((t : ZMod p) • J)) =
            ∑ x ∈ I, ∑ y ∈ J, #{t : (ZMod p)ˣ | (t : ZMod p) * y = x} := by
        have hrow (t : (ZMod p)ˣ) :
            #(I ∩ ((t : ZMod p) • J)) =
              ∑ x ∈ I, ∑ y ∈ J, if (t : ZMod p) * y = x then 1 else 0 := by
          rw [Finset.card_eq_sum_ones]
          have hfilt :
              ∑ _x ∈ I ∩ ((t : ZMod p) • J), 1 =
                ∑ x ∈ I, if x ∈ (t : ZMod p) • J then 1 else 0 := by
            rw [← Finset.sum_filter]
            congr 1
          rw [hfilt]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ (t : ZMod p) • J
          · rw [ite_eq_left hx]
            obtain ⟨y, hyJ, rfl⟩ := Finset.mem_smul_finset.1 hx
            rw [Finset.sum_eq_single y]
            · simp
            · intro y' _ hne
              rw [ite_eq_right]
              intro heq
              exact hne (mul_left_cancel₀ t.ne_zero heq)
            · intro h; exact absurd hyJ h
          · rw [ite_eq_right hx]
            symm
            refine Finset.sum_eq_zero fun y hy => ?_
            rw [ite_eq_right]
            intro heq
            exact hx (Finset.mem_smul_finset.2 ⟨y, hy, heq⟩)
        simp_rw [hrow]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm
      rw [hstep]
      have huniq (x : ZMod p) (hx : x ∈ I) (y : ZMod p) (hy : y ∈ J) :
          #{t : (ZMod p)ˣ | (t : ZMod p) * y = x} = 1 := by
        have hx0 : x ≠ 0 := fun h => hI0 (h ▸ hx)
        have hy0 : y ≠ 0 := fun h => hJ0 (h ▸ hy)
        let t₀ : (ZMod p)ˣ := Units.mk0 x hx0 * (Units.mk0 y hy0)⁻¹
        have hset : (Finset.univ.filter fun t : (ZMod p)ˣ => (t : ZMod p) * y = x) = {t₀} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hty
            apply Units.ext
            simp only [t₀, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
            rw [← hty, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
          · rintro rfl
            simp [t₀, mul_assoc, inv_mul_cancel₀ hy0]
        rw [hset, Finset.card_singleton]
      calc ∑ x ∈ I, ∑ y ∈ J, #{t : (ZMod p)ˣ | (t : ZMod p) * y = x}
          = ∑ x ∈ I, ∑ _y ∈ J, 1 :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => huniq x hx y hy
        _ = #I * #J := by simp
        _ = L ^ 2 := by rw [hI_card, hJ_card, sq]
    have hex_t : ∃ t : (ZMod p)ˣ, N ≤ #(I ∩ ((t : ZMod p) • J)) := by
      by_contra hall
      push Not at hall
      have hle : ∑ t : (ZMod p)ˣ, #(I ∩ ((t : ZMod p) • J)) ≤ (p - 1) * (N - 1) := by
        calc ∑ t : (ZMod p)ˣ, #(I ∩ ((t : ZMod p) • J))
            ≤ ∑ _t : (ZMod p)ˣ, (N - 1) := Finset.sum_le_sum fun t _ => by have := hall t; omega
          _ = (p - 1) * (N - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, ZMod.card, smul_eq_mul]
      omega
    obtain ⟨t, htN⟩ := hex_t
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq htN
    have hAI : A ⊆ I := hAsub.trans Finset.inter_subset_left
    have hAJ : A ⊆ (t : ZMod p) • J := hAsub.trans Finset.inter_subset_right
    have hAA_add : #(A + A) ≤ 2 * L - 1 := by
      have hsub : A + A ⊆ (Finset.range (2 * L - 1)).image fun m => ((m + 2 : ℕ) : ZMod p) := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hAI hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hAI hy)
        have haL : a < L := Finset.mem_range.1 ha
        have hbL : b < L := Finset.mem_range.1 hb
        refine Finset.mem_image.2 ⟨a + b, Finset.mem_range.2 (by omega), ?_⟩
        push_cast; ring
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    have hAA_mul : #(A * A) ≤ 2 * L - 1 := by
      have hsub :
          A * A ⊆ (Finset.range (2 * L - 1)).image
            fun m => (((t : ZMod p) * (t : ZMod p)) * ((g ^ m : (ZMod p)ˣ) : ZMod p)) := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.1 hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_smul_finset.1 (hAJ hx)
        obtain ⟨v, hv, rfl⟩ := Finset.mem_smul_finset.1 (hAJ hy)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
        have haL : a < L := Finset.mem_range.1 ha
        have hbL : b < L := Finset.mem_range.1 hb
        refine Finset.mem_image.2 ⟨a + b, Finset.mem_range.2 (by omega), ?_⟩
        simp only [smul_eq_mul, pow_add, Units.val_mul]
        ring
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
    refine ⟨A, hAcard, fun _ h0 => hI0 (hAI h0), ?_⟩
    have hmax_le : max (#(A + A)) (#(A * A)) ≤ 2 * s + 1 := by
      have h2L : 2 * L - 1 = 2 * s + 1 := by dsimp only [L]; omega
      exact max_le (h2L ▸ hAA_add) (h2L ▸ hAA_mul)
    have hs_sq : s ^ 2 ≤ (p - 1) * (N - 1) := by
      simpa [sq] using Nat.sqrt_le ((p - 1) * (N - 1))
    have h2s : 2 * s ≤ (p - 1) + (N - 1) := by
      have hsq4 : (2 * s) ^ 2 ≤ ((p - 1) + (N - 1)) ^ 2 := by
        calc (2 * s) ^ 2 = 4 * s ^ 2 := by ring
          _ ≤ 4 * ((p - 1) * (N - 1)) := Nat.mul_le_mul_left 4 hs_sq
          _ ≤ ((p - 1) + (N - 1)) ^ 2 := by
              zify; nlinarith [sq_nonneg (((p - 1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ))]
      nlinarith
    have hfinal : (2 * s + 1) ^ 2 < 4 * p * N := by
      have hp2 : 2 ≤ p := hp.two_le
      zify [show 1 ≤ p by omega, hN1] at hs_sq h2s ⊢
      nlinarith
    exact (Nat.pow_le_pow_left hmax_le 2).trans_lt hfinal

/-! ### Part C. Log-Free Katz–Shen (2008) `ZMod p` & Bourgain–Katz–Tao (2004) Sum–Product -/

private lemma nat_sum_sq_ge_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ #s * ∑ i ∈ s, f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq_int s (fun _ => (1 : ℤ)) (fun i => (f i : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private lemma card_smul_eq_of_ne_zero {F : Type u} [Field F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (S : Finset F) : #(a • S) = #S := by
  rw [Finset.smul_finset_def]
  exact Finset.card_image_of_injective S (mul_right_injective₀ ha)

private lemma smul_add_smul {F : Type u} [Field F] [DecidableEq F] (a : F) (S T : Finset F) :
    a • (S + T) = a • S + a • T := by
  ext z
  simp only [Finset.mem_smul_finset, Finset.mem_add, smul_eq_mul]
  constructor
  · rintro ⟨w, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨a * s, ⟨s, hs, rfl⟩, a * t, ⟨t, ht, rfl⟩, by ring⟩
  · rintro ⟨u, ⟨s, hs, rfl⟩, v, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, ⟨s, hs, t, ht, rfl⟩, by ring⟩

private lemma smul_sub_smul {F : Type u} [Field F] [DecidableEq F] (a : F) (S T : Finset F) :
    a • (S - T) = a • S - a • T := by
  ext z
  simp only [Finset.mem_smul_finset, Finset.mem_sub, smul_eq_mul]
  constructor
  · rintro ⟨w, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨a * s, ⟨s, hs, rfl⟩, a * t, ⟨t, ht, rfl⟩, by ring⟩
  · rintro ⟨u, ⟨s, hs, rfl⟩, v, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s - t, ⟨s, hs, t, ht, rfl⟩, by ring⟩

private lemma smul_mul_smul {F : Type u} [Field F] [DecidableEq F] (a : F) (S T : Finset F) :
    (a • S) * (a • T) = (a * a) • (S * T) := by
  ext z
  simp only [Finset.mem_mul, Finset.mem_smul_finset, smul_eq_mul]
  constructor
  · rintro ⟨u, ⟨s, hs, rfl⟩, v, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, by ring⟩
  · rintro ⟨w, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨a * s, ⟨s, hs, rfl⟩, a * t, ⟨t, ht, rfl⟩, by ring⟩

private lemma geom_sum_four_five_eq (J : ℕ) :
    (∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j)) + 4 ^ J = 5 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - j) =
          5 * ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjJ : j < J := Finset.mem_range.1 hj
      have hpow : 5 ^ (J - j) = 5 * 5 ^ (J - 1 - j) := by
        rw [← pow_succ', show J - 1 - j + 1 = J - j by omega]
      rw [hpow]; ring
    rw [hshift, pow_succ' 4 J, pow_succ' 5 J]
    omega

private lemma geom_sum_four_five (J : ℕ) :
    ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) < 5 ^ J := by
  have h := geom_sum_four_five_eq J
  have h4 : 0 < 4 ^ J := by positivity
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion :
        ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      exact Nat.le_add_right _ _
    exact hunion.trans (Nat.add_le_add_left ih _)

/-- Core reverse-dyadic `4 / 5` pigeonhole step (log-free Katz–Shen / Bourgain–Katz–Tao). -/
private lemma exists_dyadic_bucket {F : Type u} [Field F] [DecidableEq F]
    {A : Finset F} (hA : A.Nonempty) (h0 : (0 : F) ∉ A) {M : ℕ} (hPM : #(A * A) ≤ M) :
    ∃ (a₀ : F) (B : Finset F) (j N₀ : ℕ),
      a₀ ∈ A ∧ a₀ ≠ 0 ∧
      let A₁ := a₀⁻¹ • A
      B ⊆ A₁ ∧ B.Nonempty ∧
      (∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁)) ∧
      2 ^ j * #A₁ ^ 2 ≤ 2 * M * N₀ ∧
      #A₁ ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) ∧
      #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by
  have hA_pos : 0 < #A := hA.card_pos
  have hM_pos : 0 < M := by
    obtain ⟨a, ha⟩ := hA
    have : 0 < #(A * A) := Finset.card_pos.2 ⟨a * a, Finset.mul_mem_mul ha ha⟩
    omega
  have hdouble :
      ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) =
        ∑ x ∈ A * A, #{p ∈ A ×ˢ A | p.fst * p.snd = x} ^ 2 := by
    have hcard_inter (a₀ a : F) (ha₀ : a₀ ∈ A) (ha : a ∈ A) :
        #(a • A ∩ a₀ • A) =
          ∑ x ∈ A * A,
            (if ∃ b ∈ A, a * b = x then 1 else 0) *
              (if ∃ b₀ ∈ A, a₀ * b₀ = x then 1 else 0) := by
      have ha_ne : a ≠ 0 := fun h => h0 (h ▸ ha)
      have ha₀_ne : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
      have hsub : a • A ∩ a₀ • A ⊆ A * A := fun x hx => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.1 (Finset.mem_inter.1 hx).left
        exact Finset.mul_mem_mul ha hb
      have hrew :
          #(a • A ∩ a₀ • A) =
            ∑ x ∈ A * A, if x ∈ a • A ∩ a₀ • A then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun hx => ⟨hsub hx, hx⟩, fun hx => hx.right⟩
      rw [hrew]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : ∃ b ∈ A, a * b = x <;> by_cases h2 : ∃ b₀ ∈ A, a₀ * b₀ = x <;>
        simp [Finset.mem_inter, Finset.mem_smul_finset, h1, h2]
    have hsum_eq :
        ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) =
          ∑ x ∈ A * A,
            (∑ a ∈ A, if ∃ b ∈ A, a * b = x then 1 else 0) *
              (∑ a₀ ∈ A, if ∃ b₀ ∈ A, a₀ * b₀ = x then 1 else 0) := by
      calc ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A)
          = ∑ a₀ ∈ A, ∑ a ∈ A, ∑ x ∈ A * A,
              (if ∃ b ∈ A, a * b = x then 1 else 0) *
                (if ∃ b₀ ∈ A, a₀ * b₀ = x then 1 else 0) :=
            Finset.sum_congr rfl fun a₀ ha₀ => Finset.sum_congr rfl fun a ha =>
              hcard_inter a₀ a ha₀ ha
        _ = ∑ x ∈ A * A, ∑ a₀ ∈ A, ∑ a ∈ A,
              (if ∃ b ∈ A, a * b = x then 1 else 0) *
                (if ∃ b₀ ∈ A, a₀ * b₀ = x then 1 else 0) := by
            have h1 (a₀ : F) :
                ∑ a ∈ A, ∑ x ∈ A * A,
                    (if ∃ b ∈ A, a * b = x then 1 else 0) *
                      (if ∃ b₀ ∈ A, a₀ * b₀ = x then 1 else 0) =
                  ∑ x ∈ A * A, ∑ a ∈ A,
                    (if ∃ b ∈ A, a * b = x then 1 else 0) *
                      (if ∃ b₀ ∈ A, a₀ * b₀ = x then 1 else 0) := Finset.sum_comm
            simp_rw [h1]
            exact Finset.sum_comm
        _ = ∑ x ∈ A * A,
              (∑ a ∈ A, if ∃ b ∈ A, a * b = x then 1 else 0) *
                (∑ a₀ ∈ A, if ∃ b₀ ∈ A, a₀ * b₀ = x then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp_rw [← Finset.sum_mul]
            exact (Finset.mul_sum _ _ _).symm
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfib : ∑ a ∈ A, (if ∃ b ∈ A, a * b = x then 1 else 0) =
        #{p ∈ A ×ˢ A | p.fst * p.snd = x} := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_ne : a ≠ 0 := fun h => h0 (h ▸ ha)
      by_cases hex : ∃ b ∈ A, a * b = x
      · rw [ite_eq_left hex]
        obtain ⟨b, hb, hbx⟩ := hex
        rw [Finset.sum_eq_single b]
        · simp [hbx]
        · intro b' _ hne
          rw [ite_eq_right]
          intro hEq
          exact hne (mul_left_cancel₀ ha_ne (hEq.trans hbx.symm))
        · intro h; exact absurd hb h
      · rw [ite_eq_right hex]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [ite_eq_right]
        intro hEq
        exact hex ⟨b, hb, hEq⟩
    rw [hfib, sq]
  have hsum_r : ∑ x ∈ A * A, #{p ∈ A ×ˢ A | p.fst * p.snd = x} = #A ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := A ×ˢ A) (t := A * A)
      (f := fun p : F × F => p.fst * p.snd) fun p hp =>
        Finset.mul_mem_mul (Finset.mem_product.1 hp).left (Finset.mem_product.1 hp).right
    rw [Finset.card_product, ← sq] at hfib
    exact hfib.symm
  have hcs : #A ^ 4 ≤ M * ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
    have h1 := nat_sum_sq_ge_sq_sum (A * A) (fun x => #{p ∈ A ×ˢ A | p.fst * p.snd = x})
    rw [hsum_r, ← hdouble] at h1
    calc #A ^ 4 = (#A ^ 2) ^ 2 := by ring
      _ ≤ #(A * A) * ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) := h1
      _ ≤ M * ∑ a₀ ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) := Nat.mul_le_mul_right _ hPM
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image A (fun a₀ => ∑ a ∈ A, #(a • A ∩ a₀ • A)) hA
  have ha₀_ne : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
  have hsum_a₀ : #A ^ 3 ≤ M * ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
    have hle : ∑ x ∈ A, ∑ a ∈ A, #(a • A ∩ x • A) ≤ #A * ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
      calc ∑ x ∈ A, ∑ a ∈ A, #(a • A ∩ x • A)
          ≤ ∑ _x ∈ A, ∑ a ∈ A, #(a • A ∩ a₀ • A) := Finset.sum_le_sum fun x hx => hmax x hx
        _ = #A * ∑ a ∈ A, #(a • A ∩ a₀ • A) := by simp
    have hmul : #A ^ 3 * #A ≤ (M * ∑ a ∈ A, #(a • A ∩ a₀ • A)) * #A := by
      calc #A ^ 3 * #A = #A ^ 4 := by ring
        _ ≤ M * ∑ x ∈ A, ∑ a ∈ A, #(a • A ∩ x • A) := hcs
        _ ≤ M * (#A * ∑ a ∈ A, #(a • A ∩ a₀ • A)) := Nat.mul_le_mul_left M hle
        _ = (M * ∑ a ∈ A, #(a • A ∩ a₀ • A)) * #A := by ring
    exact Nat.le_of_mul_le_mul_right hmul hA_pos
  let A₁ : Finset F := a₀⁻¹ • A
  have hA₁_card : #A₁ = #A := card_smul_eq_of_ne_zero (inv_ne_zero ha₀_ne) A
  have hsum_A₁ : #A₁ ^ 3 ≤ M * ∑ a ∈ A₁, #(a • A₁ ∩ A₁) := by
    have heq : ∑ a ∈ A₁, #(a • A₁ ∩ A₁) = ∑ a ∈ A, #(a • A ∩ a₀ • A) := by
      dsimp only [A₁]
      rw [Finset.smul_finset_def, Finset.sum_image
        (fun _ _ _ _ h => mul_left_cancel₀ (inv_ne_zero ha₀_ne) (by simpa using h))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.smul_finset_def]
      have hset : (a₀⁻¹ * a) • (a₀⁻¹ • A) ∩ (a₀⁻¹ • A) = (a₀⁻¹ * a₀⁻¹) • (a • A ∩ a₀ • A) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_smul_finset, smul_eq_mul]
        constructor
        · rintro ⟨⟨w, ⟨b, hb, rfl⟩, rfl⟩, ⟨b₀, hb₀, hEq⟩⟩
          refine ⟨a * b, ⟨⟨b, hb, rfl⟩, ⟨b₀, hb₀, ?_⟩⟩, by ring⟩
          have : a₀⁻¹ * (a₀ * b₀) = a₀⁻¹ * (a * b) := by
            calc a₀⁻¹ * (a₀ * b₀) = b₀ := by rw [← mul_assoc, inv_mul_cancel₀ ha₀_ne, one_mul]
              _ = a₀ * (a₀⁻¹ * b₀) := by rw [← mul_assoc, mul_inv_cancel₀ ha₀_ne, one_mul]
              _ = a₀ * (a₀⁻¹ * a * (a₀⁻¹ * b)) := by rw [hEq]
              _ = a₀⁻¹ * (a * b) := by
                  rw [show a₀ * (a₀⁻¹ * a * (a₀⁻¹ * b)) = (a₀ * a₀⁻¹) * (a₀⁻¹ * (a * b)) by ring,
                    mul_inv_cancel₀ ha₀_ne, one_mul]
          exact mul_left_cancel₀ (inv_ne_zero ha₀_ne) this
        · rintro ⟨w, ⟨⟨b, hb, rfl⟩, ⟨b₀, hb₀, hEq⟩⟩, rfl⟩
          refine ⟨⟨a₀⁻¹ * b, ⟨b, hb, rfl⟩, by ring⟩, ⟨b₀, hb₀, ?_⟩⟩
          calc a₀⁻¹ * b₀ = a₀⁻¹ * (a₀⁻¹ * (a₀ * b₀)) := by
                rw [← mul_assoc a₀⁻¹ a₀ b₀, inv_mul_cancel₀ ha₀_ne, one_mul]
            _ = a₀⁻¹ * (a₀⁻¹ * (a * b)) := by rw [hEq]
            _ = a₀⁻¹ * a₀⁻¹ * (a * b) := by ring
      simp only [smul_eq_mul]
      rw [hset, card_smul_eq_of_ne_zero (mul_ne_zero (inv_ne_zero ha₀_ne) (inv_ne_zero ha₀_ne))]
    rw [hA₁_card, heq]
    exact hsum_a₀
  let N : F → ℕ := fun a => #(a • A₁ ∩ A₁)
  let J : ℕ := 2 * M + 1
  let Bkt : ℕ → Finset F := fun j =>
    A₁.filter fun a => 2 ^ j * #A₁ ^ 2 ≤ 2 * M * N a ∧ 2 * M * N a < 2 ^ (j + 1) * #A₁ ^ 2
  have hsum_big :
      #A₁ ^ 3 ≤ ∑ a ∈ A₁.filter (fun a => #A₁ ^ 2 ≤ 2 * M * N a), (2 * M * N a) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not A₁ (fun a => #A₁ ^ 2 ≤ 2 * M * N a)
      (fun a => 2 * M * N a)
    have hsmall :
        ∑ a ∈ A₁.filter (fun a => ¬ #A₁ ^ 2 ≤ 2 * M * N a), (2 * M * N a) ≤ #A₁ ^ 3 := by
      calc ∑ a ∈ A₁.filter (fun a => ¬ #A₁ ^ 2 ≤ 2 * M * N a), (2 * M * N a)
          ≤ ∑ _a ∈ A₁.filter (fun a => ¬ #A₁ ^ 2 ≤ 2 * M * N a), #A₁ ^ 2 :=
            Finset.sum_le_sum fun a ha => by have := (Finset.mem_filter.1 ha).right; omega
        _ = #(A₁.filter fun a => ¬ #A₁ ^ 2 ≤ 2 * M * N a) * #A₁ ^ 2 := by simp
        _ ≤ #A₁ * #A₁ ^ 2 := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = #A₁ ^ 3 := by ring
    have h2 : 2 * #A₁ ^ 3 ≤ ∑ a ∈ A₁, (2 * M * N a) := by
      calc 2 * #A₁ ^ 3 ≤ 2 * (M * ∑ a ∈ A₁, N a) := Nat.mul_le_mul_left 2 hsum_A₁
        _ = ∑ a ∈ A₁, (2 * M * N a) := by rw [← mul_assoc, Finset.mul_sum]
    omega
  have hcover_bkt :
      A₁.filter (fun a => #A₁ ^ 2 ≤ 2 * M * N a) ⊆ (Finset.range J).biUnion Bkt := by
    intro a ha
    have haA₁ : a ∈ A₁ := (Finset.mem_filter.1 ha).left
    have hge1 : #A₁ ^ 2 ≤ 2 * M * N a := (Finset.mem_filter.1 ha).right
    have hN_le : N a ≤ #A₁ := Finset.card_le_card Finset.inter_subset_right
    have hA₁_ge1 : 1 ≤ #A₁ := by rw [hA₁_card]; exact hA_pos
    have hlt_J : 2 * M * N a < 2 ^ J * #A₁ ^ 2 := by
      have h1 : 2 * M * N a ≤ 2 * M * #A₁ ^ 2 := by
        calc 2 * M * N a ≤ 2 * M * #A₁ := Nat.mul_le_mul_left _ hN_le
          _ ≤ 2 * M * (#A₁ * #A₁) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left #A₁ hA₁_ge1)
          _ = 2 * M * #A₁ ^ 2 := by rw [sq]
      have h2 : 2 * M < 2 ^ J := by
        have := Nat.lt_two_pow_self (n := 2 * M)
        have hlt2 : 2 ^ (2 * M) < 2 ^ J :=
          Nat.pow_lt_pow_right (by decide) (by dsimp only [J]; omega)
        omega
      exact h1.trans_lt (Nat.mul_lt_mul_of_pos_right h2 (by positivity))
    have hex : ∃ j, 2 * M * N a < 2 ^ (j + 1) * #A₁ ^ 2 := ⟨J, hlt_J.trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ J)))⟩
    classical
    let j := Nat.find hex
    have hj_lt : 2 * M * N a < 2 ^ (j + 1) * #A₁ ^ 2 := Nat.find_spec hex
    have hj_ge : 2 ^ j * #A₁ ^ 2 ≤ 2 * M * N a := by
      rcases hj_eq : j with _ | j'
      · simpa using hge1
      · have hnot := Nat.find_min hex (show j' < j by omega)
        omega
    have hjJ : j < J := by
      by_contra hge
      have hpow : 2 ^ J ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
      have := Nat.mul_le_mul_right (#A₁ ^ 2) hpow
      omega
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hjJ,
      Finset.mem_filter.2 ⟨haA₁, hj_ge, hj_lt⟩⟩
  have hsum_bkt : #A₁ ≤ ∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1) := by
    have h1 : #A₁ ^ 3 ≤ ∑ j ∈ Finset.range J, #(Bkt j) * (2 ^ (j + 1) * #A₁ ^ 2) := by
      calc #A₁ ^ 3
          ≤ ∑ a ∈ A₁.filter (fun a => #A₁ ^ 2 ≤ 2 * M * N a), (2 * M * N a) := hsum_big
        _ ≤ ∑ a ∈ (Finset.range J).biUnion Bkt, (2 * M * N a) :=
            Finset.sum_le_sum_of_subset hcover_bkt
        _ ≤ ∑ j ∈ Finset.range J, ∑ a ∈ Bkt j, (2 * M * N a) := sum_biUnion_le_nat _ _ _
        _ ≤ ∑ j ∈ Finset.range J, ∑ _a ∈ Bkt j, (2 ^ (j + 1) * #A₁ ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a ha =>
              (Finset.mem_filter.1 ha).right.right.le
        _ = ∑ j ∈ Finset.range J, #(Bkt j) * (2 ^ (j + 1) * #A₁ ^ 2) := by simp
    have h2 : #A₁ * #A₁ ^ 2 ≤ (∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1)) * #A₁ ^ 2 := by
      rw [Finset.sum_mul]
      calc #A₁ * #A₁ ^ 2 = #A₁ ^ 3 := by ring
        _ ≤ ∑ j ∈ Finset.range J, #(Bkt j) * (2 ^ (j + 1) * #A₁ ^ 2) := h1
        _ = ∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1) * #A₁ ^ 2 :=
            Finset.sum_congr rfl fun j _ => by ring
    exact Nat.le_of_mul_le_mul_right h2 (by rw [hA₁_card]; positivity)
  have hex_j : ∃ j ∈ Finset.range J, #A₁ * 4 ^ j ≤ 10 * 5 ^ j * #(Bkt j) * 2 ^ j := by
    by_contra hall
    push Not at hall
    have hstrict :
        ∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1) * 5 ^ J <
          #A₁ * ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by dsimp only [J]; omega)⟩
        fun j hj => ?_
      have hjJ : j < J := Finset.mem_range.1 hj
      have hlt := hall j hj
      have h5 : 5 ^ J = 5 * 5 ^ j * 5 ^ (J - 1 - j) := by
        rw [mul_assoc, ← pow_add, ← pow_succ', show j + (J - 1 - j) + 1 = J by omega]
      calc #(Bkt j) * 2 ^ (j + 1) * 5 ^ J
          = (10 * 5 ^ j * #(Bkt j) * 2 ^ j) * 5 ^ (J - 1 - j) := by rw [h5, pow_succ]; ring
        _ < (#A₁ * 4 ^ j) * 5 ^ (J - 1 - j) :=
            Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        _ = #A₁ * (4 ^ j * 5 ^ (J - 1 - j)) := by ring
    have hle1 : #A₁ * 5 ^ J ≤ ∑ j ∈ Finset.range J, #(Bkt j) * 2 ^ (j + 1) * 5 ^ J := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ hsum_bkt
    have hlt2 : #A₁ * ∑ j ∈ Finset.range J, 4 ^ j * 5 ^ (J - 1 - j) < #A₁ * 5 ^ J :=
      Nat.mul_lt_mul_of_pos_left (geom_sum_four_five J) (by rw [hA₁_card]; exact hA_pos)
    omega
  obtain ⟨j, _, hj_bound⟩ := hex_j
  let B : Finset F := Bkt j
  have hB_sub : B ⊆ A₁ := Finset.filter_subset _ A₁
  have hB_ne : B.Nonempty := by
    refine Finset.card_pos.1 ?_
    by_contra h0'
    have hB0 : #B = 0 := Nat.eq_zero_of_not_pos h0'
    rw [show #(Bkt j) = 0 from hB0] at hj_bound
    have hpos : 0 < #A₁ * 4 ^ j := by rw [hA₁_card]; positivity
    omega
  have hcube : #A₁ ^ 3 ≤ 1000 * #B ^ 3 * 2 ^ (4 * j) := by
    have h3 : (#A₁ * 4 ^ j) ^ 3 ≤ (10 * 5 ^ j * #B * 2 ^ j) ^ 3 :=
      Nat.pow_le_pow_left hj_bound 3
    have h125 : 125 ^ j ≤ 128 ^ j := Nat.pow_le_pow_left (by decide) j
    have hmul : #A₁ ^ 3 * 2 ^ (7 * j) ≤ (1000 * #B ^ 3 * 2 ^ (4 * j)) * 2 ^ (7 * j) := by
      calc #A₁ ^ 3 * 2 ^ (7 * j)
          = (#A₁ * 4 ^ j) ^ 3 * 2 ^ j := by
            have h4 : (4 : ℕ) ^ j = (2 ^ 2) ^ j := rfl
            rw [mul_pow, h4, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
            congr 2; ring
        _ ≤ (10 * 5 ^ j * #B * 2 ^ j) ^ 3 * 2 ^ j := Nat.mul_le_mul_right _ h3
        _ = 1000 * 125 ^ j * #B ^ 3 * 2 ^ (4 * j) := by
            have h53 : (5 ^ j) ^ 3 = 125 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; rfl
            have h23 : (2 ^ j) ^ 3 * 2 ^ j = 2 ^ (4 * j) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
            calc (10 * 5 ^ j * #B * 2 ^ j) ^ 3 * 2 ^ j
                = 1000 * (5 ^ j) ^ 3 * #B ^ 3 * ((2 ^ j) ^ 3 * 2 ^ j) := by ring
              _ = 1000 * 125 ^ j * #B ^ 3 * 2 ^ (4 * j) := by rw [h53, h23]
        _ ≤ 1000 * 128 ^ j * #B ^ 3 * 2 ^ (4 * j) := by gcongr
        _ = (1000 * #B ^ 3 * 2 ^ (4 * j)) * 2 ^ (7 * j) := by
            have h128 : 128 ^ j = 2 ^ (7 * j) := by rw [pow_mul]; rfl
            rw [h128]; ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  obtain ⟨xmin, hxminB, hminN⟩ := Finset.exists_min_image B N hB_ne
  let N₀ : ℕ := N xmin
  have hN₀_le : ∀ x ∈ B, N₀ ≤ N x := fun x hx => hminN x hx
  have h2j_N₀ : 2 ^ j * #A₁ ^ 2 ≤ 2 * M * N₀ := (Finset.mem_filter.1 hxminB).right.left
  have h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by
    have h4 : (2 ^ j * #A₁ ^ 2) ^ 4 ≤ (2 * M * N₀) ^ 4 := Nat.pow_le_pow_left h2j_N₀ 4
    calc #A₁ ^ 11 = #A₁ ^ 3 * (#A₁ ^ 2) ^ 4 := by ring
      _ ≤ (1000 * #B ^ 3 * 2 ^ (4 * j)) * (#A₁ ^ 2) ^ 4 := Nat.mul_le_mul_right _ hcube
      _ = 1000 * #B ^ 3 * (2 ^ j * #A₁ ^ 2) ^ 4 := by
          rw [mul_pow, ← pow_mul, mul_comm 4 j]; ring
      _ ≤ 1000 * #B ^ 3 * (2 * M * N₀) ^ 4 := Nat.mul_le_mul_left _ h4
      _ = 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := by ring
  exact ⟨a₀, B, j, N₀, ha₀, ha₀_ne, hB_sub, hB_ne, hN₀_le, h2j_N₀, hcube, h11⟩

/-- Step 3a: intersection-to-linear-combination injection (from either `A + A` or `A - A`). -/
private lemma mul_card_sub_smul_le_sq {F : Type u} [Field F] [DecidableEq F]
    {A₁ : Finset F} {M : ℕ} (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M)
    {x : F} (hx0 : x ≠ 0) :
    #(x • A₁ ∩ A₁) * #(A₁ - x • A₁) ≤ M ^ 2 := by
  classical
  have hex : ∀ w : F, w ∈ A₁ - x • A₁ → ∃ u ∈ A₁, ∃ v ∈ A₁, u - x * v = w := fun w hw => by
    obtain ⟨u, hu, y, hy, hEq⟩ := Finset.mem_sub.1 hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_smul_finset.1 hy
    exact ⟨u, hu, v, hv, hEq⟩
  let uOf : F → F := fun w => if hw : w ∈ A₁ - x • A₁ then (hex w hw).choose else 0
  let vOf : F → F := fun w =>
    if hw : w ∈ A₁ - x • A₁ then (hex w hw).choose_spec.right.choose else 0
  have huOf : ∀ {w}, w ∈ A₁ - x • A₁ → uOf w ∈ A₁ := fun hw => by
    simp only [uOf, hw, ↓reduceDIte]; exact (hex _ hw).choose_spec.left
  have hvOf : ∀ {w}, w ∈ A₁ - x • A₁ → vOf w ∈ A₁ := fun hw => by
    simp only [vOf, hw, ↓reduceDIte]; exact (hex _ hw).choose_spec.right.choose_spec.left
  have hsub : ∀ {w}, w ∈ A₁ - x • A₁ → uOf w - x * vOf w = w := fun hw => by
    simp only [uOf, vOf, hw, ↓reduceDIte]; exact (hex _ hw).choose_spec.right.choose_spec.right
  rcases hM with hadd | hdiff
  · have hcard : #((x • A₁ ∩ A₁) ×ˢ (A₁ - x • A₁)) ≤ #((A₁ + A₁) ×ˢ (x • (A₁ + A₁))) := by
      refine Finset.card_le_card_of_injOn
        (fun p : F × F => (p.fst + uOf p.snd, p.fst + x * vOf p.snd)) ?_ ?_
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hs, hw⟩
        have hsA₁ : p.fst ∈ A₁ := (Finset.mem_inter.1 hs).right
        obtain ⟨t, htA₁, hxt⟩ := Finset.mem_smul_finset.1 (Finset.mem_inter.1 hs).left
        refine Finset.mem_product.2 ⟨Finset.add_mem_add hsA₁ (huOf hw), ?_⟩
        rw [smul_add_smul]
        exact Finset.add_mem_add (hxt ▸ Finset.mem_smul_finset.2 ⟨t, htA₁, rfl⟩)
          (Finset.mem_smul_finset.2 ⟨vOf p.snd, hvOf hw, rfl⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.1 hp₁ with ⟨_, hw₁⟩
        rcases Finset.mem_product.1 hp₂ with ⟨_, hw₂⟩
        have h1 : p₁.fst + uOf p₁.snd = p₂.fst + uOf p₂.snd := congrArg Prod.fst heq
        have h2 : p₁.fst + x * vOf p₁.snd = p₂.fst + x * vOf p₂.snd := congrArg Prod.snd heq
        have hw_eq : p₁.snd = p₂.snd := by
          rw [← hsub hw₁, ← hsub hw₂]; linear_combination h1 - h2
        have hs_eq : p₁.fst = p₂.fst := by rw [hw_eq] at h1; linear_combination h1
        exact Prod.ext hs_eq hw_eq
    rw [Finset.card_product, Finset.card_product, card_smul_eq_of_ne_zero hx0] at hcard
    calc #(x • A₁ ∩ A₁) * #(A₁ - x • A₁) ≤ #(A₁ + A₁) * #(A₁ + A₁) := hcard
      _ ≤ M * M := Nat.mul_le_mul hadd hadd
      _ = M ^ 2 := (sq M).symm
  · have hcard : #((x • A₁ ∩ A₁) ×ˢ (A₁ - x • A₁)) ≤ #((A₁ - A₁) ×ˢ (x • (A₁ - A₁))) := by
      refine Finset.card_le_card_of_injOn
        (fun p : F × F => (p.fst - uOf p.snd, p.fst - x * vOf p.snd)) ?_ ?_
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hs, hw⟩
        have hsA₁ : p.fst ∈ A₁ := (Finset.mem_inter.1 hs).right
        obtain ⟨t, htA₁, hxt⟩ := Finset.mem_smul_finset.1 (Finset.mem_inter.1 hs).left
        refine Finset.mem_product.2 ⟨Finset.sub_mem_sub hsA₁ (huOf hw), ?_⟩
        rw [smul_sub_smul]
        exact Finset.sub_mem_sub (hxt ▸ Finset.mem_smul_finset.2 ⟨t, htA₁, rfl⟩)
          (Finset.mem_smul_finset.2 ⟨vOf p.snd, hvOf hw, rfl⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.1 hp₁ with ⟨_, hw₁⟩
        rcases Finset.mem_product.1 hp₂ with ⟨_, hw₂⟩
        have h1 : p₁.fst - uOf p₁.snd = p₂.fst - uOf p₂.snd := congrArg Prod.fst heq
        have h2 : p₁.fst - x * vOf p₁.snd = p₂.fst - x * vOf p₂.snd := congrArg Prod.snd heq
        have hw_eq : p₁.snd = p₂.snd := by
          rw [← hsub hw₁, ← hsub hw₂]; linear_combination h2 - h1
        have hs_eq : p₁.fst = p₂.fst := by rw [hw_eq] at h1; linear_combination h1
        exact Prod.ext hs_eq hw_eq
    rw [Finset.card_product, Finset.card_product, card_smul_eq_of_ne_zero hx0] at hcard
    calc #(x • A₁ ∩ A₁) * #(A₁ - x • A₁) ≤ #(A₁ - A₁) * #(A₁ - A₁) := hcard
      _ ≤ M * M := Nat.mul_le_mul hdiff hdiff
      _ = M ^ 2 := (sq M).symm

/-- Step 3b: Katz–Shen slope bound for every ratio `ξ = (a - b) / (c - d)` of `B`. -/
private lemma katz_shen_slope_bound {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (h0 : (0 : F) ∉ A₁) {M N₀ : ℕ}
    (hM : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    {a b c d : F} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (hcd : c ≠ d) :
    #A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B) ≤ 27 * M ^ 8 := by
  have hlin (x : F) (hx : x ∈ B) : N₀ * #(A₁ - x • A₁) ≤ M ^ 2 := by
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hBA hx)
    exact (Nat.mul_le_mul_right _ (hN₀ x hx)).trans (mul_card_sub_smul_le_sq hM hx0)
  obtain ⟨Z₁, hZ₁A, hZ₁card, hZ₁bd⟩ :=
    petridis_katz_shen_subset_add A₁ (-(c • A₁)) (-(a • A₁)) (r := 1) (s := 3)
  obtain ⟨Z₂, hZ₂A, hZ₂card, hZ₂bd⟩ :=
    petridis_katz_shen_subset_add A₁ (-(d • A₁)) (-(b • A₁)) (r := 1) (s := 3)
  let Z : Finset F := Z₁ ∩ Z₂
  have hZ_card : #A₁ ≤ 3 * #Z := by
    have hun : #(Z₁ ∪ Z₂) + #Z = #Z₁ + #Z₂ := Finset.card_union_add_card_inter Z₁ Z₂
    have hle : #(Z₁ ∪ Z₂) ≤ #A₁ := Finset.card_le_card (Finset.union_subset hZ₁A hZ₂A)
    omega
  have htri := ruzsa_triangle_sub Z (c • A₁ + a • A₁) (d • A₁ + b • A₁)
  have hsub_Z1 : #(Z - (c • A₁ + a • A₁)) ≤ #(Z₁ + -(c • A₁) + -(a • A₁)) := by
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨w, hwZ, s, hs, rfl⟩ := Finset.mem_sub.1 hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hs
    have hrew : w - (u + v) = w + (-u) + (-v) := by ring
    rw [hrew]
    exact Finset.add_mem_add
      (Finset.add_mem_add (Finset.mem_inter.1 hwZ).left (Finset.neg_mem_neg hu))
      (Finset.neg_mem_neg hv)
  have hsub_Z2 : #(Z - (d • A₁ + b • A₁)) ≤ #(Z₂ + -(d • A₁) + -(b • A₁)) := by
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨w, hwZ, s, hs, rfl⟩ := Finset.mem_sub.1 hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hs
    have hrew : w - (u + v) = w + (-u) + (-v) := by ring
    rw [hrew]
    exact Finset.add_mem_add
      (Finset.add_mem_add (Finset.mem_inter.1 hwZ).right (Finset.neg_mem_neg hu))
      (Finset.neg_mem_neg hv)
  have hslope_le : #(B + ((a - b) / (c - d)) • B) ≤ #((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) := by
    have hcd0 : c - d ≠ 0 := sub_ne_zero.2 hcd
    rw [← card_smul_eq_of_ne_zero hcd0 (B + ((a - b) / (c - d)) • B)]
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_smul_finset.1 hz
    obtain ⟨x, hxB, y', hy', rfl⟩ := Finset.mem_add.1 hw
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_smul_finset.1 hy'
    have hrew :
        (c - d) * (x + (a - b) / (c - d) * y) = (c * x + a * y) - (d * x + b * y) := by
      have hmul : (c - d) * ((a - b) / (c - d)) = a - b := mul_div_cancel₀ (a - b) hcd0
      calc (c - d) * (x + (a - b) / (c - d) * y)
          = (c - d) * x + ((c - d) * ((a - b) / (c - d))) * y := by ring
        _ = (c - d) * x + (a - b) * y := by rw [hmul]
        _ = (c * x + a * y) - (d * x + b * y) := by ring
    change (c - d) * (x + (a - b) / (c - d) * y) ∈ _
    rw [hrew]
    exact Finset.sub_mem_sub
      (Finset.add_mem_add (Finset.mem_smul_finset.2 ⟨x, hBA hxB, rfl⟩)
        (Finset.mem_smul_finset.2 ⟨y, hBA hyB, rfl⟩))
      (Finset.add_mem_add (Finset.mem_smul_finset.2 ⟨x, hBA hxB, rfl⟩)
        (Finset.mem_smul_finset.2 ⟨y, hBA hyB, rfl⟩))
  have hadd_neg (x : F) : A₁ + -(x • A₁) = A₁ - x • A₁ := (sub_eq_add_neg A₁ (x • A₁)).symm
  rw [one_mul, hadd_neg, hadd_neg] at hZ₁bd hZ₂bd
  calc #A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)
      = #A₁ * #A₁ ^ 2 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B) := by ring
    _ ≤ (3 * #Z) * #A₁ ^ 2 * N₀ ^ 4 * #((c • A₁ + a • A₁) - (d • A₁ + b • A₁)) := by gcongr
    _ = 3 * (#Z * #((c • A₁ + a • A₁) - (d • A₁ + b • A₁))) * #A₁ ^ 2 * N₀ ^ 4 := by ring
    _ ≤ 3 * (#(Z - (c • A₁ + a • A₁)) * #(Z - (d • A₁ + b • A₁))) * #A₁ ^ 2 * N₀ ^ 4 := by gcongr
    _ ≤ 3 * (#(Z₁ + -(c • A₁) + -(a • A₁)) * #(Z₂ + -(d • A₁) + -(b • A₁))) * #A₁ ^ 2 * N₀ ^ 4 := by
        gcongr
    _ = 3 * (#A₁ * #(Z₁ + -(c • A₁) + -(a • A₁))) * (#A₁ * #(Z₂ + -(d • A₁) + -(b • A₁))) *
          N₀ ^ 4 := by ring
    _ ≤ 3 * (3 * #(A₁ - c • A₁) * #(A₁ - a • A₁)) * (3 * #(A₁ - d • A₁) * #(A₁ - b • A₁)) *
          N₀ ^ 4 := by gcongr
    _ = 27 * (N₀ * #(A₁ - c • A₁)) * (N₀ * #(A₁ - a • A₁)) *
          (N₀ * #(A₁ - d • A₁)) * (N₀ * #(A₁ - b • A₁)) := by ring
    _ ≤ 27 * M ^ 2 * M ^ 2 * M ^ 2 * M ^ 2 := by
        gcongr
        · exact hlin c hc
        · exact hlin a ha
        · exact hlin d hd
        · exact hlin b hb
    _ = 27 * M ^ 8 := by ring

/-- The ratio set `R(B) = {(a - b) / (c - d) | a, b, c, d ∈ B, c ≠ d}` as a `Finset F`. -/
private def ratioSet {F : Type u} [Field F] [DecidableEq F] (B : Finset F) : Finset F :=
  (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.snd.fst ≠ t.snd.snd).image
    fun t => (t.fst.fst - t.fst.snd) / (t.snd.fst - t.snd.snd)

private lemma mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F} :
    ξ ∈ ratioSet B ↔ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, c ≠ d ∧ (a - b) / (c - d) = ξ := by
  simp only [ratioSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hcd⟩, hEq⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, hcd, hEq⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hcd, hEq⟩
    exact ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hcd⟩, hEq⟩

private lemma zero_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F}
    (hB2 : 2 ≤ #B) : (0 : F) ∈ ratioSet B := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (by omega : 1 < #B)
  exact mem_ratioSet.2 ⟨c, hc, c, hc, c, hc, d, hd, hcd, by simp⟩

private lemma one_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F}
    (hB2 : 2 ≤ #B) : (1 : F) ∈ ratioSet B := by
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (by omega : 1 < #B)
  exact mem_ratioSet.2 ⟨c, hc, d, hd, c, hc, d, hd, hcd, div_self (sub_ne_zero.2 hcd)⟩

private lemma neg_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F}
    (hξ : ξ ∈ ratioSet B) : -ξ ∈ ratioSet B := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ
  exact mem_ratioSet.2 ⟨b, hb, a, ha, c, hc, d, hd, hcd, by rw [← neg_div, neg_sub]⟩

private lemma inv_mem_ratioSet {F : Type u} [Field F] [DecidableEq F] {B : Finset F} {ξ : F}
    (hξ : ξ ∈ ratioSet B) (hξ0 : ξ ≠ 0) : ξ⁻¹ ∈ ratioSet B := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ
  have hab : a ≠ b := fun h => hξ0 (by simp [h])
  exact mem_ratioSet.2 ⟨c, hc, d, hd, a, ha, b, hb, hab, (inv_div (a - b) (c - d)).symm⟩

/-- Step 4: Fiber-weighted energy pigeonhole over `ratioSet B` (safe at `ξ = 0`!). -/
private lemma exists_mem_ratioSet_card_add_smul_ge {F : Type u} [Field F] [DecidableEq F]
    {B : Finset F} (hB2 : 2 ≤ #B) :
    ∃ ξ₀ ∈ ratioSet B,
      #(ratioSet B) * #B ^ 2 ≤ (#(ratioSet B) + #B ^ 2) * #(B + ξ₀ • B) := by
  let R := ratioSet B
  have hR_ne : R.Nonempty := ⟨0, zero_mem_ratioSet hB2⟩
  let E : F → ℕ := fun ξ =>
    #{t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B) | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd}
  have hE_cs (ξ : F) : #B ^ 4 ≤ #(B + ξ • B) * E ξ := by
    let r : F → ℕ := fun s => #{p ∈ B ×ˢ B | p.fst + ξ * p.snd = s}
    have hsum_r : ∑ s ∈ B + ξ • B, r s = #B ^ 2 := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := B ×ˢ B) (t := B + ξ • B)
        (f := fun p : F × F => p.fst + ξ * p.snd) fun p hp =>
          Finset.add_mem_add (Finset.mem_product.1 hp).left
            (Finset.mem_smul_finset.2 ⟨p.snd, (Finset.mem_product.1 hp).right, rfl⟩)
      rw [Finset.card_product, ← sq] at hfib
      exact hfib.symm
    have hE_eq : ∑ s ∈ B + ξ • B, r s ^ 2 = E ξ := by
      dsimp only [E, r]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t =>
          t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd)
        (t := B + ξ • B) (f := fun t => t.fst.fst + ξ * t.fst.snd) fun t ht => by
          have hmem := (Finset.mem_filter.1 ht).left
          have h1 := (Finset.mem_product.1 hmem).left
          exact Finset.add_mem_add (Finset.mem_product.1 h1).left
            (Finset.mem_smul_finset.2 ⟨t.fst.snd, (Finset.mem_product.1 h1).right, rfl⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hs1⟩, ⟨⟨h3, h4⟩, hs2⟩⟩
        exact ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hs1.trans hs2.symm⟩, hs1⟩
      · rintro ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩, hs⟩
        exact ⟨⟨⟨h1, h2⟩, hs⟩, ⟨⟨h3, h4⟩, heq.symm.trans hs⟩⟩
    have hcs := nat_sum_sq_ge_sq_sum (B + ξ • B) r
    rw [hsum_r, hE_eq] at hcs
    simpa [show (#B ^ 2) ^ 2 = #B ^ 4 by ring] using hcs
  have hsum_E : ∑ ξ ∈ R, E ξ ≤ #R * #B ^ 2 + #B ^ 4 := by
    have hswap :
        ∑ ξ ∈ R, E ξ =
          ∑ t ∈ (B ×ˢ B) ×ˢ (B ×ˢ B),
            #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} := by
      simp only [E, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    let D := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun t => t.fst = t.snd
    have hsplit := Finset.sum_filter_add_sum_filter_not ((B ×ˢ B) ×ˢ (B ×ˢ B))
      (fun t => t.fst = t.snd)
      (fun t => #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd})
    rw [← hsplit]
    have hdiag :
        ∑ t ∈ D, #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} ≤
          #R * #B ^ 2 := by
      have hD_card : #D = #B ^ 2 := by
        have hEq : D = (B ×ˢ B).image fun p => (p, p) := by
          ext t
          simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1, _⟩, heq⟩; exact ⟨t.fst, h1, Prod.ext rfl heq⟩
          · rintro ⟨p, hp, rfl⟩; exact ⟨⟨hp, hp⟩, rfl⟩
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_product, sq]
      calc ∑ t ∈ D, #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd}
          ≤ ∑ _t ∈ D, #R :=
            Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = #D * #R := by simp
        _ = #R * #B ^ 2 := by rw [hD_card, mul_comm]
    have hoff :
        ∑ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun t => ¬ t.fst = t.snd),
            #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} ≤ #B ^ 4 := by
      have hpt : ∀ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun t => ¬ t.fst = t.snd),
          #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd} ≤ 1 := by
        intro t ht
        have hne : t.fst ≠ t.snd := (Finset.mem_filter.1 ht).right
        by_cases hy : t.fst.snd = t.snd.snd
        · have hx : t.fst.fst ≠ t.snd.fst := fun h => hne (Prod.ext h hy)
          have hemp :
              (R.filter fun ξ => t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd) = ∅ := by
            ext ξ
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ heq
            rw [hy] at heq
            exact hx (add_right_cancel heq)
          rw [hemp, Finset.card_empty]; exact Nat.zero_le 1
        · have hsub :
              (R.filter fun ξ => t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd) ⊆
                {(t.snd.fst - t.fst.fst) / (t.fst.snd - t.snd.snd)} := by
            intro ξ hξ
            have heq := (Finset.mem_filter.1 hξ).right
            rw [Finset.mem_singleton, eq_div_iff (sub_ne_zero.2 hy)]
            linear_combination heq
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      calc ∑ t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun t => ¬ t.fst = t.snd),
              #{ξ ∈ R | t.fst.fst + ξ * t.fst.snd = t.snd.fst + ξ * t.snd.snd}
          ≤ ∑ _t ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun t => ¬ t.fst = t.snd), 1 :=
            Finset.sum_le_sum hpt
        _ ≤ #((B ×ˢ B) ×ˢ (B ×ˢ B)) := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one]
            exact Finset.card_le_card (Finset.filter_subset _ _)
        _ = #B ^ 4 := by simp [Finset.card_product]; ring
    exact Nat.add_le_add hdiag hoff
  obtain ⟨ξ₀, hξ₀R, hminE⟩ := Finset.exists_min_image R E hR_ne
  have hRE : #R * E ξ₀ ≤ (#R + #B ^ 2) * #B ^ 2 := by
    have h1 : #R * E ξ₀ ≤ ∑ ξ ∈ R, E ξ := by
      calc #R * E ξ₀ = ∑ _ξ ∈ R, E ξ₀ := by simp
        _ ≤ ∑ ξ ∈ R, E ξ := Finset.sum_le_sum fun ξ hξ => hminE ξ hξ
    calc #R * E ξ₀ ≤ #R * #B ^ 2 + #B ^ 4 := h1.trans hsum_E
      _ = (#R + #B ^ 2) * #B ^ 2 := by ring
  have hE_pos : 0 < E ξ₀ := by
    have hB4 : 0 < #B ^ 4 := by positivity
    have hcs := hE_cs ξ₀
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hcs
    omega
  have hmul : (#R * #B ^ 2) * (#B ^ 2 * E ξ₀) ≤
      ((#R + #B ^ 2) * #(B + ξ₀ • B)) * (#B ^ 2 * E ξ₀) := by
    calc (#R * #B ^ 2) * (#B ^ 2 * E ξ₀)
        = (#R * E ξ₀) * #B ^ 4 := by ring
      _ ≤ ((#R + #B ^ 2) * #B ^ 2) * (#(B + ξ₀ • B) * E ξ₀) := Nat.mul_le_mul hRE (hE_cs ξ₀)
      _ = ((#R + #B ^ 2) * #(B + ξ₀ • B)) * (#B ^ 2 * E ξ₀) := by ring
  exact ⟨ξ₀, hξ₀R, Nat.le_of_mul_le_mul_right hmul (by positivity)⟩

/-- Shared all-field Step 4 consequence from `exists_mem_ratioSet_card_add_smul_ge`. -/
private lemma katz_shen_ratioSet_energy_branch {F : Type u} [Field F] [DecidableEq F]
    {A₁ B : Finset F} (hBA : B ⊆ A₁) (hB2 : 2 ≤ #B) (h0 : (0 : F) ∉ A₁) {M N₀ : ℕ}
    (hM_add : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M) (hAM : #A₁ ≤ M)
    (hN₀ : ∀ x ∈ B, N₀ ≤ #(x • A₁ ∩ A₁))
    (h11 : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :
    #A₁ ^ 14 ≤ 864000 * M ^ 13 ∨ #(ratioSet B) * #A₁ ^ 11 ≤ 864000 * M ^ 12 := by
  have hA_pos : 0 < #A₁ := (show 0 < #B by omega).trans_le (Finset.card_le_card hBA)
  have hN₀_pos : 0 < N₀ := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, zero_pow (by decide), mul_zero] at h11
    have : 0 < #A₁ ^ 11 := by positivity
    omega
  obtain ⟨ξ₀, hξ₀R, hξ₀bd⟩ := exists_mem_ratioSet_card_add_smul_ge hB2
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, rfl⟩ := mem_ratioSet.1 hξ₀R
  have hslope := katz_shen_slope_bound hBA h0 hM_add hN₀ ha hb hc hd hcd
  set R := ratioSet B
  by_cases hcmp : #B ^ 2 ≤ #R
  · left
    have hB2_le : #B ^ 2 ≤ 2 * #(B + ((a - b) / (c - d)) • B) := by
      have hR_pos : 0 < #R := Finset.card_pos.2 ⟨_, hξ₀R⟩
      have h1 : #R * #B ^ 2 ≤ (2 * #R) * #(B + ((a - b) / (c - d)) • B) :=
        hξ₀bd.trans (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm] using h1) hR_pos
    have hB_le_M : #B ≤ M := (Finset.card_le_card hBA).trans hAM
    have hB3_le : #B ^ 3 ≤ 2 * M * #(B + ((a - b) / (c - d)) • B) := by
      calc #B ^ 3 = #B * #B ^ 2 := by ring
        _ ≤ M * (2 * #(B + ((a - b) / (c - d)) • B)) := Nat.mul_le_mul hB_le_M hB2_le
        _ = 2 * M * #(B + ((a - b) / (c - d)) • B) := by ring
    have hmul : #A₁ ^ 14 * N₀ ^ 4 ≤ (864000 * M ^ 13) * N₀ ^ 4 := by
      calc #A₁ ^ 14 * N₀ ^ 4
          = #A₁ ^ 11 * (#A₁ ^ 3 * N₀ ^ 4) := by ring
        _ ≤ (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) :=
            Nat.mul_le_mul_right _ h11
        _ ≤ (16000 * M ^ 4 * (2 * M * #(B + ((a - b) / (c - d)) • B)) * N₀ ^ 4) *
              (#A₁ ^ 3 * N₀ ^ 4) := by gcongr
        _ = 32000 * M ^ 5 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)) * N₀ ^ 4 := by ring
        _ ≤ 32000 * M ^ 5 * (27 * M ^ 8) * N₀ ^ 4 := by gcongr
        _ = (864000 * M ^ 13) * N₀ ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · right
    have hR_le : #R ≤ 2 * #(B + ((a - b) / (c - d)) • B) := by
      have hB2_pos : 0 < #B ^ 2 := by positivity
      have h1 : #R * #B ^ 2 ≤ (2 * #B ^ 2) * #(B + ((a - b) / (c - d)) • B) :=
        hξ₀bd.trans (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_of_mul_le_mul_right
        (by simpa [mul_assoc, mul_comm, mul_left_comm] using h1) hB2_pos
    have hB_le_A : #B ≤ #A₁ := Finset.card_le_card hBA
    calc #R * #A₁ ^ 11
        ≤ (2 * #(B + ((a - b) / (c - d)) • B)) * (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) :=
          Nat.mul_le_mul hR_le h11
      _ ≤ (2 * #(B + ((a - b) / (c - d)) • B)) * (16000 * M ^ 4 * #A₁ ^ 3 * N₀ ^ 4) := by gcongr
      _ = 32000 * M ^ 4 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ((a - b) / (c - d)) • B)) := by ring
      _ ≤ 32000 * M ^ 4 * (27 * M ^ 8) := Nat.mul_le_mul_left _ hslope
      _ = 864000 * M ^ 12 := by ring

/-- Unified zero-free `ZMod p` Katz–Shen disjunction for both `A + A` (`isSub = false`) and
`A - A` (`isSub = true`). -/
private lemma katz_shen_zmod_ne_zero_core {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (h0 : (0 : ZMod p) ∉ A) (isSub : Bool) :
    let M := max (if isSub then #(A - A) else #(A + A)) (#(A * A))
    #A ^ 14 ≤ 3456000 * M ^ 13 ∨ p * #A ^ 11 ≤ 864000 * M ^ 12 := by
  intro M
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · left; simp
  have hAM : #A ≤ M := by
    obtain ⟨a, ha⟩ := hAne
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hP : #A ≤ #(A * A) := by
      rw [← card_smul_eq_of_ne_zero ha0 A]
      exact Finset.card_le_card fun z hz => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_smul_finset.1 hz
        exact Finset.mul_mem_mul ha hb
    exact hP.trans (le_max_right _ _)
  obtain ⟨a₀, B, j, N₀, ha₀, ha₀_ne, hBA, hBne, hN₀, _, _, h11⟩ :=
    exists_dyadic_bucket hAne h0 (le_max_right _ _ : #(A * A) ≤ M)
  let A₁ : Finset (ZMod p) := a₀⁻¹ • A
  have hA₁_card : #A₁ = #A := card_smul_eq_of_ne_zero (inv_ne_zero ha₀_ne) A
  have hA₁_0 : (0 : ZMod p) ∉ A₁ := fun h => by
    obtain ⟨x, hxA, hx0⟩ := Finset.mem_smul_finset.1 h
    exact h0 (((mul_eq_zero.1 hx0).resolve_left (inv_ne_zero ha₀_ne)) ▸ hxA)
  have hA₁_add : #(A₁ + A₁) = #(A + A) := by
    rw [← smul_add_smul, card_smul_eq_of_ne_zero (inv_ne_zero ha₀_ne)]
  have hA₁_sub : #(A₁ - A₁) = #(A - A) := by
    rw [← smul_sub_smul, card_smul_eq_of_ne_zero (inv_ne_zero ha₀_ne)]
  have hM_cond : #(A₁ + A₁) ≤ M ∨ #(A₁ - A₁) ≤ M := by
    cases isSub
    · left; rw [hA₁_add]; exact le_max_left _ _
    · right; rw [hA₁_sub]; exact le_max_left _ _
  have hA₁M : #A₁ ≤ M := hA₁_card ▸ hAM
  rw [← hA₁_card]
  by_cases hB1 : #B = 1
  · left
    obtain ⟨x, hxB⟩ := hBne
    have hN₀_le : N₀ ≤ #A₁ := (hN₀ x hxB).trans (Finset.card_le_card Finset.inter_subset_right)
    have h7 : #A₁ ^ 7 ≤ 16000 * M ^ 4 := by
      have hmul : #A₁ ^ 7 * #A₁ ^ 4 ≤ (16000 * M ^ 4) * #A₁ ^ 4 := by
        calc #A₁ ^ 7 * #A₁ ^ 4 = #A₁ ^ 11 := by ring
          _ ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := h11
          _ ≤ 16000 * M ^ 4 * 1 ^ 3 * #A₁ ^ 4 := by rw [hB1]; gcongr
          _ = (16000 * M ^ 4) * #A₁ ^ 4 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by rw [hA₁_card]; positivity)
    have hM1 : 1 ≤ M := hAne.card_pos.trans_le hAM
    calc #A₁ ^ 14 = #A₁ ^ 7 * #A₁ ^ 7 := by ring
      _ ≤ (16000 * M ^ 4) * M ^ 7 := Nat.mul_le_mul h7 (Nat.pow_le_pow_left hA₁M 7)
      _ = 16000 * M ^ 11 := by ring
      _ ≤ 3456000 * (M ^ 11 * M ^ 2) := by
          have : M ^ 11 ≤ M ^ 11 * M ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
          omega
      _ = 3456000 * M ^ 13 := by ring
  · have hB2 : 2 ≤ #B := by have := hBne.card_pos; omega
    by_cases hRuniv : ratioSet B = Finset.univ
    · rcases katz_shen_ratioSet_energy_branch hBA hB2 hA₁_0 hM_cond hA₁M hN₀ h11 with hL | hR
      · left; exact hL.trans (Nat.mul_le_mul_right _ (by decide))
      · right
        rw [hRuniv, Finset.card_univ, ZMod.card] at hR
        exact hR
    · left
      have hp : p.Prime := Fact.out
      have hex_out : ∃ k : ℕ, (k : ZMod p) ∉ ratioSet B := by
        have hne : ∃ z : ZMod p, z ∉ ratioSet B := by
          by_contra hall
          push Not at hall
          exact hRuniv (Finset.eq_univ_iff_forall.2 hall)
        obtain ⟨z, hz⟩ := hne
        exact ⟨z.val, by simpa [ZMod.natCast_zmod_val] using hz⟩
      classical
      let k := Nat.find hex_out
      have hk_out : (k : ZMod p) ∉ ratioSet B := Nat.find_spec hex_out
      have hk_pos : 1 ≤ k := by
        by_contra h0k
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero] at hk_out
        exact hk_out (zero_mem_ratioSet hB2)
      let ξ₀ : ZMod p := ((k - 1 : ℕ) : ZMod p)
      have hξ₀_in : ξ₀ ∈ ratioSet B := by
        have := Nat.find_min hex_out (show k - 1 < k by omega)
        exact not_not.1 this
      have hξ₀_next : ξ₀ + 1 ∉ ratioSet B := by
        have heq : ξ₀ + 1 = (k : ZMod p) := by
          dsimp only [ξ₀]
          rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel hk_pos]
        rw [heq]; exact hk_out
      have hN₀_pos : 0 < N₀ := by
        by_contra h
        have hN0 : N₀ = 0 := Nat.eq_zero_of_not_pos h
        have h11' : #A₁ ^ 11 ≤ 16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4 := h11
        rw [hN0, zero_pow (by decide), mul_zero] at h11'
        have : 0 < #A₁ ^ 11 := by rw [hA₁_card]; exact pow_pos hAne.card_pos 11
        omega
      cases isSub
      · obtain ⟨B', hB'B, hB'card, hB'bd⟩ :=
          petridis_katz_shen_subset_add B B (ξ₀ • B) (r := 1) (s := 2)
        have hinj : #B' ^ 2 ≤ #(B' + B + ξ₀ • B) := by
          rw [sq, ← Finset.card_product]
          refine Finset.card_le_card_of_injOn
            (fun q : ZMod p × ZMod p => q.fst + (ξ₀ + 1) * q.snd) ?_ ?_
          · intro q hq
            have hq1 := (Finset.mem_product.1 hq).left
            have hq2 := (Finset.mem_product.1 hq).right
            dsimp only
            have hrew : q.fst + (ξ₀ + 1) * q.snd = q.fst + q.snd + ξ₀ * q.snd := by ring
            rw [hrew]
            exact Finset.add_mem_add (Finset.add_mem_add hq1 (hB'B hq2))
              (Finset.mem_smul_finset.2 ⟨q.snd, hB'B hq2, rfl⟩)
          · intro q₁ hq₁ q₂ hq₂ heq
            dsimp only at heq
            have hy : q₁.snd = q₂.snd := by
              by_contra hne
              apply hξ₀_next
              refine mem_ratioSet.2 ⟨q₁.fst, hB'B (Finset.mem_product.1 hq₁).left,
                q₂.fst, hB'B (Finset.mem_product.1 hq₂).left,
                q₂.snd, hB'B (Finset.mem_product.1 hq₂).right,
                q₁.snd, hB'B (Finset.mem_product.1 hq₁).right, Ne.symm hne, ?_⟩
              rw [div_eq_iff (sub_ne_zero.2 (Ne.symm hne))]
              linear_combination heq
            have hx : q₁.fst = q₂.fst := by rw [hy] at heq; linear_combination heq
            exact Prod.ext hx hy
        have hB3 : #B ^ 3 ≤ 8 * M * #(B + ξ₀ • B) := by
          have hBB : #(B + B) ≤ M :=
            (Finset.card_le_card (Finset.add_subset_add hBA hBA)).trans
              (hA₁_add.le.trans (le_max_left _ _))
          rw [one_mul] at hB'bd
          calc #B ^ 3 = #B ^ 2 * #B := by ring
            _ ≤ (2 * #B') ^ 2 * #B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
            _ = 4 * (#B' ^ 2 * #B) := by ring
            _ ≤ 4 * (#(B' + B + ξ₀ • B) * #B) := by gcongr
            _ = 4 * (#B * #(B' + B + ξ₀ • B)) := by ring
            _ ≤ 4 * (2 * #(B + B) * #(B + ξ₀ • B)) := Nat.mul_le_mul_left 4 hB'bd
            _ ≤ 4 * (2 * M * #(B + ξ₀ • B)) := by gcongr
            _ = 8 * M * #(B + ξ₀ • B) := by ring
        obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, hξeq⟩ := mem_ratioSet.1 hξ₀_in
        have hslope := katz_shen_slope_bound hBA hA₁_0 hM_cond hN₀ ha hb hc hd hcd
        rw [hξeq] at hslope
        have hmul : #A₁ ^ 14 * N₀ ^ 4 ≤ (3456000 * M ^ 13) * N₀ ^ 4 := by
          calc #A₁ ^ 14 * N₀ ^ 4
              = #A₁ ^ 11 * (#A₁ ^ 3 * N₀ ^ 4) := by ring
            _ ≤ (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) :=
                Nat.mul_le_mul_right _ h11
            _ ≤ (16000 * M ^ 4 * (8 * M * #(B + ξ₀ • B)) * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by
                gcongr
            _ = 128000 * M ^ 5 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ₀ • B)) * N₀ ^ 4 := by ring
            _ ≤ 128000 * M ^ 5 * (27 * M ^ 8) * N₀ ^ 4 := by gcongr
            _ = (3456000 * M ^ 13) * N₀ ^ 4 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      · obtain ⟨B', hB'B, hB'card, hB'bd⟩ :=
          petridis_katz_shen_subset_add B (-B) (-(ξ₀ • B)) (r := 1) (s := 2)
        have hinj : #B' ^ 2 ≤ #(B' + -B + -(ξ₀ • B)) := by
          rw [sq, ← Finset.card_product]
          refine Finset.card_le_card_of_injOn
            (fun q : ZMod p × ZMod p => q.fst - (ξ₀ + 1) * q.snd) ?_ ?_
          · intro q hq
            have hq1 := (Finset.mem_product.1 hq).left
            have hq2 := (Finset.mem_product.1 hq).right
            dsimp only
            have hrew : q.fst - (ξ₀ + 1) * q.snd = q.fst + (-q.snd) + (-(ξ₀ * q.snd)) := by ring
            rw [hrew]
            exact Finset.add_mem_add
              (Finset.add_mem_add hq1 (Finset.neg_mem_neg (hB'B hq2)))
              (Finset.neg_mem_neg (Finset.mem_smul_finset.2 ⟨q.snd, hB'B hq2, rfl⟩))
          · intro q₁ hq₁ q₂ hq₂ heq
            dsimp only at heq
            have hy : q₁.snd = q₂.snd := by
              by_contra hne
              apply hξ₀_next
              refine mem_ratioSet.2 ⟨q₁.fst, hB'B (Finset.mem_product.1 hq₁).left,
                q₂.fst, hB'B (Finset.mem_product.1 hq₂).left,
                q₁.snd, hB'B (Finset.mem_product.1 hq₁).right,
                q₂.snd, hB'B (Finset.mem_product.1 hq₂).right, hne, ?_⟩
              rw [div_eq_iff (sub_ne_zero.2 hne)]
              linear_combination heq
            have hx : q₁.fst = q₂.fst := by rw [hy] at heq; linear_combination heq
            exact Prod.ext hx hy
        have hneg_smul : -(ξ₀ • B) = (-ξ₀) • B := by
          ext z
          simp only [Finset.mem_neg, Finset.mem_smul_finset, smul_eq_mul]
          constructor
          · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, by ring⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨ξ₀ * x, ⟨x, hx, rfl⟩, by ring⟩
        have hB3 : #B ^ 3 ≤ 8 * M * #(B + (-ξ₀) • B) := by
          have hBB : #(B + -B) ≤ M := by
            rw [← sub_eq_add_neg]
            exact (Finset.card_le_card (Finset.sub_subset_sub hBA hBA)).trans
              (hA₁_sub.le.trans (le_max_left _ _))
          rw [one_mul, hneg_smul] at hB'bd
          calc #B ^ 3 = #B ^ 2 * #B := by ring
            _ ≤ (2 * #B') ^ 2 * #B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
            _ = 4 * (#B' ^ 2 * #B) := by ring
            _ ≤ 4 * (#(B' + -B + -(ξ₀ • B)) * #B) := by gcongr
            _ = 4 * (#B * #(B' + -B + (-ξ₀) • B)) := by rw [hneg_smul]; ring
            _ ≤ 4 * (2 * #(B + -B) * #(B + (-ξ₀) • B)) := Nat.mul_le_mul_left 4 hB'bd
            _ ≤ 4 * (2 * M * #(B + (-ξ₀) • B)) := by gcongr
            _ = 8 * M * #(B + (-ξ₀) • B) := by ring
        have hnegξ_in : -ξ₀ ∈ ratioSet B := neg_mem_ratioSet hξ₀_in
        obtain ⟨a, ha, b, hb, c, hc, d, hd, hcd, hξeq⟩ := mem_ratioSet.1 hnegξ_in
        have hslope := katz_shen_slope_bound hBA hA₁_0 hM_cond hN₀ ha hb hc hd hcd
        rw [hξeq] at hslope
        have hmul : #A₁ ^ 14 * N₀ ^ 4 ≤ (3456000 * M ^ 13) * N₀ ^ 4 := by
          calc #A₁ ^ 14 * N₀ ^ 4
              = #A₁ ^ 11 * (#A₁ ^ 3 * N₀ ^ 4) := by ring
            _ ≤ (16000 * M ^ 4 * #B ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) :=
                Nat.mul_le_mul_right _ h11
            _ ≤ (16000 * M ^ 4 * (8 * M * #(B + (-ξ₀) • B)) * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by
                gcongr
            _ = 128000 * M ^ 5 * (#A₁ ^ 3 * N₀ ^ 4 * #(B + (-ξ₀) • B)) * N₀ ^ 4 := by ring
            _ ≤ 128000 * M ^ 5 * (27 * M ^ 8) * N₀ ^ 4 := by gcongr
            _ = (3456000 * M ^ 13) * N₀ ^ 4 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **Log-free Katz–Shen sum–product disjunction in `ZMod p`** for zero-free sets. -/
theorem katz_shen_sum_product_ne_zero {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (h0 : (0 : ZMod p) ∉ A) :
    #A ^ 14 ≤ 3456000 * max (#(A + A)) (#(A * A)) ^ 13 ∨
      p * #A ^ 11 ≤ 864000 * max (#(A + A)) (#(A * A)) ^ 12 := by
  simpa using katz_shen_zmod_ne_zero_core A h0 false

private lemma katz_shen_zmod_all_core {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (isSub : Bool) :
    let M := max (if isSub then #(A - A) else #(A + A)) (#(A * A))
    (#A ^ 14 ≤ 6000000 * M ^ 13 ∨ p * #A ^ 11 ≤ 1500000 * M ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * M ^ 13 := by
  intro M
  have hAM : #A ≤ M := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Nat.zero_le _
    · cases isSub
      · refine le_trans ?_ (le_max_left _ _)
        have hsub : A.image (a + ·) ⊆ A + A := fun z hz => by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.add_mem_add ha hb
        rw [← Finset.card_image_of_injective A (add_right_injective a)]
        exact Finset.card_le_card hsub
      · refine le_trans ?_ (le_max_left _ _)
        have hsub : A.image (· - a) ⊆ A - A := fun z hz => by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.sub_mem_sub hb ha
        rw [← Finset.card_image_of_injective A (sub_left_injective)]
        exact Finset.card_le_card hsub
  have hdisj : #A ^ 14 ≤ 6000000 * M ^ 13 ∨ p * #A ^ 11 ≤ 1500000 * M ^ 12 := by
    by_cases hsmall : #A ≤ 28
    · left
      calc #A ^ 14 = #A * #A ^ 13 := by ring
        _ ≤ 28 * M ^ 13 := Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hAM 13)
        _ ≤ 6000000 * M ^ 13 := Nat.mul_le_mul_right _ (by decide)
    · let A₀ := A.erase 0
      have hsub : A₀ ⊆ A := Finset.erase_subset 0 A
      have hM₀ : max (if isSub then #(A₀ - A₀) else #(A₀ + A₀)) (#(A₀ * A₀)) ≤ M := by
        refine max_le ?_ ((Finset.card_le_card (Finset.mul_subset_mul hsub hsub)).trans
          (le_max_right _ _))
        cases isSub
        · exact (Finset.card_le_card (Finset.add_subset_add hsub hsub)).trans (le_max_left _ _)
        · exact (Finset.card_le_card (Finset.sub_subset_sub hsub hsub)).trans (le_max_left _ _)
      have h2829 : 28 * #A ≤ 29 * #A₀ := by
        have : #A - 1 ≤ #A₀ := by
          dsimp only [A₀]
          by_cases h0 : (0 : ZMod p) ∈ A
          · rw [Finset.card_erase_of_mem h0]
          · rw [Finset.erase_eq_of_notMem h0]; omega
        omega
      rcases katz_shen_zmod_ne_zero_core A₀ (Finset.notMem_erase 0 A) isSub with h1 | h2
      · left
        have hconst : 29 ^ 14 * 3456000 ≤ 6000000 * 28 ^ 14 := by decide
        have hmul : #A ^ 14 * 28 ^ 14 ≤ (6000000 * M ^ 13) * 28 ^ 14 := by
          calc #A ^ 14 * 28 ^ 14 = (28 * #A) ^ 14 := by ring
            _ ≤ (29 * #A₀) ^ 14 := Nat.pow_le_pow_left h2829 14
            _ = 29 ^ 14 * #A₀ ^ 14 := by ring
            _ ≤ 29 ^ 14 * (3456000 * M ^ 13) :=
                Nat.mul_le_mul_left _
                  (h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 13)))
            _ = (29 ^ 14 * 3456000) * M ^ 13 := by ring
            _ ≤ (6000000 * 28 ^ 14) * M ^ 13 := Nat.mul_le_mul_right _ hconst
            _ = (6000000 * M ^ 13) * 28 ^ 14 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by decide)
      · right
        have hconst : 29 ^ 11 * 864000 ≤ 1500000 * 28 ^ 11 := by decide
        have hmul : (p * #A ^ 11) * 28 ^ 11 ≤ (1500000 * M ^ 12) * 28 ^ 11 := by
          calc (p * #A ^ 11) * 28 ^ 11 = p * (28 * #A) ^ 11 := by ring
            _ ≤ p * (29 * #A₀) ^ 11 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left h2829 11)
            _ = 29 ^ 11 * (p * #A₀ ^ 11) := by ring
            _ ≤ 29 ^ 11 * (864000 * M ^ 12) :=
                Nat.mul_le_mul_left _
                  (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 12)))
            _ = (29 ^ 11 * 864000) * M ^ 12 := by ring
            _ ≤ (1500000 * 28 ^ 11) * M ^ 12 := Nat.mul_le_mul_right _ hconst
            _ = (1500000 * M ^ 12) * 28 ^ 11 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by decide)
  refine ⟨hdisj, ?_⟩
  rcases hdisj with h1 | h2
  · exact (min_le_left _ _).trans h1
  · refine (min_le_right _ _).trans ?_
    calc p * #A ^ 12 = (p * #A ^ 11) * #A := by ring
      _ ≤ (1500000 * M ^ 12) * M := Nat.mul_le_mul h2 hAM
      _ = 1500000 * M ^ 13 := by ring
      _ ≤ 6000000 * M ^ 13 := Nat.mul_le_mul_right _ (by decide)

/-- **Unrestricted log-free Katz–Shen sum–product theorem in `ZMod p`**. -/
theorem katz_shen_sum_product {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    (#A ^ 14 ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 ∨
      p * #A ^ 11 ≤ 1500000 * max (#(A + A)) (#(A * A)) ^ 12) ∧
      min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 := by
  simpa using katz_shen_zmod_all_core A false

/-- **Difference-product Katz–Shen theorem in `ZMod p`**. -/
theorem katz_shen_diff_product {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    min (#A ^ 14) (p * #A ^ 12) ≤ 6000000 * max (#(A - A)) (#(A * A)) ^ 13 := by
  simpa using (katz_shen_zmod_all_core A true).right

/-- **Explicit `14 / 13` sum–product growth in `ZMod p`** across both Katz–Shen and Garaev
regimes. -/
theorem katz_shen_pow_fourteen_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hreg : #A ^ 25 ≤ p ^ 13 ∨ (p ^ 13 ≤ #A ^ 24 ∧ #A ^ 15 ≤ p ^ 13)) :
    #A ^ 14 ≤ 6000000 * max (#(A + A)) (#(A * A)) ^ 13 := by
  set M := max (#(A + A)) (#(A * A))
  rcases hreg with hsmall | ⟨hmid1, hmid2⟩
  · rcases (katz_shen_sum_product A).left with h1 | h2
    · exact h1
    · have h13 := Nat.pow_le_pow_left h2 13
      have hconst : 1500000 ^ 13 ≤ 6000000 ^ 12 := by decide
      have hpow12 : (#A ^ 14) ^ 12 ≤ (6000000 * M ^ 13) ^ 12 := by
        calc (#A ^ 14) ^ 12 = #A ^ 25 * #A ^ 143 := by ring
          _ ≤ p ^ 13 * #A ^ 143 := Nat.mul_le_mul_right _ hsmall
          _ = (p * #A ^ 11) ^ 13 := by ring
          _ ≤ (1500000 * M ^ 12) ^ 13 := h13
          _ = 1500000 ^ 13 * M ^ 156 := by ring
          _ ≤ 6000000 ^ 12 * M ^ 156 := Nat.mul_le_mul_right _ hconst
          _ = (6000000 * M ^ 13) ^ 12 := by ring
      exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (Nat.zero_le _) hpow12
  · have hgar := garaev_sum_product_all (ZMod p) A
    rw [ZMod.card] at hgar
    have hSP : #(A + A) * #(A * A) ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    rcases hgar with hg1 | hg2
    · have h1 : p * #A ≤ 3 * M ^ 2 :=
        hg1.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left 3 hSP)
      have h13 := Nat.pow_le_pow_left h1 13
      have hconst : 3 ^ 13 ≤ 6000000 ^ 2 := by decide
      have hpow2 : (#A ^ 14) ^ 2 ≤ (6000000 * M ^ 13) ^ 2 := by
        calc (#A ^ 14) ^ 2 = #A ^ 15 * #A ^ 13 := by ring
          _ ≤ p ^ 13 * #A ^ 13 := Nat.mul_le_mul_right _ hmid2
          _ = (p * #A) ^ 13 := by ring
          _ ≤ (3 * M ^ 2) ^ 13 := h13
          _ = 3 ^ 13 * M ^ 26 := by ring
          _ ≤ 6000000 ^ 2 * M ^ 26 := Nat.mul_le_mul_right _ hconst
          _ = (6000000 * M ^ 13) ^ 2 := by ring
      exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) hpow2
    · rcases Nat.eq_zero_or_pos #A with hA0 | hApos
      · simp [hA0]
      have h2 : #A ^ 4 ≤ 9 * p * M ^ 2 :=
        hg2.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left (9 * p) hSP)
      have h13 := Nat.pow_le_pow_left h2 13
      have hconst : 9 ^ 13 ≤ 6000000 ^ 2 := by decide
      have hpow2 : (#A ^ 14) ^ 2 * #A ^ 24 ≤ (6000000 * M ^ 13) ^ 2 * #A ^ 24 := by
        calc (#A ^ 14) ^ 2 * #A ^ 24 = (#A ^ 4) ^ 13 := by ring
          _ ≤ (9 * p * M ^ 2) ^ 13 := h13
          _ = 9 ^ 13 * p ^ 13 * M ^ 26 := by ring
          _ ≤ 9 ^ 13 * #A ^ 24 * M ^ 26 := by gcongr
          _ = 9 ^ 13 * M ^ 26 * #A ^ 24 := by ring
          _ ≤ (6000000 ^ 2 * M ^ 26) * #A ^ 24 := by gcongr
          _ = (6000000 * M ^ 13) ^ 2 * #A ^ 24 := by ring
      exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _)
        (Nat.le_of_mul_le_mul_right hpow2 (by positivity))

/-- **Seamless unified `15 / 14` sum–product theorem across `#A ^ 8 ≤ p ^ 7`**. -/
theorem sum_product_pow_fifteen_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hA : #A ^ 8 ≤ p ^ 7) :
    #A ^ 15 ≤ 17000000 * max (#(A + A)) (#(A * A)) ^ 14 := by
  have hp : p.Prime := Fact.out
  set M := max (#(A + A)) (#(A * A))
  have hAM : #A ≤ M := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Nat.zero_le _
    · refine le_trans ?_ (le_max_left _ _)
      have hsub : A.image (a + ·) ⊆ A + A := fun z hz => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.add_mem_add ha hb
      rw [← Finset.card_image_of_injective A (add_right_injective a)]
      exact Finset.card_le_card hsub
  rcases (katz_shen_sum_product A).left with h1 | h2
  · calc #A ^ 15 = #A ^ 14 * #A := by ring
      _ ≤ (6000000 * M ^ 13) * M := Nat.mul_le_mul h1 hAM
      _ = 6000000 * M ^ 14 := by ring
      _ ≤ 17000000 * M ^ 14 := Nat.mul_le_mul_right _ (by decide)
  · have hgar := garaev_sum_product_all (ZMod p) A
    rw [ZMod.card] at hgar
    have hSP : #(A + A) * #(A * A) ≤ M ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    rcases hgar with hg1 | hg2
    · have h1 : p * #A ≤ 3 * M ^ 2 :=
        hg1.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left 3 hSP)
      have h7 := Nat.pow_le_pow_left h1 7
      calc #A ^ 15 = #A ^ 8 * #A ^ 7 := by ring
        _ ≤ p ^ 7 * #A ^ 7 := Nat.mul_le_mul_right _ hA
        _ = (p * #A) ^ 7 := by ring
        _ ≤ (3 * M ^ 2) ^ 7 := h7
        _ = 2187 * M ^ 14 := by ring
        _ ≤ 17000000 * M ^ 14 := Nat.mul_le_mul_right _ (by decide)
    · have h2' : #A ^ 4 ≤ 9 * p * M ^ 2 :=
        hg2.trans (by simpa [mul_assoc] using Nat.mul_le_mul_left (9 * p) hSP)
      have hmul : #A ^ 15 * p ≤ (17000000 * M ^ 14) * p := by
        calc #A ^ 15 * p = #A ^ 4 * (p * #A ^ 11) := by ring
          _ ≤ (9 * p * M ^ 2) * (1500000 * M ^ 12) := Nat.mul_le_mul h2' h2
          _ = (13500000 * M ^ 14) * p := by ring
          _ ≤ (17000000 * M ^ 14) * p := by gcongr; decide
      exact Nat.le_of_mul_le_mul_right hmul hp.pos

/-- **Exact subfield-coset sum–product rigidity characterization** over every field `F`. -/
theorem max_card_add_card_mul_eq_iff (F : Type u) [Field F] [DecidableEq F]
    (A : Finset F) :
    max (#(A + A)) (#(A * A)) = #A ↔
      #A ≤ 1 ∨ ∃ (K : Subfield F) (u : F), u ≠ 0 ∧ ∀ x : F, x ∈ A ↔ ∃ y : F, y ∈ K ∧ u * y = x := by
  constructor
  · intro hmax
    by_cases hle1 : #A ≤ 1
    · exact Or.inl hle1
    · right
      have hA2 : 2 ≤ #A := by omega
      have hAdd_le : #(A + A) ≤ #A := (le_max_left _ _).trans_eq hmax
      have hMul_le : #(A * A) ≤ #A := (le_max_right _ _).trans_eq hmax
      have hAdd_eq : #(A + A) = #A := by
        obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < #A)
        refine le_antisymm hAdd_le ?_
        have hsub : A.image (a + ·) ⊆ A + A := fun z hz => by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
          exact Finset.add_mem_add ha hb
        rw [← Finset.card_image_of_injective A (add_right_injective a)]
        exact Finset.card_le_card hsub
      have h0A : (0 : F) ∈ A := by
        by_contra h0not
        obtain ⟨u, huA⟩ := Finset.card_pos.1 (by omega : 0 < #A)
        have hu0 : u ≠ 0 := fun h => h0not (h ▸ huA)
        let G : Finset F := u⁻¹ • A
        have hG_card : #G = #A := card_smul_eq_of_ne_zero (inv_ne_zero hu0) A
        have h1G : (1 : F) ∈ G := Finset.mem_smul_finset.2 ⟨u, huA, inv_mul_cancel₀ hu0⟩
        have h0G : (0 : F) ∉ G := fun h => by
          obtain ⟨x, hxA, hx0⟩ := Finset.mem_smul_finset.1 h
          exact h0not (((mul_eq_zero.1 hx0).resolve_left (inv_ne_zero hu0)) ▸ hxA)
        have hG_add : #(G + G) = #G := by
          rw [← smul_add_smul, card_smul_eq_of_ne_zero (inv_ne_zero hu0), hAdd_eq, hG_card]
        have hG_mul : #(G * G) ≤ #G := by
          rw [smul_mul_smul,
            card_smul_eq_of_ne_zero (mul_ne_zero (inv_ne_zero hu0) (inv_ne_zero hu0)), hG_card]
          exact hMul_le
        have hGG_eq : G * G = G := (Finset.eq_of_subset_of_card_le
          (fun x hx => by simpa using Finset.mul_mem_mul h1G hx) hG_mul).symm
        have hadd_trans (g : F) (hg : g ∈ G) : G.image (g + ·) = G + G := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
            exact Finset.add_mem_add hg hx) ?_
          rw [Finset.card_image_of_injective G (add_right_injective g), hG_add]
        let H : Finset F := G.image fun g => g - 1
        have hH_card : #H = #G := Finset.card_image_of_injective G sub_left_injective
        have h0H : (0 : F) ∈ H := Finset.mem_image.2 ⟨1, h1G, sub_self 1⟩
        have hH_mem (x : F) : x ∈ H ↔ 1 + x ∈ G := by
          simp only [H, Finset.mem_image]
          exact ⟨fun ⟨g, hg, hEq⟩ => by
            have : 1 + x = g := by linear_combination -hEq
            rwa [this], fun h => ⟨1 + x, h, add_sub_cancel_left 1 x⟩⟩
        have hH_add (x y : F) (hx : x ∈ H) (hy : y ∈ H) : x + y ∈ H := by
          rw [hH_mem] at hx hy ⊢
          have hmem : (1 + x) + (1 + y) ∈ G + G := Finset.add_mem_add hx hy
          rw [← hadd_trans 1 h1G] at hmem
          obtain ⟨g, hgG, hgEq⟩ := Finset.mem_image.1 hmem
          have : 1 + (x + y) = g := by linear_combination -hgEq
          rwa [this]
        have hH_neg (x : F) (hx : x ∈ H) : -x ∈ H := by
          rw [hH_mem] at hx ⊢
          have hmem : (1 : F) + 1 ∈ G + G := Finset.add_mem_add h1G h1G
          rw [← hadd_trans (1 + x) hx] at hmem
          obtain ⟨g, hgG, hgEq⟩ := Finset.mem_image.1 hmem
          have : 1 + (-x) = g := by linear_combination -hgEq
          rwa [this]
        have hH_mul_mem (k h : F) (hk : k ∈ H) (hh : h ∈ H) : k * h ∈ H := by
          have hprod : (1 + k) * (1 + h) ∈ G := hGG_eq ▸
            Finset.mul_mem_mul ((hH_mem k).1 hk) ((hH_mem h).1 hh)
          have hsumH : k + h + k * h ∈ H := (hH_mem _).2 (by
            have : 1 + (k + h + k * h) = (1 + k) * (1 + h) := by ring
            rwa [this])
          have hkh : -(k + h) ∈ H := hH_neg _ (hH_add k h hk hh)
          have hres := hH_add _ _ hsumH hkh
          have hcancel : k + h + k * h + -(k + h) = k * h := by ring
          rwa [hcancel] at hres
        have hH_ne0 : ∃ k ∈ H, k ≠ 0 := by
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < #H)
          by_cases ha0 : a = 0
          · exact ⟨b, hb, fun hb0 => hab (ha0.trans hb0.symm)⟩
          · exact ⟨a, ha, ha0⟩
        obtain ⟨k, hkH, hk0⟩ := hH_ne0
        have hkH_eq : k • H = H := Finset.eq_of_subset_of_card_le
          (fun z hz => by
            obtain ⟨h, hh, rfl⟩ := Finset.mem_smul_finset.1 hz
            exact hH_mul_mem k h hkH hh)
          (by rw [card_smul_eq_of_ne_zero hk0])
        have h1H : (1 : F) ∈ H := by
          have hkmem : k ∈ k • H := hkH_eq.symm ▸ hkH
          obtain ⟨h₁, hh₁, heq⟩ := Finset.mem_smul_finset.1 hkmem
          have : h₁ = 1 := mul_left_cancel₀ hk0 (by simpa using heq)
          exact this ▸ hh₁
        have hneg1H : (-1 : F) ∈ H := hH_neg 1 h1H
        have h0G' : (0 : F) ∈ G := by
          have := (hH_mem (-1)).1 hneg1H
          simpa using this
        exact h0G h0G'
      have hex_u : ∃ u ∈ A, u ≠ 0 := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < #A)
        by_cases ha0 : a = 0
        · exact ⟨b, hb, fun hb0 => hab (ha0.trans hb0.symm)⟩
        · exact ⟨a, ha, ha0⟩
      obtain ⟨u, huA, hu0⟩ := hex_u
      let S : Finset F := u⁻¹ • A
      have hS_card : #S = #A := card_smul_eq_of_ne_zero (inv_ne_zero hu0) A
      have h0S : (0 : F) ∈ S := Finset.mem_smul_finset.2 ⟨0, h0A, mul_zero _⟩
      have h1S : (1 : F) ∈ S := Finset.mem_smul_finset.2 ⟨u, huA, inv_mul_cancel₀ hu0⟩
      have hS_add_le : #(S + S) ≤ #S := by
        rw [← smul_add_smul, card_smul_eq_of_ne_zero (inv_ne_zero hu0), hS_card]; exact hAdd_le
      have hS_mul_le : #(S * S) ≤ #S := by
        rw [smul_mul_smul,
          card_smul_eq_of_ne_zero (mul_ne_zero (inv_ne_zero hu0) (inv_ne_zero hu0)), hS_card]
        exact hMul_le
      have hSS_add : S + S = S := (Finset.eq_of_subset_of_card_le
        (fun x hx => by simpa using Finset.add_mem_add h0S hx) hS_add_le).symm
      have hSS_mul : S * S = S := (Finset.eq_of_subset_of_card_le
        (fun x hx => by simpa using Finset.mul_mem_mul h1S hx) hS_mul_le).symm
      have hS_neg (x : F) (hx : x ∈ S) : -x ∈ S := by
        have heq : S.image (x + ·) = S := Finset.eq_of_subset_of_card_le
          (fun z hz => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
            exact hSS_add ▸ Finset.add_mem_add hx hy)
          (by rw [Finset.card_image_of_injective S (add_right_injective x)])
        have h0mem : (0 : F) ∈ S.image (x + ·) := heq.symm ▸ h0S
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 h0mem
        have : y = -x := by linear_combination hxy
        exact this ▸ hy
      have hS_inv (x : F) (hx : x ∈ S) : x⁻¹ ∈ S := by
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact h0S
        · have heq : x • S = S := Finset.eq_of_subset_of_card_le
            (fun z hz => by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hz
              exact hSS_mul ▸ Finset.mul_mem_mul hx hy)
            (by rw [card_smul_eq_of_ne_zero hx0])
          have h1mem : (1 : F) ∈ x • S := heq.symm ▸ h1S
          obtain ⟨y, hy, hxy⟩ := Finset.mem_smul_finset.1 h1mem
          have : y = x⁻¹ := mul_left_cancel₀ hx0 (by simpa [mul_inv_cancel₀ hx0] using hxy)
          exact this ▸ hy
      let K : Subfield F :=
        { carrier := (S : Set F)
          zero_mem' := h0S
          one_mem' := h1S
          add_mem' := fun hx hy => hSS_add ▸ Finset.add_mem_add hx hy
          neg_mem' := fun {x} hx => hS_neg x hx
          mul_mem' := fun hx hy => hSS_mul ▸ Finset.mul_mem_mul hx hy
          inv_mem' := fun {x} hx => hS_inv x hx }
      refine ⟨K, u, hu0, fun x => ?_⟩
      change x ∈ A ↔ ∃ y : F, y ∈ S ∧ u * y = x
      constructor
      · intro hxA
        exact ⟨u⁻¹ * x, Finset.mem_smul_finset.2 ⟨x, hxA, rfl⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]⟩
      · rintro ⟨y, hyS, rfl⟩
        obtain ⟨a, haA, rfl⟩ := Finset.mem_smul_finset.1 hyS
        simpa [← mul_assoc, mul_inv_cancel₀ hu0] using haA
  · rintro (hle1 | ⟨K, u, hu0, hAK⟩)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
      · rw [Finset.card_eq_zero.1 h0]; simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        simp
    · have hadd : A + A = A := by
        ext x
        rw [Finset.mem_add, hAK x]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          obtain ⟨ya, hya, rfl⟩ := (hAK a).1 ha
          obtain ⟨yb, hyb, rfl⟩ := (hAK b).1 hb
          exact ⟨ya + yb, K.add_mem hya hyb, by ring⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨0, (hAK 0).2 ⟨0, K.zero_mem, mul_zero u⟩, u * y, (hAK _).2 ⟨y, hy, rfl⟩,
            zero_add _⟩
      have hmul : A * A = u • A := by
        ext x
        rw [Finset.mem_mul, Finset.mem_smul_finset]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          obtain ⟨ya, hya, rfl⟩ := (hAK a).1 ha
          obtain ⟨yb, hyb, rfl⟩ := (hAK b).1 hb
          exact ⟨u * (ya * yb), (hAK _).2 ⟨ya * yb, K.mul_mem hya hyb, rfl⟩, by simp; ring⟩
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨y, hy, rfl⟩ := (hAK a).1 ha
          exact ⟨u, (hAK u).2 ⟨1, K.one_mem, mul_one u⟩, u * y, (hAK _).2 ⟨y, hy, rfl⟩, rfl⟩
      rw [hadd, hmul, card_smul_eq_of_ne_zero hu0, max_self]

/-- **Prime-field sum–product rigidity**: in `ZMod p`, `max (#(A + A)) (#(A * A)) = #A` iff
`#A ≤ 1 ∨ A = Finset.univ`. -/
theorem max_card_add_card_mul_eq_iff_zmod {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    max (#(A + A)) (#(A * A)) = #A ↔ #A ≤ 1 ∨ A = univ := by
  rw [max_card_add_card_mul_eq_iff (ZMod p) A]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨K, u, hu0, hAK⟩
    have hKuniv : ∀ z : ZMod p, z ∈ K := fun z => by
      have hnat : ∀ n : ℕ, (n : ZMod p) ∈ K := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ]; exact K.add_mem ih K.one_mem
      simpa [ZMod.natCast_zmod_val] using hnat z.val
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact (hAK x).2 ⟨u⁻¹ * x, hKuniv _, by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]⟩
  · rintro rfl
    exact ⟨⊤, 1, one_ne_zero, fun x => by simp⟩

/-- **Quantitative `25 / 24` Bourgain–Katz–Tao (2004) sum–product dichotomy** in exact `ℕ` over any
field `F` (specializing directly to every finite field `F`, with `(K : Set F).Finite` certifying
finiteness of the exceptional subfield `K`). Uses a Katz–Shen (2008)-style ratio-set /
`4 / 5` reverse-dyadic argument with explicit log-free `25 / 24` constants rather than
Bourgain–Katz–Tao (2004)'s unspecified `1 + ε`. -/
theorem bourgain_katz_tao_finiteField_sum_product (F : Type u) [Field F] [DecidableEq F]
    (A : Finset F) :
    let M := max (#(A + A)) (#(A * A))
    #A ^ 25 ≤ 3000000000 * M ^ 24 ∨
      ∃ (K : Subfield F) (B : Finset F) (u v : F),
        (K : Set F).Finite ∧
        u ≠ 0 ∧ B ⊆ A ∧ (∀ x ∈ B, ∃ y : F, y ∈ K ∧ x = u * y + v) ∧
        (K : Set F).ncard * #A ^ 11 ≤ 1500000 * M ^ 12 ∧
        #A ^ 7 ≤ 20000 * M ^ 4 * #B ^ 3 := by
  intro M
  have hAM : #A ≤ M := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact Nat.zero_le _
    · refine le_trans ?_ (le_max_left _ _)
      have hsub : A.image (a + ·) ⊆ A + A := fun z hz => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.add_mem_add ha hb
      rw [← Finset.card_image_of_injective A (add_right_injective a)]
      exact Finset.card_le_card hsub
  have hne0_core : ∀ (A₀ : Finset F), (0 : F) ∉ A₀ → A₀.Nonempty →
      let M₀ := max (#(A₀ + A₀)) (#(A₀ * A₀))
      #A₀ ^ 25 ≤ 1492992000 * M₀ ^ 24 ∨
        ∃ (K : Subfield F) (B₀ : Finset F) (u v : F),
          (K : Set F).Finite ∧
          u ≠ 0 ∧ B₀ ⊆ A₀ ∧ (∀ x ∈ B₀, ∃ y : F, y ∈ K ∧ x = u * y + v) ∧
          (K : Set F).ncard * #A₀ ^ 11 ≤ 864000 * M₀ ^ 12 ∧
          #A₀ ^ 7 ≤ 16000 * M₀ ^ 4 * #B₀ ^ 3 := by
    intro A₀ h0 hA₀ne M₀
    have hA₀M₀ : #A₀ ≤ M₀ := by
      obtain ⟨a, ha⟩ := hA₀ne
      refine le_trans ?_ (le_max_left _ _)
      have hsub : A₀.image (a + ·) ⊆ A₀ + A₀ := fun z hz => by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.add_mem_add ha hb
      rw [← Finset.card_image_of_injective A₀ (add_right_injective a)]
      exact Finset.card_le_card hsub
    obtain ⟨a₀, B, j, N₀, ha₀, ha₀_ne, hBA, hBne, hN₀, h2j_N₀, hcube, h11⟩ :=
      exists_dyadic_bucket hA₀ne h0 (le_max_right _ _ : #(A₀ * A₀) ≤ M₀)
    let A₁ : Finset F := a₀⁻¹ • A₀
    have hA₁_card : #A₁ = #A₀ := card_smul_eq_of_ne_zero (inv_ne_zero ha₀_ne) A₀
    have hA₁_0 : (0 : F) ∉ A₁ := fun h => by
      obtain ⟨x, hxA, hx0⟩ := Finset.mem_smul_finset.1 h
      exact h0 (((mul_eq_zero.1 hx0).resolve_left (inv_ne_zero ha₀_ne)) ▸ hxA)
    have hA₁_add : #(A₁ + A₁) = #(A₀ + A₀) := by
      rw [← smul_add_smul, card_smul_eq_of_ne_zero (inv_ne_zero ha₀_ne)]
    have hM_cond : #(A₁ + A₁) ≤ M₀ ∨ #(A₁ - A₁) ≤ M₀ := Or.inl (hA₁_add.le.trans (le_max_left _ _))
    have hA₁M₀ : #A₁ ≤ M₀ := hA₁_card ▸ hA₀M₀
    have hN₀_pos : 0 < N₀ := by
      by_contra h
      have hN0 : N₀ = 0 := Nat.eq_zero_of_not_pos h
      have h11' : #A₁ ^ 11 ≤ 16000 * M₀ ^ 4 * #B ^ 3 * N₀ ^ 4 := h11
      rw [hN0, zero_pow (by decide), mul_zero] at h11'
      have : 0 < #A₁ ^ 11 := by rw [hA₁_card]; exact pow_pos hA₀ne.card_pos 11
      omega
    by_cases hB1 : #B = 1
    · left
      obtain ⟨x, hxB⟩ := hBne
      have hN₀_le : N₀ ≤ #A₁ := (hN₀ x hxB).trans (Finset.card_le_card Finset.inter_subset_right)
      have h7 : #A₁ ^ 7 ≤ 16000 * M₀ ^ 4 := by
        have hmul : #A₁ ^ 7 * #A₁ ^ 4 ≤ (16000 * M₀ ^ 4) * #A₁ ^ 4 := by
          calc #A₁ ^ 7 * #A₁ ^ 4 = #A₁ ^ 11 := by ring
            _ ≤ 16000 * M₀ ^ 4 * #B ^ 3 * N₀ ^ 4 := h11
            _ ≤ 16000 * M₀ ^ 4 * 1 ^ 3 * #A₁ ^ 4 := by rw [hB1]; gcongr
            _ = (16000 * M₀ ^ 4) * #A₁ ^ 4 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by rw [hA₁_card]; exact pow_pos hA₀ne.card_pos 4)
      have hM₀_pos : 1 ≤ M₀ := hA₀ne.card_pos.trans_le hA₀M₀
      rw [← hA₁_card]
      calc #A₁ ^ 25 = #A₁ ^ 7 * #A₁ ^ 18 := by ring
        _ ≤ (16000 * M₀ ^ 4) * M₀ ^ 18 := Nat.mul_le_mul h7 (Nat.pow_le_pow_left hA₁M₀ 18)
        _ = 16000 * M₀ ^ 22 := by ring
        _ ≤ 1492992000 * (M₀ ^ 22 * M₀ ^ 2) := by
            have : M₀ ^ 22 ≤ M₀ ^ 22 * M₀ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
            omega
        _ = 1492992000 * M₀ ^ 24 := by ring
    · have hB2 : 2 ≤ #B := by have := hBne.card_pos; omega
      let Q : Finset F := ratioSet B
      have hfinish_B3 (ξ₁ ξ₂ : F) (hξ₁ : ξ₁ ∈ Q) (hξ₂ : ξ₂ ∈ Q)
          (hB3 : #B ^ 3 ≤ 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) :
          #A₀ ^ 25 ≤ 1492992000 * M₀ ^ 24 := by
        obtain ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, d₁, hd₁, hcd₁, hq₁⟩ := mem_ratioSet.1 hξ₁
        obtain ⟨a₂, ha₂, b₂, hb₂, c₂, hc₂, d₂, hd₂, hcd₂, hq₂⟩ := mem_ratioSet.1 hξ₂
        have hs1 := katz_shen_slope_bound hBA hA₁_0 hM_cond hN₀ ha₁ hb₁ hc₁ hd₁ hcd₁
        have hs2 := katz_shen_slope_bound hBA hA₁_0 hM_cond hN₀ ha₂ hb₂ hc₂ hd₂ hcd₂
        rw [hq₁] at hs1
        rw [hq₂] at hs2
        have h2j_le : 2 ^ (4 * j) ≤ 2 ^ (8 * j) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2j8 : (2 ^ j * #A₁ ^ 2) ^ 8 ≤ (2 * M₀ * N₀) ^ 8 := Nat.pow_le_pow_left h2j_N₀ 8
        have hmul : #A₁ ^ 25 * N₀ ^ 8 ≤ (1492992000 * M₀ ^ 24) * N₀ ^ 8 := by
          calc #A₁ ^ 25 * N₀ ^ 8
              = #A₁ ^ 3 * (#A₁ ^ 2) ^ 8 * (#A₁ ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by ring
            _ ≤ (1000 * #B ^ 3 * 2 ^ (4 * j)) * (#A₁ ^ 2) ^ 8 * (#A₁ ^ 3 * N₀ ^ 4) *
                  (#A₁ ^ 3 * N₀ ^ 4) := by gcongr
            _ ≤ (1000 * (8 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) * 2 ^ (8 * j)) * (#A₁ ^ 2) ^ 8 *
                  (#A₁ ^ 3 * N₀ ^ 4) * (#A₁ ^ 3 * N₀ ^ 4) := by gcongr
            _ = 8000 * (2 ^ j * #A₁ ^ 2) ^ 8 *
                  (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ₁ • B)) * (#A₁ ^ 3 * N₀ ^ 4 * #(B + ξ₂ • B)) := by
                rw [mul_pow, ← pow_mul, mul_comm 8 j]; ring
            _ ≤ 8000 * (2 * M₀ * N₀) ^ 8 * (27 * M₀ ^ 8) * (27 * M₀ ^ 8) := by gcongr
            _ = (1492992000 * M₀ ^ 24) * N₀ ^ 8 := by ring
        rw [← hA₁_card]
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      by_cases hadd_closed : ∀ ξ₁ ∈ Q, ∀ ξ₂ ∈ Q, ξ₁ + ξ₂ ∈ Q
      · by_cases hmul_closed : ∀ ξ₁ ∈ Q, ∀ ξ₂ ∈ Q, ξ₁ * ξ₂ ∈ Q
        · let K : Subfield F :=
            { carrier := (Q : Set F)
              zero_mem' := zero_mem_ratioSet hB2
              one_mem' := one_mem_ratioSet hB2
              add_mem' := fun hx hy => hadd_closed _ hx _ hy
              neg_mem' := fun hx => neg_mem_ratioSet hx
              mul_mem' := fun hx hy => hmul_closed _ hx _ hy
              inv_mem' := fun {x} hx => by
                by_cases hx0 : x = 0
                · rw [hx0, inv_zero]; exact zero_mem_ratioSet hB2
                · exact inv_mem_ratioSet hx hx0 }
          have hK_ncard : (K : Set F).ncard = #Q := Set.ncard_coe_finset Q
          rcases katz_shen_ratioSet_energy_branch hBA hB2 hA₁_0 hM_cond hA₁M₀ hN₀ h11 with hL | hR
          · left
            rw [← hA₁_card]
            calc #A₁ ^ 25 = #A₁ ^ 14 * #A₁ ^ 11 := by ring
              _ ≤ (864000 * M₀ ^ 13) * M₀ ^ 11 := Nat.mul_le_mul hL (Nat.pow_le_pow_left hA₁M₀ 11)
              _ = 864000 * M₀ ^ 24 := by ring
              _ ≤ 1492992000 * M₀ ^ 24 := Nat.mul_le_mul_right _ (by decide)
          · right
            obtain ⟨c₀, hc₀B, d₀, hd₀B, hcd₀⟩ := Finset.one_lt_card.1 (by omega : 1 < #B)
            let B₀ : Finset F := a₀ • B
            have hB₀_card : #B₀ = #B := card_smul_eq_of_ne_zero ha₀_ne B
            have hB₀_sub : B₀ ⊆ A₀ := fun z hz => by
              obtain ⟨x, hxB, rfl⟩ := Finset.mem_smul_finset.1 hz
              obtain ⟨a, haA, rfl⟩ := Finset.mem_smul_finset.1 (hBA hxB)
              simpa [← mul_assoc, mul_inv_cancel₀ ha₀_ne] using haA
            have hu_ne : a₀ * (c₀ - d₀) ≠ 0 := mul_ne_zero ha₀_ne (sub_ne_zero.2 hcd₀)
            have h7 : #A₀ ^ 7 ≤ 16000 * M₀ ^ 4 * #B₀ ^ 3 := by
              have hN₀_le : N₀ ≤ #A₁ := by
                obtain ⟨x, hxB⟩ := hBne
                exact (hN₀ x hxB).trans (Finset.card_le_card Finset.inter_subset_right)
              have hmul : #A₁ ^ 7 * #A₁ ^ 4 ≤ (16000 * M₀ ^ 4 * #B ^ 3) * #A₁ ^ 4 := by
                calc #A₁ ^ 7 * #A₁ ^ 4 = #A₁ ^ 11 := by ring
                  _ ≤ 16000 * M₀ ^ 4 * #B ^ 3 * N₀ ^ 4 := h11
                  _ ≤ 16000 * M₀ ^ 4 * #B ^ 3 * #A₁ ^ 4 := by gcongr
              rw [← hA₁_card, hB₀_card]
              exact Nat.le_of_mul_le_mul_right hmul
                (by rw [hA₁_card]; exact pow_pos hA₀ne.card_pos 4)
            refine ⟨K, B₀, a₀ * (c₀ - d₀), a₀ * d₀, Q.finite_toSet, hu_ne, hB₀_sub, ?_, ?_, h7⟩
            · intro z hz
              obtain ⟨x, hxB, rfl⟩ := Finset.mem_smul_finset.1 hz
              refine ⟨(x - d₀) / (c₀ - d₀),
                mem_ratioSet.2 ⟨x, hxB, d₀, hd₀B, c₀, hc₀B, d₀, hd₀B, hcd₀, rfl⟩, ?_⟩
              have hcd0 : c₀ - d₀ ≠ 0 := sub_ne_zero.2 hcd₀
              have hmul : (c₀ - d₀) * ((x - d₀) / (c₀ - d₀)) = x - d₀ :=
                mul_div_cancel₀ (x - d₀) hcd0
              calc a₀ * x = a₀ * ((x - d₀) + d₀) := by ring
                _ = a₀ * ((c₀ - d₀) * ((x - d₀) / (c₀ - d₀)) + d₀) := by rw [hmul]
                _ = a₀ * (c₀ - d₀) * ((x - d₀) / (c₀ - d₀)) + a₀ * d₀ := by ring
            · rw [hK_ncard, ← hA₁_card]; exact hR
        · left
          push Not at hmul_closed
          obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hprod_out⟩ := hmul_closed
          have hξ₁0 : ξ₁ ≠ 0 := fun h => by
            rw [h, zero_mul] at hprod_out; exact hprod_out (zero_mem_ratioSet hB2)
          have htri := ruzsa_triangle_add B (-(ξ₁⁻¹ • B)) (ξ₂ • B)
          have hinj : #B ^ 2 ≤ #(-(ξ₁⁻¹ • B) + ξ₂ • B) := by
            rw [sq, ← Finset.card_product]
            refine Finset.card_le_card_of_injOn
              (fun q : F × F => -(ξ₁⁻¹ * q.fst) + ξ₂ * q.snd) ?_ ?_
            · intro q hq
              exact Finset.add_mem_add
                (Finset.neg_mem_neg
                  (Finset.mem_smul_finset.2 ⟨q.fst, (Finset.mem_product.1 hq).left, rfl⟩))
                (Finset.mem_smul_finset.2 ⟨q.snd, (Finset.mem_product.1 hq).right, rfl⟩)
            · intro q₁ hq₁ q₂ hq₂ heq
              dsimp only at heq
              have hy : q₁.snd = q₂.snd := by
                by_contra hne
                apply hprod_out
                refine mem_ratioSet.2 ⟨q₁.fst, (Finset.mem_product.1 hq₁).left,
                  q₂.fst, (Finset.mem_product.1 hq₂).left,
                  q₁.snd, (Finset.mem_product.1 hq₁).right,
                  q₂.snd, (Finset.mem_product.1 hq₂).right, hne, ?_⟩
                rw [div_eq_iff (sub_ne_zero.2 hne)]
                have hmul := congrArg (ξ₁ * ·) heq
                have hinv : ξ₁ * ξ₁⁻¹ = 1 := mul_inv_cancel₀ hξ₁0
                linear_combination -(q₁.fst - q₂.fst) * hinv - hmul
              have hx : q₁.fst = q₂.fst := by
                rw [hy] at heq
                have h1 : -(ξ₁⁻¹ * q₁.fst) = -(ξ₁⁻¹ * q₂.fst) := add_right_cancel heq
                exact mul_left_cancel₀ (inv_ne_zero hξ₁0) (neg_injective h1)
              exact Prod.ext hx hy
          have hterm1 : #(B + -(ξ₁⁻¹ • B)) = #(B + (-ξ₁) • B) := by
            rw [← card_smul_eq_of_ne_zero (neg_ne_zero.2 hξ₁0) (B + -(ξ₁⁻¹ • B))]
            congr 1
            ext z
            simp only [Finset.mem_smul_finset, Finset.mem_add, Finset.mem_neg, smul_eq_mul]
            have hinv : ξ₁ * ξ₁⁻¹ = 1 := mul_inv_cancel₀ hξ₁0
            constructor
            · rintro ⟨w, ⟨x, hx, y', ⟨y₁, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              refine ⟨y, hy, (-ξ₁) * x, ⟨x, hx, rfl⟩, ?_⟩
              calc y + (-ξ₁) * x = (ξ₁ * ξ₁⁻¹) * y + (-ξ₁) * x := by rw [hinv, one_mul]
                _ = (-ξ₁) * (x + -(ξ₁⁻¹ * y)) := by ring
            · rintro ⟨y, hy, x', ⟨x, hx, rfl⟩, rfl⟩
              refine ⟨x + -(ξ₁⁻¹ * y),
                ⟨x, hx, -(ξ₁⁻¹ * y), ⟨ξ₁⁻¹ * y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, ?_⟩
              calc (-ξ₁) * (x + -(ξ₁⁻¹ * y)) = (ξ₁ * ξ₁⁻¹) * y + (-ξ₁) * x := by ring
                _ = y + (-ξ₁) * x := by rw [hinv, one_mul]
          have hterm2 : #(B - ξ₂ • B) = #(B + (-ξ₂) • B) := by
            congr 1
            ext z
            simp only [Finset.mem_sub, Finset.mem_add, Finset.mem_smul_finset, smul_eq_mul]
            constructor
            · rintro ⟨x, hx, y', ⟨y, hy, rfl⟩, rfl⟩
              exact ⟨x, hx, (-ξ₂) * y, ⟨y, hy, rfl⟩, by ring⟩
            · rintro ⟨x, hx, y', ⟨y, hy, rfl⟩, rfl⟩
              exact ⟨x, hx, ξ₂ * y, ⟨y, hy, rfl⟩, by ring⟩
          have hB3 : #B ^ 3 ≤ 8 * #(B + (-ξ₁) • B) * #(B + (-ξ₂) • B) := by
            rw [hterm1, hterm2] at htri
            calc #B ^ 3 = #B * #B ^ 2 := by ring
              _ ≤ #B * #(-(ξ₁⁻¹ • B) + ξ₂ • B) := Nat.mul_le_mul_left #B hinj
              _ ≤ #(B + (-ξ₁) • B) * #(B + (-ξ₂) • B) := htri
              _ ≤ 8 * #(B + (-ξ₁) • B) * #(B + (-ξ₂) • B) := by
                  rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
          exact hfinish_B3 (-ξ₁) (-ξ₂) (neg_mem_ratioSet hξ₁) (neg_mem_ratioSet hξ₂) hB3
      · left
        push Not at hadd_closed
        obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hsum_out⟩ := hadd_closed
        obtain ⟨B', hB'B, hB'card, hB'bd⟩ :=
          petridis_katz_shen_subset_add B (ξ₁ • B) (ξ₂ • B) (r := 1) (s := 2)
        have hinj : #B' ^ 2 ≤ #(B' + ξ₁ • B + ξ₂ • B) := by
          rw [sq, ← Finset.card_product]
          refine Finset.card_le_card_of_injOn
            (fun q : F × F => q.fst + (ξ₁ + ξ₂) * q.snd) ?_ ?_
          · intro q hq
            have hq1 := (Finset.mem_product.1 hq).left
            have hq2 := (Finset.mem_product.1 hq).right
            dsimp only
            have hrew : q.fst + (ξ₁ + ξ₂) * q.snd = q.fst + ξ₁ * q.snd + ξ₂ * q.snd := by ring
            rw [hrew]
            exact Finset.add_mem_add
              (Finset.add_mem_add hq1 (Finset.mem_smul_finset.2 ⟨q.snd, hB'B hq2, rfl⟩))
              (Finset.mem_smul_finset.2 ⟨q.snd, hB'B hq2, rfl⟩)
          · intro q₁ hq₁ q₂ hq₂ heq
            dsimp only at heq
            have hy : q₁.snd = q₂.snd := by
              by_contra hne
              apply hsum_out
              refine mem_ratioSet.2 ⟨q₁.fst, hB'B (Finset.mem_product.1 hq₁).left,
                q₂.fst, hB'B (Finset.mem_product.1 hq₂).left,
                q₂.snd, hB'B (Finset.mem_product.1 hq₂).right,
                q₁.snd, hB'B (Finset.mem_product.1 hq₁).right, Ne.symm hne, ?_⟩
              rw [div_eq_iff (sub_ne_zero.2 (Ne.symm hne))]
              linear_combination heq
            have hx : q₁.fst = q₂.fst := by rw [hy] at heq; linear_combination heq
            exact Prod.ext hx hy
        rw [one_mul] at hB'bd
        have hB3 : #B ^ 3 ≤ 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B) := by
          calc #B ^ 3 = #B ^ 2 * #B := by ring
            _ ≤ (2 * #B') ^ 2 * #B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
            _ = 4 * (#B' ^ 2 * #B) := by ring
            _ ≤ 4 * (#(B' + ξ₁ • B + ξ₂ • B) * #B) := by gcongr
            _ = 4 * (#B * #(B' + ξ₁ • B + ξ₂ • B)) := by ring
            _ ≤ 4 * (2 * #(B + ξ₁ • B) * #(B + ξ₂ • B)) := Nat.mul_le_mul_left 4 hB'bd
            _ = 8 * #(B + ξ₁ • B) * #(B + ξ₂ • B) := by ring
        exact hfinish_B3 ξ₁ ξ₂ hξ₁ hξ₂ hB3
  by_cases hsmall : #A ≤ 36
  · left
    calc #A ^ 25 = #A * #A ^ 24 := by ring
      _ ≤ 36 * M ^ 24 := Nat.mul_le_mul hsmall (Nat.pow_le_pow_left hAM 24)
      _ ≤ 3000000000 * M ^ 24 := Nat.mul_le_mul_right _ (by decide)
  · let A₀ : Finset F := A.erase 0
    have hsub : A₀ ⊆ A := Finset.erase_subset 0 A
    have hM₀ : max (#(A₀ + A₀)) (#(A₀ * A₀)) ≤ M :=
      max_le ((Finset.card_le_card (Finset.add_subset_add hsub hsub)).trans (le_max_left _ _))
        ((Finset.card_le_card (Finset.mul_subset_mul hsub hsub)).trans (le_max_right _ _))
    have hA₀_ge : #A - 1 ≤ #A₀ := by
      dsimp only [A₀]
      by_cases h0 : (0 : F) ∈ A
      · rw [Finset.card_erase_of_mem h0]
      · rw [Finset.erase_eq_of_notMem h0]; omega
    have hA₀ne : A₀.Nonempty := Finset.card_pos.1 (by omega)
    have h3637 : 36 * #A ≤ 37 * #A₀ := by omega
    rcases hne0_core A₀ (Finset.notMem_erase 0 A) hA₀ne with
      hL | ⟨K, B₀, u, v, hKfin, hu0, hB₀A₀, hline, hK, h7⟩
    · left
      have hconst : 37 ^ 25 * 1492992000 ≤ 3000000000 * 36 ^ 25 := by decide
      have hmul : #A ^ 25 * 36 ^ 25 ≤ (3000000000 * M ^ 24) * 36 ^ 25 := by
        calc #A ^ 25 * 36 ^ 25 = (36 * #A) ^ 25 := by ring
          _ ≤ (37 * #A₀) ^ 25 := Nat.pow_le_pow_left h3637 25
          _ = 37 ^ 25 * #A₀ ^ 25 := by ring
          _ ≤ 37 ^ 25 * (1492992000 * M ^ 24) :=
              Nat.mul_le_mul_left _ (hL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 24)))
          _ = (37 ^ 25 * 1492992000) * M ^ 24 := by ring
          _ ≤ (3000000000 * 36 ^ 25) * M ^ 24 := Nat.mul_le_mul_right _ hconst
          _ = (3000000000 * M ^ 24) * 36 ^ 25 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by decide)
    · right
      refine ⟨K, B₀, u, v, hKfin, hu0, hB₀A₀.trans hsub, hline, ?_, ?_⟩
      · have hconst : 37 ^ 11 * 864000 ≤ 1500000 * 36 ^ 11 := by decide
        have hmul : ((K : Set F).ncard * #A ^ 11) * 36 ^ 11 ≤ (1500000 * M ^ 12) * 36 ^ 11 := by
          calc ((K : Set F).ncard * #A ^ 11) * 36 ^ 11
              = (K : Set F).ncard * (36 * #A) ^ 11 := by ring
            _ ≤ (K : Set F).ncard * (37 * #A₀) ^ 11 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3637 11)
            _ = 37 ^ 11 * ((K : Set F).ncard * #A₀ ^ 11) := by ring
            _ ≤ 37 ^ 11 * (864000 * M ^ 12) :=
                Nat.mul_le_mul_left _
                  (hK.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 12)))
            _ = (37 ^ 11 * 864000) * M ^ 12 := by ring
            _ ≤ (1500000 * 36 ^ 11) * M ^ 12 := Nat.mul_le_mul_right _ hconst
            _ = (1500000 * M ^ 12) * 36 ^ 11 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by decide)
      · have hconst : 37 ^ 7 * 16000 ≤ 20000 * 36 ^ 7 := by decide
        have hmul : #A ^ 7 * 36 ^ 7 ≤ (20000 * M ^ 4 * #B₀ ^ 3) * 36 ^ 7 := by
          calc #A ^ 7 * 36 ^ 7 = (36 * #A) ^ 7 := by ring
            _ ≤ (37 * #A₀) ^ 7 := Nat.pow_le_pow_left h3637 7
            _ = 37 ^ 7 * #A₀ ^ 7 := by ring
            _ ≤ 37 ^ 7 * (16000 * M ^ 4 * #B₀ ^ 3) :=
                Nat.mul_le_mul_left _ (h7.trans (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₀ 4))))
            _ = (37 ^ 7 * 16000) * M ^ 4 * #B₀ ^ 3 := by ring
            _ ≤ (20000 * 36 ^ 7) * M ^ 4 * #B₀ ^ 3 := by gcongr
            _ = (20000 * M ^ 4 * #B₀ ^ 3) * 36 ^ 7 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by decide)

end Cslib.Combinatorics.Additive
