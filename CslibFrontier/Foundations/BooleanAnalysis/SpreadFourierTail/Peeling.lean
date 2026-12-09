/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.SpreadFourierTail.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Level `(ℓ, p)`-Peeling for `q`-Biased Support-Spread Fourier Tails

Proves the unconditional `k`-jump support-spread `2m`-th moment bounds for `fourierTail F q k`
under any `(2 * m * w)`-wise independent `Ber(q)` distribution `D` across the entire interval
`q ∈ (0, 1)`, via a unified 2-parameter variable-level `(ℓ, p)`-peeling operator `peelOp`:

* At each step, tracking the set `L` of singly-hit (lone) coordinates and the set `P` of
  multiply-hit (paired) coordinates partitions every clause subset `S ⊆ supp(c_i)` by its
  intersection profile `(h, rr, a) = (#(S ∩ L), #(S ∩ P), #(S \ (L ∪ P)))`.
* `card_clause_fiber_le` and `clauseStepBound` bound each profile fiber by
  `C(w - h - rr, a)` times the indicator `H ∪ R ⊆ supp(c_i)`, after which `F.spread (H ∪ R)`
  yields `r⁻¹ ^ (h + rr)` and closes the induction `peelSum_le_peelOp`.
* `multinom_peelSum_bound` expands `𝔼_D[(fourierTail F q k)^(2m)]` inductively using `TWiseBer`
  and `biasedXiMoment_bounds`, discharging all four regimes unconditionally:
  1. Non-monotone `q ∈ (0, 1/2]`: `peelOp w k ((1 - q) / q / r) ((1 - q) / q / r) (2 * m) 0 0`
     (`expect_fourierTail_pow_le_of_le_half`).
  2. Non-monotone `q ∈ (1/2, 1)`: `peelOp w k (q / (1 - q) / r) (q / (1 - q) / r) (2 * m) 0 0`
     via bitwise-negation duality (`expect_fourierTail_pow_le_of_gt_half`).
  3. Monotone `q ∈ (1/2, 1)`: variable-exact `u_q^{|U|}` sharpening
     `peelOp w k ((1 - q) / q / r) (1 / r) (2 * m) 0 0`
     (`expect_fourierTail_pow_le_monotone_gt_half`), where each variable pays `u_q / r` only once
     upon transitioning from lone to repeated (`h`) and `1 / r` on subsequent hits (`rr`).
  4. Anti-monotone `q ∈ (0, 1/2)`: dual variable-exact `(q / (1 - q))^{|U|}` sharpening
     `peelOp w k (q / (1 - q) / r) (1 / r) (2 * m) 0 0`
     (`expect_fourierTail_pow_le_antimonotone_lt_half`).
* `peelOpN` and `peelOpN_div_eq_peelOp` provide a pure-`ℕ` denominator-cleared evaluator for exact
  kernel-checked rational evaluations of `peelOp`.

## Main definitions

* `Cslib.BitString.peelSum`, `Cslib.BitString.peelSum3`, `Cslib.BitString.peelOp`: variable-level
  clause-tuple peeling sum and 2-parameter `(ℓ, p)`-peeling recurrence.
* `Cslib.BitString.sumRangeN`, `Cslib.BitString.sumIccN`, `Cslib.BitString.peelOpN`: pure-`ℕ`
  computable denominator-cleared peeling evaluator.

## Main results

* `Cslib.BitString.card_clause_fiber_le`, `Cslib.BitString.clauseStepBound`: single-clause
  intersection-profile counting inequality.
* `Cslib.BitString.peelSum_le_peelOp`: inductive spread domination of `peelSum` by `peelOp`.
* `Cslib.BitString.multinom_peelSum_bound`: inductive multinomial expansion under `TWiseBer`.
* `Cslib.BitString.expect_fourierTail_pow_le_of_le_half`,
  `Cslib.BitString.expect_fourierTail_pow_le_of_gt_half`,
  `Cslib.BitString.expect_fourierTail_pow_le_monotone_gt_half`,
  `Cslib.BitString.expect_fourierTail_pow_le_antimonotone_lt_half`: unconditional biased `k`-jump
  support-spread moment bounds across all `q ∈ (0, 1)`.
* `Cslib.BitString.peelOpN_div_eq_peelOp`: exact bridge from `peelOpN` to `peelOp`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

noncomputable section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {M w : ℕ} {r : ℝ}

/-- Exact variable-level `(L, P)`-tracked clause-tuple peeling sum. -/
@[expose] def peelSum (F : SpreadFamily ι M w r) (k : ℕ) (a0 b0 : ℝ) :
    ℕ → Finset ι → Finset ι → ℝ
  | 0, L, _ => if L = ∅ then 1 else 0
  | t + 1, L, P =>
      ∑ i, |(F.clauses i).coeff| * ∑ S ∈ (F.clauses i).supp.powerset.filter (k ≤ #·),
        a0 ^ #(S ∩ L) * b0 ^ #(S ∩ P) *
          peelSum F k a0 b0 t ((L \ S) ∪ (S \ (L ∪ P))) (P ∪ S ∩ L)

/-- One-step `(h, rr, a)` peeling summation over valid intersection profiles. -/
@[expose] def peelSum3 (w k ℓ p : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ h ∈ range (min ℓ w + 1),
    ∑ rr ∈ range (min p (w - h) + 1),
      ∑ a ∈ Icc (k - (h + rr)) (w - h - rr), f h rr a

/-- Unified 2-parameter `(ℓ, p)`-peeling operator `C_t(α, β)`. -/
@[expose] def peelOp (w k : ℕ) (α β : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, ℓ, _ => if ℓ = 0 then 1 else 0
  | t + 1, ℓ, p =>
      peelSum3 w k ℓ p fun h rr a =>
        (ℓ.choose h : ℝ) * (p.choose rr : ℝ) * ((w - h - rr).choose a : ℝ) *
          α ^ h * β ^ rr * peelOp w k α β t (ℓ - h + a) (p + h)

/-- Nonnegativity of `peelOp` for nonnegative step weights `α, β`. -/
theorem peelOp_nonneg {w k : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ t ℓ p, 0 ≤ peelOp w k α β t ℓ p
  | 0, _, _ => by unfold peelOp; split_ifs <;> positivity
  | t + 1, _, _ => by
      unfold peelOp peelSum3
      refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
      exact mul_nonneg (by positivity) (peelOp_nonneg hα hβ t _ _)

/-! ### Single-clause intersection-profile counting -/

/-- Fiber cardinality bound for subsets `S ⊆ A` with fixed `H = S ∩ L`, `R = S ∩ P`, and
`a = #(S \ (L ∪ P))`. -/
theorem card_clause_fiber_le {w : ℕ} {A L P H R : Finset ι} (hLP : Disjoint L P) (hAw : #A ≤ w)
    (hHL : H ⊆ L) (hRP : R ⊆ P) (a : ℕ) :
    #((A.powerset.filter fun S => S ∩ L = H ∧ S ∩ P = R ∧ #(S \ (L ∪ P)) = a)) ≤
      if H ∪ R ⊆ A then (w - #H - #R).choose a else 0 := by
  set F := A.powerset.filter fun S => S ∩ L = H ∧ S ∩ P = R ∧ #(S \ (L ∪ P)) = a
  by_cases hsub : H ∪ R ⊆ A
  · rw [ite_eq_left hsub]
    have hmap : ∀ S ∈ F, S \ (L ∪ P) ∈ (A \ (L ∪ P)).powersetCard a := fun S hS => by
      rcases mem_filter.1 hS with ⟨hSA, _, _, ha⟩
      exact mem_powersetCard.2 ⟨sdiff_subset_sdiff (mem_powerset.1 hSA) Subset.rfl, ha⟩
    have hinj : Set.InjOn (fun S => S \ (L ∪ P)) (F : Set (Finset ι)) := by
      intro S1 hS1 S2 hS2 heq
      dsimp only at heq
      rcases mem_filter.1 hS1 with ⟨_, h1L, h1P, _⟩
      rcases mem_filter.1 hS2 with ⟨_, h2L, h2P, _⟩
      ext v
      by_cases hv : v ∈ L ∪ P
      · rcases mem_union.1 hv with hvL | hvP
        · rw [← mem_inter_of_mem_right (S := S1) hvL, ← mem_inter_of_mem_right (S := S2) hvL,
            h1L, h2L]
        · rw [← mem_inter_of_mem_right (S := S1) hvP, ← mem_inter_of_mem_right (S := S2) hvP,
            h1P, h2P]
      · rw [← mem_sdiff_of_notMem (S := S1) hv, ← mem_sdiff_of_notMem (S := S2) hv, heq]
    have hcard_le : #F ≤ #((A \ (L ∪ P)).powersetCard a) := card_le_card_of_injOn _ hmap hinj
    rw [card_powersetCard] at hcard_le
    refine hcard_le.trans (Nat.choose_le_choose a ?_)
    have hHR_sub : H ∪ R ⊆ A ∩ (L ∪ P) := subset_inter hsub (union_subset_union hHL hRP)
    have hHR_card : #(H ∪ R) = #H + #R := card_union_of_disjoint (hLP.mono hHL hRP)
    have hle1 : #H + #R ≤ #(A ∩ (L ∪ P)) := hHR_card ▸ card_le_card hHR_sub
    have hsum := card_sdiff_add_card_inter A (L ∪ P)
    omega
  · rw [ite_eq_right hsub, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro S hSA ⟨hSL, hSP, _⟩
    exact hsub (union_subset (hSL ▸ inter_subset_left.trans (mem_powerset.1 hSA))
      (hSP ▸ inter_subset_left.trans (mem_powerset.1 hSA)))
where
  mem_inter_of_mem_right {S X : Finset ι} {v : ι} (hv : v ∈ X) : v ∈ S ∩ X ↔ v ∈ S := by
    simp only [mem_inter, hv, and_true]
  mem_sdiff_of_notMem {S X : Finset ι} {v : ι} (hv : v ∉ X) : v ∈ S \ X ↔ v ∈ S := by
    simp only [mem_sdiff, hv, not_false_eq_true, and_true]

/-- The triple-profile index set matches `peelSum3`. -/
private theorem sum_profileBox_eq_peelSum3 (w k ℓ p : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ q ∈ (range (min ℓ w + 1)).biUnion (fun h =>
      (range (min p (w - h) + 1)).biUnion fun rr =>
        (Icc (k - (h + rr)) (w - h - rr)).image fun a => (h, rr, a)), f q.1 q.2.1 q.2.2 =
      peelSum3 w k ℓ p f := by
  unfold peelSum3
  rw [sum_biUnion]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_biUnion]
    · refine sum_congr rfl fun rr _ => ?_
      rw [sum_image]
      intro a1 _ a2 _ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_image.1 hx1 with ⟨_, _, rfl⟩
      rcases mem_image.1 hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro h1 _ h2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_biUnion.1 hx1 with ⟨_, _, hx1'⟩
    rcases mem_image.1 hx1' with ⟨_, _, rfl⟩
    rcases mem_biUnion.1 hx2 with ⟨_, _, hx2'⟩
    rcases mem_image.1 hx2' with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Cardinality of a fixed `(h, rr, a)` intersection-profile fiber in
`A.powerset.filter (k ≤ #·)`. -/
private theorem card_profile_fiber_le {w k : ℕ} {A L P : Finset ι} (hLP : Disjoint L P)
    (hAw : #A ≤ w) (h rr a : ℕ) :
    (#((A.powerset.filter (k ≤ #·)).filter
        fun S => (#(S ∩ L), #(S ∩ P), #(S \ (L ∪ P))) = (h, rr, a)) : ℝ) ≤
      ∑ H ∈ L.powersetCard h, ∑ R ∈ P.powersetCard rr,
        if H ∪ R ⊆ A then ((w - h - rr).choose a : ℝ) else 0 := by
  set F0 := (A.powerset.filter (k ≤ #·)).filter
    fun S => (#(S ∩ L), #(S ∩ P), #(S \ (L ∪ P))) = (h, rr, a)
  let pairMap : Finset ι → Finset ι × Finset ι := fun S => (S ∩ L, S ∩ P)
  have hpm : ∀ S ∈ F0, pairMap S ∈ L.powersetCard h ×ˢ P.powersetCard rr := fun S hS => by
    have hp := (mem_filter.1 hS).2
    simp only [Prod.mk.injEq] at hp
    exact mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_right, hp.1⟩,
      mem_powersetCard.2 ⟨inter_subset_right, hp.2.1⟩⟩
  have hcard_split : (#F0 : ℝ) = ∑ q ∈ L.powersetCard h ×ˢ P.powersetCard rr,
      (#(F0.filter fun S => pairMap S = q) : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise hpm)
  rw [hcard_split, sum_product]
  refine sum_le_sum fun H hH => sum_le_sum fun R hR => ?_
  have hH' := mem_powersetCard.1 hH
  have hR' := mem_powersetCard.1 hR
  have hsubF : F0.filter (fun S => pairMap S = (H, R)) ⊆
      A.powerset.filter (fun S => S ∩ L = H ∧ S ∩ P = R ∧ #(S \ (L ∪ P)) = a) := fun S hS => by
    rcases mem_filter.1 hS with ⟨hSF0, hpair⟩
    rcases mem_filter.1 hSF0 with ⟨hSdom, hidx⟩
    rcases mem_filter.1 hSdom with ⟨hSA, _⟩
    simp only [pairMap, Prod.mk.injEq] at hpair hidx
    exact mem_filter.2 ⟨hSA, hpair.1, hpair.2, hidx.2.2⟩
  have hle := (card_le_card hsubF).trans (card_clause_fiber_le hLP hAw hH'.1 hR'.1 a)
  rw [hH'.2, hR'.2] at hle
  split_ifs with hHRA
  · rw [ite_eq_left hHRA] at hle; exact_mod_cast hle
  · rw [ite_eq_right hHRA] at hle; exact_mod_cast hle

/-- Single-clause `(h, rr, a)` intersection-profile counting inequality for width `≤ w`. -/
theorem clauseStepBound {w k : ℕ} (A L P : Finset ι) (g : ℕ → ℕ → ℕ → ℝ) (hLP : Disjoint L P)
    (hAw : #A ≤ w) (hg : ∀ h rr a, 0 ≤ g h rr a) :
    ∑ S ∈ A.powerset.filter (k ≤ #·), g #(S ∩ L) #(S ∩ P) #(S \ (L ∪ P)) ≤
      peelSum3 w k #L #P fun h rr a =>
        (∑ H ∈ L.powersetCard h, ∑ R ∈ P.powersetCard rr,
          if H ∪ R ⊆ A then ((w - h - rr).choose a : ℝ) else 0) * g h rr a := by
  set dom := A.powerset.filter (k ≤ #·)
  let idx : Finset ι → ℕ × ℕ × ℕ := fun S => (#(S ∩ L), #(S ∩ P), #(S \ (L ∪ P)))
  let B : Finset (ℕ × ℕ × ℕ) :=
    (range (min #L w + 1)).biUnion fun h =>
      (range (min #P (w - h) + 1)).biUnion fun rr =>
        (Icc (k - (h + rr)) (w - h - rr)).image fun a => (h, rr, a)
  have hmaps : ∀ S ∈ dom, idx S ∈ B := fun S hS => by
    rcases mem_filter.1 hS with ⟨hSA, hkS⟩
    have hSw : #S ≤ w := (card_le_card (mem_powerset.1 hSA)).trans hAw
    have h1 : #(S ∩ L) ≤ #L := card_le_card inter_subset_right
    have h2 : #(S ∩ P) ≤ #P := card_le_card inter_subset_right
    have hcardU : #(S ∩ (L ∪ P)) = #(S ∩ L) + #(S ∩ P) := by
      rw [inter_union_distrib_left,
        card_union_of_disjoint (hLP.mono inter_subset_right inter_subset_right)]
    have htot : #(S \ (L ∪ P)) + #(S ∩ (L ∪ P)) = #S := card_sdiff_add_card_inter S (L ∪ P)
    exact mem_biUnion.2 ⟨#(S ∩ L), mem_range.2 (by omega),
      mem_biUnion.2 ⟨#(S ∩ P), mem_range.2 (by omega),
        mem_image.2 ⟨#(S \ (L ∪ P)), mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩⟩⟩
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_profileBox_eq_peelSum3]
  refine sum_le_sum fun p _ => ?_
  rcases p with ⟨h, rr, a⟩
  have hEq : ∑ S ∈ dom.filter (fun S => idx S = (h, rr, a)),
      g #(S ∩ L) #(S ∩ P) #(S \ (L ∪ P)) =
      (#(dom.filter fun S => idx S = (h, rr, a)) : ℝ) * g h rr a := by
    rw [sum_congr rfl fun S hS => by
      have hp := (mem_filter.1 hS).2
      simp only [idx, Prod.mk.injEq] at hp
      rw [hp.1, hp.2.1, hp.2.2], sum_const, nsmul_eq_mul]
  rw [hEq]
  exact mul_le_mul_of_nonneg_right (card_profile_fiber_le hLP hAw h rr a) (hg h rr a)

/-! ### Variable-level peeling domination -/

/-- Variable-level `(L, P)`-peeling induction bounded by the 2-parameter operator `peelOp`. -/
theorem peelSum_le_peelOp (F : SpreadFamily ι M w r) (k : ℕ) {a0 b0 : ℝ}
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) :
    ∀ t (L P : Finset ι), Disjoint L P →
      peelSum F k a0 b0 t L P ≤ peelOp w k (a0 / r) (b0 / r) t #L #P
  | 0, L, _, _ => by unfold peelSum peelOp; simp only [card_eq_zero]; exact le_rfl
  | t + 1, L, P, hLP => by
    unfold peelSum peelOp
    have hα : 0 ≤ a0 / r := div_nonneg ha0 F.r_pos.le
    have hβ : 0 ≤ b0 / r := div_nonneg hb0 F.r_pos.le
    let g : ℕ → ℕ → ℕ → ℝ := fun h rr a =>
      a0 ^ h * b0 ^ rr * peelOp w k (a0 / r) (b0 / r) t (#L - h + a) (#P + h)
    have hg : ∀ h rr a, 0 ≤ g h rr a := fun _ _ _ =>
      mul_nonneg (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)) (peelOp_nonneg hα hβ t _ _)
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left ((peelSum_le_peelOp F k ha0 hb0 t ((L \ S) ∪ (S \ (L ∪ P)))
        (P ∪ S ∩ L) (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hLP.mono_left sdiff_subset,
          disjoint_sdiff_self_left.mono_right inter_subset_left⟩,
          disjoint_sdiff_self_left.mono_right (union_subset subset_union_right
            (inter_subset_right.trans subset_union_left))⟩)).trans_eq (by
        rw [card_union_of_disjoint (disjoint_sdiff_self_right.mono sdiff_subset
          (sdiff_subset_sdiff Subset.rfl subset_union_left)), card_sdiff_eq_card_sub_inter,
          inter_comm L S, card_union_of_disjoint (hLP.symm.mono_right inter_subset_right)]))
      (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _))).trans
      (clauseStepBound (F.clauses i).supp L P g hLP (F.width_le i) hg)) (abs_nonneg _)).trans ?_
    simp only [peelSum3, mul_sum, sum_mul]
    rw [sum_comm]; refine sum_le_sum fun h _ => ?_
    rw [sum_comm]; refine sum_le_sum fun rr _ => ?_
    rw [sum_comm]; refine sum_le_sum fun a _ => ?_
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => ∑ _ ∈ P.powersetCard rr, r⁻¹ ^ (h + rr) *
      (((w - h - rr).choose a : ℝ) * g h rr a)) fun H hH => ?_).trans_eq (by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul, g, div_eq_mul_inv, mul_pow]; ring)
    rw [sum_comm]; refine sum_le_sum fun R hR => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    exact mul_le_mul_of_nonneg_right ((by
      rw [card_union_of_disjoint (hLP.mono (mem_powersetCard.1 hH).1 (mem_powersetCard.1 hR).1),
        (mem_powersetCard.1 hH).2, (mem_powersetCard.1 hR).2] : #(H ∪ R) = h + rr) ▸
      F.spread (H ∪ R)) (mul_nonneg (Nat.cast_nonneg _) (hg h rr a))
where
  card_sdiff_eq_card_sub_inter (L S : Finset ι) : #(L \ S) = #L - #(L ∩ S) := by
    have h := card_sdiff_add_card_inter L S; omega

/-! ### Multinomial expansion under `t`-wise independent `Ber(q)` distributions -/

private theorem finset_prod_le_prod_nonneg {α : Type*}
    (s : Finset α) (f g : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, le_rfl]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

/-- Single-step algebraic expansion pulling one copy of `fourierTail` outside the expectation. -/
private theorem expect_prod_mul_fourierTail_succ_eq [Fintype ι] {k t : ℕ} {q : ℝ}
    (F : SpreadFamily ι M w r) (D : PMF (ι → Bool)) (U : Finset ι) (μ : ι → ℕ)
    (hU : ∀ v, v ∈ U ↔ 1 ≤ μ v) :
    ∑ x, (D x).toReal * (∏ v ∈ U, biasedXi q (x v) ^ μ v) * fourierTail F q k x ^ (t + 1) =
      ∑ i, (F.clauses i).coeff * ∑ S ∈ (F.clauses i).supp.powerset.filter (k ≤ #·),
        (-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg) *
          ∑ x, (D x).toReal *
            (∏ v ∈ U ∪ S, biasedXi q (x v) ^ (μ v + if v ∈ S then 1 else 0)) *
            fourierTail F q k x ^ t := by
  have hprod : ∀ (S : Finset ι) (x : ι → Bool),
      (∏ v ∈ U, biasedXi q (x v) ^ μ v) * (∏ v ∈ S, biasedXi q (x v)) =
        ∏ v ∈ U ∪ S, biasedXi q (x v) ^ (μ v + if v ∈ S then 1 else 0) := fun S x => by
    have h1 : ∏ v ∈ U, biasedXi q (x v) ^ μ v = ∏ v ∈ U ∪ S, biasedXi q (x v) ^ μ v := by
      refine prod_subset (f := fun v => biasedXi q (x v) ^ μ v) subset_union_left fun v _ hvU => ?_
      have h0 : μ v = 0 := by
        by_contra hne; exact hvU ((hU v).2 (Nat.one_le_iff_ne_zero.2 hne))
      rw [h0, pow_zero]
    have h2 : ∏ v ∈ S, biasedXi q (x v) =
        ∏ v ∈ U ∪ S, biasedXi q (x v) ^ (if v ∈ S then 1 else 0) := by
      rw [← prod_filter_mul_prod_filter_not (U ∪ S) (· ∈ S)]
      have hf1 : (U ∪ S).filter (· ∈ S) = S := by
        ext v; simp only [mem_filter, mem_union, and_iff_right_iff_imp]; exact Or.inr
      rw [hf1]
      have hp1 : ∏ v ∈ S, biasedXi q (x v) ^ (if v ∈ S then 1 else 0) =
          ∏ v ∈ S, biasedXi q (x v) :=
        prod_congr rfl fun v hv => by rw [ite_eq_left hv, pow_one]
      have hp2 : ∏ v ∈ (U ∪ S).filter (· ∉ S),
          biasedXi q (x v) ^ (if v ∈ S then 1 else 0) = 1 :=
        prod_eq_one fun v hv => by rw [ite_eq_right (mem_filter.1 hv).2, pow_zero]
      rw [hp1, hp2, mul_one]
    rw [h1, h2, ← prod_mul_distrib]
    exact prod_congr rfl fun v _ => (pow_add _ _ _).symm
  have hterm : ∀ x,
      (D x).toReal * (∏ v ∈ U, biasedXi q (x v) ^ μ v) * fourierTail F q k x ^ (t + 1) =
        ∑ i, (F.clauses i).coeff * ∑ S ∈ (F.clauses i).supp.powerset.filter (k ≤ #·),
          (-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg) *
            ((D x).toReal * (∏ v ∈ U ∪ S, biasedXi q (x v) ^ (μ v + if v ∈ S then 1 else 0)) *
              fourierTail F q k x ^ t) := fun x => by
    rw [pow_succ', ← mul_assoc]; nth_rw 1 [fourierTail]; rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [← hprod S x]; ring
  simp_rw [hterm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]; congr 1
  rw [sum_comm]
  exact sum_congr rfl fun S _ => (mul_sum _ _ _).symm

/-- Updating the multiplicity product when adding `1` to each coordinate in `S`. -/
private theorem prod_mult_update {a0 b0 : ℝ} (U S : Finset ι) (μ : ι → ℕ)
    (hU : ∀ v, v ∈ U ↔ 1 ≤ μ v) :
    let μ' : ι → ℕ := fun v => μ v + if v ∈ S then 1 else 0
    (U ∪ S).filter (μ' · = 1) =
      (U.filter (μ · = 1) \ S) ∪ (S \ (U.filter (μ · = 1) ∪ U.filter (2 ≤ μ ·))) ∧
    (U ∪ S).filter (2 ≤ μ' ·) = U.filter (2 ≤ μ ·) ∪ S ∩ U.filter (μ · = 1) ∧
    ∏ v ∈ (U ∪ S).filter (2 ≤ μ' ·), a0 * b0 ^ (μ' v - 2) =
      (∏ v ∈ U.filter (2 ≤ μ ·), a0 * b0 ^ (μ v - 2)) *
        a0 ^ #(S ∩ U.filter (μ · = 1)) * b0 ^ #(S ∩ U.filter (2 ≤ μ ·)) := by
  intro μ'
  set L := U.filter (μ · = 1)
  set P := U.filter (2 ≤ μ ·)
  have hL' : (U ∪ S).filter (μ' · = 1) = (L \ S) ∪ (S \ (L ∪ P)) := by
    ext v; simp only [mem_filter, mem_union, mem_sdiff, L, P, μ', hU v]
    by_cases hvS : v ∈ S <;> by_cases h0 : μ v = 0 <;> by_cases h1 : μ v = 1 <;> simp_all; omega
  have hP' : (U ∪ S).filter (2 ≤ μ' ·) = P ∪ S ∩ L := by
    ext v; simp only [mem_filter, mem_union, mem_inter, L, P, μ', hU v]
    by_cases hvS : v ∈ S <;> by_cases h0 : μ v = 0 <;> by_cases h1 : μ v = 1 <;> simp_all; omega
  refine ⟨hL', hP', ?_⟩
  rw [hP']
  have hdisjPL : Disjoint P (S ∩ L) := Finset.disjoint_left.2 fun v hvP hvSL => by
    have h2 := (mem_filter.1 hvP).2
    have h1 := (mem_filter.1 (mem_inter.1 hvSL).2).2
    omega
  rw [prod_union hdisjPL]
  have hSL : ∏ v ∈ S ∩ L, a0 * b0 ^ (μ' v - 2) = a0 ^ #(S ∩ L) := by
    have hpt : ∀ v ∈ S ∩ L, a0 * b0 ^ (μ' v - 2) = a0 := fun v hv => by
      rcases mem_inter.1 hv with ⟨hvS, hvL⟩
      have h1 : μ v = 1 := (mem_filter.1 hvL).2
      simp only [μ', hvS, ↓reduceIte, h1, Nat.sub_self, pow_zero, mul_one]
    rw [prod_congr rfl hpt, prod_const]
  have hP : ∏ v ∈ P, a0 * b0 ^ (μ' v - 2) =
      (∏ v ∈ P, a0 * b0 ^ (μ v - 2)) * b0 ^ #(S ∩ P) := by
    have hstep : ∀ v ∈ P, a0 * b0 ^ (μ' v - 2) =
        (a0 * b0 ^ (μ v - 2)) * (if v ∈ S then b0 else 1) := fun v hv => by
      have h2 : 2 ≤ μ v := (mem_filter.1 hv).2
      by_cases hvS : v ∈ S
      · simp only [μ', hvS, ↓reduceIte]
        rw [show μ v + 1 - 2 = (μ v - 2) + 1 by omega, pow_succ]; ring
      · simp only [μ', hvS, ↓reduceIte, add_zero, mul_one]
    rw [prod_congr rfl hstep, prod_mul_distrib]
    congr 1
    rw [← prod_filter_mul_prod_filter_not P (· ∈ S)]
    have hf : P.filter (· ∈ S) = S ∩ P := by
      ext v; simp only [mem_filter, mem_inter, and_comm]
    have hp1 : ∏ v ∈ P.filter (· ∈ S), (if v ∈ S then b0 else 1) = b0 ^ #(S ∩ P) := by
      rw [hf, prod_congr rfl fun v hv => ite_eq_left (mem_inter.1 hv).1, prod_const]
    have hp2 : ∏ v ∈ P.filter (· ∉ S), (if v ∈ S then b0 else 1) = 1 :=
      prod_eq_one fun v hv => ite_eq_right (mem_filter.1 hv).2
    rw [hp1, hp2, mul_one]
  rw [hSL, hP]; ring

/-- General inductive multinomial expansion + `t`-wise independent factorization into `peelSum`. -/
theorem abs_expect_prod_mul_fourierTail_pow_le [Fintype ι] {k B : ℕ} {q a0 b0 : ℝ}
    (F : SpreadFamily ι M w r) (hq0 : 0 < q) (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0)
    (hmom : ∀ j ≥ 2, |biasedXiMoment q j| ≤ a0 * b0 ^ (j - 2))
    (hneg : ∀ i S, |(-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg)| ≤ 1)
    (D : PMF (ι → Bool)) (hD : TWiseBer q B D) :
    ∀ t (U : Finset ι) (μ : ι → ℕ),
      (∀ v, v ∈ U ↔ 1 ≤ μ v) → #U + t * w ≤ B →
      |∑ x, (D x).toReal * (∏ v ∈ U, biasedXi q (x v) ^ μ v) * fourierTail F q k x ^ t| ≤
        (∏ v ∈ U.filter (2 ≤ μ ·), a0 * b0 ^ (μ v - 2)) *
          peelSum F k a0 b0 t (U.filter (μ · = 1)) (U.filter (2 ≤ μ ·))
  | 0, U, μ, hU, hB => by
    simp only [pow_zero, mul_one, peelSum]
    rw [hD U μ (by omega), Finset.abs_prod]
    by_cases hL : U.filter (μ · = 1) = ∅
    · rw [ite_eq_left hL, mul_one]
      have hUP : U.filter (2 ≤ μ ·) = U := by
        ext v; simp only [mem_filter, and_iff_left_iff_imp]; intro hv
        have h1 : 1 ≤ μ v := (hU v).1 hv
        have hne1 : μ v ≠ 1 := fun h =>
          notMem_empty v (hL ▸ mem_filter.2 ⟨hv, h⟩)
        omega
      rw [hUP]
      refine finset_prod_le_prod_nonneg U _ _ (fun _ _ => abs_nonneg _) fun v hv => ?_
      have hvP : v ∈ U.filter (2 ≤ μ ·) := hUP.symm ▸ hv
      exact hmom (μ v) (mem_filter.1 hvP).2
    · rw [ite_eq_right hL, mul_zero]
      obtain ⟨v0, hv0⟩ := ne_empty_iff_nonempty.1 hL
      rcases mem_filter.1 hv0 with ⟨hv0U, hμ1⟩
      rw [prod_eq_zero hv0U (by rw [hμ1, biasedXiMoment_one hq0.ne', abs_zero])]
  | t + 1, U, μ, hU, hB => by
    rw [expect_prod_mul_fourierTail_succ_eq F D U μ hU]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [peelSum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, mul_left_comm, mul_sum]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun S hS => ?_)) (abs_nonneg _)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (hneg i S) (abs_nonneg _)).trans ?_
    rw [one_mul]
    let μ' : ι → ℕ := fun v => μ v + if v ∈ S then 1 else 0
    have hU' : ∀ v, v ∈ U ∪ S ↔ 1 ≤ μ' v := fun v => by
      simp only [mem_union, μ', hU v]; by_cases hvS : v ∈ S <;> simp [hvS]
    have hB' : #(U ∪ S) + t * w ≤ B := by
      have hSw : #S ≤ w := (card_le_card (mem_powerset.1 (mem_filter.1 hS).1)).trans (F.width_le i)
      have hcu : #(U ∪ S) ≤ #U + #S := card_union_le U S
      nlinarith
    have hih := abs_expect_prod_mul_fourierTail_pow_le (k := k) F hq0 ha0 hb0 hmom hneg D hD
      t (U ∪ S) μ' hU' hB'
    rcases prod_mult_update (a0 := a0) (b0 := b0) U S μ hU with ⟨hL', hP', hprod_eq⟩
    rw [hprod_eq, hL', hP'] at hih
    exact hih.trans_eq (by ring)

/-- Multinomial expansion bound specializing `abs_expect_prod_mul_fourierTail_pow_le` to `U = ∅`. -/
theorem multinom_peelSum_bound [Fintype ι] {k m : ℕ} {q a0 b0 : ℝ}
    (F : SpreadFamily ι M w r) (hq0 : 0 < q) (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0)
    (hmom : ∀ j ≥ 2, |biasedXiMoment q j| ≤ a0 * b0 ^ (j - 2))
    (hneg : ∀ i S, |(-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg)| ≤ 1)
    (D : PMF (ι → Bool)) (hD : TWiseBer q (2 * m * w) D) :
    ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤ peelSum F k a0 b0 (2 * m) ∅ ∅ := by
  have h := abs_expect_prod_mul_fourierTail_pow_le (k := k) F hq0 ha0 hb0 hmom hneg D hD (2 * m) ∅
    (fun _ => 0) (fun _ => by simp only [notMem_empty, false_iff]; omega)
    (by simp only [card_empty, zero_add, le_rfl])
  simp only [prod_empty, mul_one, filter_empty, one_mul] at h
  exact (le_abs_self _).trans h

/-! ### Unconditional biased `k`-jump moment bounds across all `q ∈ (0, 1)` -/

/-- **Part (1a) — Non-monotone `q ∈ (0, 1/2]`:** unconditional `(2 * m * w)`-wise independent
`k`-jump support-spread moment bound `peelOp w k ((1 - q) / q / r) ((1 - q) / q / r) (2 * m) 0 0`.
-/
theorem expect_fourierTail_pow_le_of_le_half [Fintype ι] {k m : ℕ} {q : ℝ}
    (F : SpreadFamily ι M w r) (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2)
    (D : PMF (ι → Bool)) (hD : TWiseBer q (2 * m * w) D) :
    ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
      peelOp w k ((1 - q) / q / r) ((1 - q) / q / r) (2 * m) 0 0 := by
  have hu0 : 0 ≤ (1 - q) / q := div_nonneg (by linarith) hq0.le
  have hneg : ∀ i S, |(-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg)| ≤ 1 := fun _ _ => by
    have h1 : 0 ≤ q / (1 - q) := div_nonneg hq0.le (by linarith)
    rw [abs_pow, abs_neg, abs_of_nonneg h1]
    exact pow_le_one₀ h1 ((div_le_one (by linarith)).2 (by linarith))
  have hmult := multinom_peelSum_bound (k := k) F hq0 hu0 hu0
    ((biasedXiMoment_bounds hq0 (by linarith)).1 hqhalf) hneg D hD
  have hpeel := card_empty (α := ι) ▸ peelSum_le_peelOp F k hu0 hu0 (2 * m) ∅ ∅
    (disjoint_empty_left ∅)
  exact hmult.trans hpeel

/-- Bitwise-negation reindexing of the `2m`-th moment of `fourierTail`. -/
private theorem expect_fourierTail_pow_eq_flip [Fintype ι] {k m : ℕ} {q : ℝ}
    (F : SpreadFamily ι M w r) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (D : PMF (ι → Bool)) :
    ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) =
      ∑ x, (flipPMF D x).toReal * fourierTail F.flip (1 - q) k x ^ (2 * m) := by
  rw [sum_flipPMF_mul]
  exact sum_congr rfl fun x _ => by rw [fourierTail_flip F hq0 hq1]

/-- **Part (1b) — Non-monotone `q ∈ (1/2, 1)`:** dual `(2 * m * w)`-wise independent bound
`peelOp w k (q / (1 - q) / r) (q / (1 - q) / r) (2 * m) 0 0` via bitwise-negation duality. -/
theorem expect_fourierTail_pow_le_of_gt_half [Fintype ι] {k m : ℕ} {q : ℝ}
    (F : SpreadFamily ι M w r) (hqhalf : 1 / 2 < q) (hq1 : q < 1)
    (D : PMF (ι → Bool)) (hD : TWiseBer q (2 * m * w) D) :
    ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
      peelOp w k (q / (1 - q) / r) (q / (1 - q) / r) (2 * m) 0 0 := by
  have hq0 : 0 < q := by linarith
  rw [expect_fourierTail_pow_eq_flip F hq0.ne' hq1.ne D]
  have h := expect_fourierTail_pow_le_of_le_half (k := k) (m := m) F.flip (by linarith)
    (by linarith) (flipPMF D) (tWiseBer_flipPMF hq0.ne' hq1.ne hD)
  simpa only [sub_sub_cancel] using h

/-- **Part (1c) — Monotone variable-exact `u_q^{|U|}` sharpening (`q ∈ (1/2, 1)`):** each variable
pays `u_q / r` once on lone→repeated (`h`) and `1 / r` on subsequent hits (`rr`). -/
theorem expect_fourierTail_pow_le_monotone_gt_half [Fintype ι] {k m : ℕ} {q : ℝ}
    (F : SpreadFamily ι M w r) (hqhalf : 1 / 2 < q) (hq1 : q < 1)
    (hmon : ∀ i, (F.clauses i).neg = ∅) (D : PMF (ι → Bool)) (hD : TWiseBer q (2 * m * w) D) :
    ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
      peelOp w k ((1 - q) / q / r) (1 / r) (2 * m) 0 0 := by
  have hq0 : 0 < q := by linarith
  have hu0 : 0 ≤ (1 - q) / q := div_nonneg (by linarith) hq0.le
  have hneg : ∀ i S, |(-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg)| ≤ 1 := fun i _ => by
    simp only [hmon i, inter_empty, card_empty, pow_zero, abs_one, le_rfl]
  have hmult := multinom_peelSum_bound (k := k) F hq0 hu0 zero_le_one
    ((biasedXiMoment_bounds hq0 hq1).2 hqhalf) hneg D hD
  have hpeel := card_empty (α := ι) ▸ peelSum_le_peelOp F k hu0 zero_le_one (2 * m) ∅ ∅
    (disjoint_empty_left ∅)
  exact hmult.trans hpeel

/-- **Part (1d) — Anti-monotone variable-exact `(q / (1 - q))^{|U|}` sharpening (`q ∈ (0, 1/2)`):**
dual to `expect_fourierTail_pow_le_monotone_gt_half` for arbitrary `TWiseBer q (2 * m * w) D`. -/
theorem expect_fourierTail_pow_le_antimonotone_lt_half [Fintype ι] {k m : ℕ} {q : ℝ}
    (F : SpreadFamily ι M w r) (hq0 : 0 < q) (hqhalf : q < 1 / 2)
    (hanti : ∀ i, (F.clauses i).pos = ∅) (D : PMF (ι → Bool)) (hD : TWiseBer q (2 * m * w) D) :
    ∑ x, (D x).toReal * fourierTail F q k x ^ (2 * m) ≤
      peelOp w k (q / (1 - q) / r) (1 / r) (2 * m) 0 0 := by
  have hq1 : q < 1 := by linarith
  rw [expect_fourierTail_pow_eq_flip F hq0.ne' hq1.ne D]
  have h := expect_fourierTail_pow_le_monotone_gt_half (k := k) (m := m) F.flip (by linarith)
    (by linarith) (fun i => hanti i) (flipPMF D) (tWiseBer_flipPMF hq0.ne' hq1.ne hD)
  simpa only [sub_sub_cancel] using h

/-! ### Pure-`ℕ` computable denominator-cleared peeling evaluator -/

/-- Computable `ℕ` range sum (reduces in the kernel via `decide`). -/
@[expose] def sumRangeN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumRangeN n f + f n

/-- Computable `ℕ` `Icc` sum (reduces in the kernel via `decide`). -/
@[expose] def sumIccN (a b : ℕ) (f : ℕ → ℕ) : ℕ :=
  if a ≤ b then sumRangeN (b + 1 - a) (fun i => f (a + i)) else 0

/-- Casting `sumRangeN` to `ℝ` equals `∑ i ∈ range n, (f i : ℝ)`. -/
theorem sumRangeN_cast (n : ℕ) (f : ℕ → ℕ) :
    (sumRangeN n f : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp only [sumRangeN, Nat.cast_zero, range_zero, sum_empty]
  | succ n ih => simp only [sumRangeN, Nat.cast_add, sum_range_succ, ih]

/-- Casting `sumIccN` to `ℝ` equals `∑ i ∈ Icc a b, (f i : ℝ)`. -/
theorem sumIccN_cast (a b : ℕ) (f : ℕ → ℕ) :
    (sumIccN a b f : ℝ) = ∑ i ∈ Icc a b, (f i : ℝ) := by
  unfold sumIccN
  by_cases h : a ≤ b
  · rw [ite_eq_left h, sumRangeN_cast]
    refine sum_nbij (fun i => a + i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
    · intro i1 _ i2 _ heq; dsimp only at heq; omega
    · intro j hj; simp only [mem_coe, mem_Icc] at hj
      exact ⟨j - a, mem_coe.2 (mem_range.2 (by omega)), by dsimp only; omega⟩
  · rw [ite_eq_right h, Icc_eq_empty h, sum_empty, Nat.cast_zero]

/-- Pure-`ℕ` denominator-cleared peeling operator:
`peelOp w k (A / D) (B / D) t ℓ p = (peelOpN w k A B D t ℓ p : ℝ) / D ^ (t * w)`. -/
@[expose] def peelOpN (w k A B D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, ℓ, _ => if ℓ = 0 then 1 else 0
  | t + 1, ℓ, p =>
      sumRangeN (min ℓ w + 1) fun h =>
        sumRangeN (min p (w - h) + 1) fun rr =>
          sumIccN (k - (h + rr)) (w - h - rr) fun a =>
            ℓ.choose h * p.choose rr * (w - h - rr).choose a *
              A ^ h * B ^ rr * D ^ (w - h - rr) * peelOpN w k A B D t (ℓ - h + a) (p + h)

/-- Exact bridge from pure-`ℕ` `peelOpN` to real-valued `peelOp`. -/
theorem peelOpN_div_eq_peelOp (w k A B D : ℕ) (hD : (D : ℝ) ≠ 0) :
    ∀ t ℓ p, (peelOpN w k A B D t ℓ p : ℝ) / (D : ℝ) ^ (t * w) =
      peelOp w k ((A : ℝ) / D) ((B : ℝ) / D) t ℓ p
  | 0, ℓ, _ => by
      unfold peelOpN peelOp
      split_ifs <;> simp only [Nat.zero_mul, pow_zero, div_one, Nat.cast_one, Nat.cast_zero]
  | t + 1, ℓ, p => by
      unfold peelOpN peelOp peelSum3
      rw [sumRangeN_cast, sum_div]
      refine sum_congr rfl fun h hh => ?_
      rw [sumRangeN_cast, sum_div]
      refine sum_congr rfl fun rr hrr => ?_
      rw [sumIccN_cast, sum_div]
      refine sum_congr rfl fun a _ => ?_
      have hh' : h ≤ w := by have := mem_range.1 hh; omega
      have hrr' : rr ≤ w - h := by have := mem_range.1 hrr; omega
      have hsum_le : h + rr + (w - h - rr) = w := by omega
      push_cast
      rw [← peelOpN_div_eq_peelOp w k A B D hD t (ℓ - h + a) (p + h)]
      have hpowD : (D : ℝ) ^ ((t + 1) * w) =
          (D : ℝ) ^ h * (D : ℝ) ^ rr * (D : ℝ) ^ (w - h - rr) * (D : ℝ) ^ (t * w) := by
        rw [← pow_add, ← pow_add, hsum_le, ← pow_add, Nat.succ_mul, add_comm]
      rw [hpowD, div_pow, div_pow]
      field_simp [hD]

end Cslib.BitString
