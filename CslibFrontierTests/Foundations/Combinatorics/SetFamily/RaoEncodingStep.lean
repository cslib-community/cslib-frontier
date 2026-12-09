/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests: Zero-`Real` `C = 4` Rao Coding-Fragmentation Bound (`hit ≥ 4 / 5`)

Concrete small-`n` non-vacuity checks (`example` / `decide`), multi-round `w = 2` halving witness,
negative non-spread control, and sub-`1` regime instantiations of every public theorem in
`CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.RaoEncodingStep

open Finset Cslib.SetFamily

theorem isRatSpread_singletons (n : ℕ) :
    IsRatSpread (n : ℚ) (Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n))) := by
  set F : Finset (Finset (Fin n)) := Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n))
  have hFcard : F.card = n := by
    rw [card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]
  have hw : ∀ S ∈ F, S.card ≤ 1 := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := mem_image.mp hS
    simp only [card_singleton, le_refl]
  intro T
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hxT⟩
  · simp only [card_empty, pow_zero, one_mul, empty_subset, filter_true, le_refl]
  · by_cases h1 : T.card = 1
    · have hfilt : (F.filter (T ⊆ ·)).card ≤ 1 := by
        refine card_le_one.mpr fun S₁ h₁ S₂ h₂ => ?_
        obtain ⟨hS₁, hTS₁⟩ := mem_filter.mp h₁
        obtain ⟨hS₂, hTS₂⟩ := mem_filter.mp h₂
        have hc1 : S₁.card ≤ 1 := hw S₁ hS₁
        have hc2 : S₂.card ≤ 1 := hw S₂ hS₂
        exact (eq_of_subset_of_card_le hTS₁ (by omega)).symm.trans
          (eq_of_subset_of_card_le hTS₂ (by omega))
      rw [h1, pow_one, hFcard]
      have hnat : n * (F.filter (T ⊆ ·)).card ≤ n := by
        simpa only [mul_one] using Nat.mul_le_mul_left n hfilt
      exact_mod_cast hnat
    · have h0 : (F.filter (T ⊆ ·)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro S hSF hTS
        have := card_le_card hTS
        have := hw S hSF
        have : 0 < T.card := card_pos.mpr ⟨x, hxT⟩
        omega
      simp only [h0, Nat.cast_zero, mul_zero, Nat.cast_nonneg]

/-- Small-`n` `decide` & `norm_num` non-vacuity check (`n = 6`, `w = 1` singletons on `Fin 6`):
`F` is `6`-spread, both `1 - (6 / (6 + 4)) ^ 1 = 2 / 5` and `min 1 (4 * 1 * 6⁻¹) = 2 / 3` are
strictly below `1`, and `rao_ratBernProb_ge_of_isRatSpread` /
`rao_ratBernProb_ge_of_isRatFracSpread` certify `4 / 5 ≤ ratBernProb ... < 1` cleanly. -/
example :
    let F : Finset (Finset (Fin 6)) := Finset.univ.image fun i : Fin 6 => ({i} : Finset (Fin 6))
    IsRatSpread 6 F ∧
    (4 / 5 : ℚ) ≤ ratBernProb (2 / 5 : ℚ) (upperClosure F) ∧
    (4 / 5 : ℚ) ≤ ratBernProb (2 / 3 : ℚ) (upperClosure F) ∧
    ratBernProb (2 / 5 : ℚ) (upperClosure F) < 1 := by
  classical
  let F : Finset (Finset (Fin 6)) := Finset.univ.image fun i : Fin 6 => ({i} : Finset (Fin 6))
  have hne : F.Nonempty := by decide
  have hw : ∀ S ∈ F, S.card ≤ 1 := by decide
  have hsp : IsRatSpread 6 F := by simpa only [Nat.cast_ofNat] using isRatSpread_singletons 6
  have hhit1 := rao_ratBernProb_ge_of_isRatSpread hne hw (by norm_num : (0 : ℚ) < 6) hsp
  have hlog1 : Nat.log 2 1 = 0 := by decide
  have hp1 : 1 - (6 / (6 + 4) : ℚ) ^ (Nat.log 2 1 + 1) = 2 / 5 := by rw [hlog1]; norm_num
  rw [hp1] at hhit1
  have hfrac : IsRatFracSpread (6⁻¹ : ℚ) F :=
    isRatFracSpread_of_isRatSpread hne (by norm_num) hsp
  have hhit2 := rao_ratBernProb_ge_of_isRatFracSpread hw (by norm_num : (0 : ℚ) ≤ 6⁻¹) hfrac
  have hp2 : min (1 : ℚ) (4 * ((Nat.log 2 1 + 1 : ℕ) : ℚ) * (6⁻¹ : ℚ)) = 2 / 3 := by
    rw [hlog1]; norm_num
  rw [hp2] at hhit2
  have hlt1 : ratBernProb (2 / 5 : ℚ) (upperClosure F) < 1 := by
    have hdisj : Disjoint (upperClosure F) ({∅} : Finset (Finset (Fin 6))) := by
      refine disjoint_singleton_right.2 fun h => ?_
      obtain ⟨S, hSF, hSe⟩ := (mem_filter.mp h).right
      obtain ⟨i, _, rfl⟩ := mem_image.mp hSF
      exact (singleton_nonempty i).ne_empty (subset_empty.mp hSe)
    have hsum_le :
        ratBernProb (2 / 5 : ℚ) (upperClosure F) +
            ratBernProb (2 / 5 : ℚ) ({∅} : Finset (Finset (Fin 6))) ≤
          ratBernProb (2 / 5 : ℚ) (Finset.univ : Finset (Finset (Fin 6))) := by
      have hu : ratBernProb (2 / 5 : ℚ) (upperClosure F ∪ {∅}) =
          ratBernProb (2 / 5 : ℚ) (upperClosure F) +
            ratBernProb (2 / 5 : ℚ) ({∅} : Finset (Finset (Fin 6))) := by
        simp only [ratBernProb]
        exact sum_union hdisj
      rw [← hu]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun W _ _ => by positivity
    have h0pos : 0 < ratBernProb (2 / 5 : ℚ) ({∅} : Finset (Finset (Fin 6))) := by
      simp only [ratBernProb, sum_singleton, card_empty, pow_zero, one_mul, Fintype.card_fin,
        Nat.sub_zero]
      norm_num
    have huniv := ratBernProb_univ (X := Fin 6) (2 / 5)
    linarith
  exact ⟨hsp, hhit1, hhit2, hlt1⟩

/-- Nontrivial `w = 2` (`Nat.log 2 2 + 1 = 2` halving rounds) sub-`1` witness: 16 disjoint pairs
`{(i, false), (i, true)}` on `Fin 16 × Bool` form a `4`-spread `2`-uniform family, so
`rao_ratBernProb_ge_of_isRatSpread` gives `4 / 5 ≤ ratBernProb (3 / 4) (upperClosure F)`. -/
example :
    let F : Finset (Finset (Fin 16 × Bool)) :=
      Finset.univ.image fun i : Fin 16 => ({(i, false), (i, true)} : Finset (Fin 16 × Bool))
    IsRatSpread 4 F ∧
    (4 / 5 : ℚ) ≤ ratBernProb (3 / 4 : ℚ) (upperClosure F) := by
  let pairOf : Fin 16 → Finset (Fin 16 × Bool) := fun i => {(i, false), (i, true)}
  let F : Finset (Finset (Fin 16 × Bool)) := Finset.univ.image pairOf
  have hinj : Function.Injective pairOf := fun i j hij => by
    have hmem : (i, false) ∈ pairOf j := hij ▸ mem_insert_self _ _
    simp only [pairOf, mem_insert, mem_singleton, Prod.mk.injEq, reduceCtorEq, and_false, or_false,
      and_true] at hmem
    exact hmem
  have hFcard : F.card = 16 := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hne : F.Nonempty := ⟨pairOf 0, mem_image_of_mem _ (mem_univ 0)⟩
  have hw : ∀ S ∈ F, S.card ≤ 2 := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := mem_image.mp hS
    exact card_le_two
  have hsp : IsRatSpread 4 F := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | ⟨⟨i₀, b₀⟩, hxT⟩
    · simp only [card_empty, pow_zero, one_mul, empty_subset, filter_true, le_refl]
    · by_cases hle2 : T.card ≤ 2
      · have hfilt : (F.filter (T ⊆ ·)).card ≤ 1 := by
          refine card_le_one.mpr fun S₁ h₁ S₂ h₂ => ?_
          obtain ⟨i₁, _, rfl⟩ := mem_image.mp (mem_filter.mp h₁).1
          obtain ⟨i₂, _, rfl⟩ := mem_image.mp (mem_filter.mp h₂).1
          have h1 := (mem_filter.mp h₁).2 hxT
          have h2 := (mem_filter.mp h₂).2 hxT
          simp only [pairOf, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2
          have hi1 : i₀ = i₁ := by rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
          have hi2 : i₀ = i₂ := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
          rw [← hi1, ← hi2]
        have hpow : (4 : ℚ) ^ T.card ≤ 16 := by
          calc
            (4 : ℚ) ^ T.card ≤ (4 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hle2
            _ = 16 := by norm_num
        have hfiltQ : ((F.filter (T ⊆ ·)).card : ℚ) ≤ 1 := by exact_mod_cast hfilt
        rw [hFcard]
        push_cast
        exact (mul_le_mul_of_nonneg_left hfiltQ (by positivity)).trans (by rw [mul_one]; exact hpow)
      · have h0 : (F.filter (T ⊆ ·)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro S hSF hTS
          have := card_le_card hTS
          have := hw S hSF
          omega
        simp only [h0, Nat.cast_zero, mul_zero, Nat.cast_nonneg]
  have hhit := rao_ratBernProb_ge_of_isRatSpread hne hw (by norm_num : (0 : ℚ) < 4) hsp
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have hp : 1 - (4 / (4 + 4) : ℚ) ^ (Nat.log 2 2 + 1) = 3 / 4 := by rw [hlog2]; norm_num
  rw [hp] at hhit
  exact ⟨hsp, hhit⟩

/-- Small-`n` multi-round `rao_spread_miss_prob_le` witness (`n = 16`, `w = 1`, `t = 2`,
`α = 1 / 2`, `κ = 16`): miss probability is at most `(1 / 5) ^ 2 = 1 / 25`. -/
example :
    let F : Finset (Finset (Fin 16)) := Finset.univ.image fun i : Fin 16 => ({i} : Finset (Fin 16))
    1 - ratBernProb (1 / 2 : ℚ) (upperClosure F) ≤ (1 / 5 : ℚ) ^ 2 := by
  let F : Finset (Finset (Fin 16)) := Finset.univ.image fun i : Fin 16 => ({i} : Finset (Fin 16))
  have hne : F.Nonempty := ⟨{0}, mem_image_of_mem _ (mem_univ 0)⟩
  have hw : ∀ S ∈ F, S.card ≤ 1 := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := mem_image.mp hS
    simp only [card_singleton, le_refl]
  have hsp : IsRatSpread 16 F := by simpa only [Nat.cast_ofNat] using isRatSpread_singletons 16
  have hthresh : ((4 * 2 * (Nat.log 2 1 + 1) : ℕ) : ℚ) ≤ (1 / 2 : ℚ) * 16 := by
    have hlog1 : Nat.log 2 1 = 0 := by decide
    rw [hlog1]
    norm_num
  exact rao_spread_miss_prob_le hne hw (by norm_num) (by norm_num) hsp hthresh

/-- Negative non-spread control: the 3-star `{{0, 1}, {0, 2}, {0, 3}}` on `Fin 4` fails
`2`-spreadness (witnessed by `T = {0}`). -/
example :
    ¬ IsRatSpread 2 ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}} : Finset (Finset (Fin 4))) := by
  intro h
  have h0 := h {0}
  have hcard1 :
      (({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}} : Finset (Finset (Fin 4))).filter
        ({0} ⊆ ·)).card = 3 := by decide
  have hcard2 :
      ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}} : Finset (Finset (Fin 4))).card = 3 := by
    decide
  rw [card_singleton, pow_one, hcard1, hcard2] at h0
  norm_num at h0

/-- Concrete `rao_coverCost_le` and `rao_coverCost_le_min` instantiation on `{{0}, {1}}` over
`Fin 2` at `q = 1 / 4`, `c = 1 / 2`. -/
example :
    let H : Finset (Finset (Fin 2)) := {{0}, {1}}
    (1 / 2 : ℚ) ≤ (5 / 4 : ℚ) * ratBernProb (1 / 2 : ℚ) (upperClosure H) ∧
    (1 / 2 : ℚ) ≤ (5 / 4 : ℚ) * ratBernProb (1 : ℚ) (upperClosure H) := by
  let H : Finset (Finset (Fin 2)) := {{0}, {1}}
  have hw : ∀ S ∈ H, S.card ≤ 1 := by decide
  have hcov : ∀ G : Finset (Finset (Fin 2)), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (1 / 2 : ℚ) ≤ ∑ T ∈ G, (1 / 4 : ℚ) ^ T.card := by
    intro G hG
    obtain ⟨T₀, hT₀G, hT₀⟩ := hG {0} (by decide)
    obtain ⟨T₁, hT₁G, hT₁⟩ := hG {1} (by decide)
    by_cases hT0 : T₀ = ∅
    · subst hT0
      have h1 : (1 : ℚ) ≤ (1 / 4 : ℚ) ^ (∅ : Finset (Fin 2)).card := by
        simp only [card_empty, pow_zero, le_refl]
      have hle := single_le_sum (f := fun T : Finset (Fin 2) => (1 / 4 : ℚ) ^ T.card)
        (fun _ _ => by positivity) hT₀G
      linarith
    · by_cases hT1 : T₁ = ∅
      · subst hT1
        have h1 : (1 : ℚ) ≤ (1 / 4 : ℚ) ^ (∅ : Finset (Fin 2)).card := by
          simp only [card_empty, pow_zero, le_refl]
        have hle := single_le_sum (f := fun T : Finset (Fin 2) => (1 / 4 : ℚ) ^ T.card)
          (fun _ _ => by positivity) hT₁G
        linarith
      · have h0eq : T₀ = {0} := by
          rcases Finset.subset_singleton_iff.mp hT₀ with rfl | rfl
          · exact absurd rfl hT0
          · rfl
        have h1eq : T₁ = {1} := by
          rcases Finset.subset_singleton_iff.mp hT₁ with rfl | rfl
          · exact absurd rfl hT1
          · rfl
        have hne : T₀ ≠ T₁ := by rw [h0eq, h1eq]; decide
        have hpair : {T₀, T₁} ⊆ G := by
          intro T hT
          rcases mem_insert.mp hT with rfl | hT'
          · exact hT₀G
          · rw [mem_singleton.mp hT']; exact hT₁G
        have hsum : (1 / 4 : ℚ) ^ T₀.card + (1 / 4 : ℚ) ^ T₁.card ≤
            ∑ T ∈ G, (1 / 4 : ℚ) ^ T.card := by
          calc
            (1 / 4 : ℚ) ^ T₀.card + (1 / 4 : ℚ) ^ T₁.card
              = ∑ T ∈ ({T₀, T₁} : Finset (Finset (Fin 2))), (1 / 4 : ℚ) ^ T.card := by
                rw [sum_pair hne]
            _ ≤ ∑ T ∈ G, (1 / 4 : ℚ) ^ T.card :=
                sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ => by positivity
        rw [h0eq, h1eq, card_singleton, card_singleton] at hsum
        linarith
  have h1 := rao_coverCost_le hw (by norm_num : (0 : ℚ) ≤ 1 / 4) hcov
  have h2 := rao_coverCost_le_min hw (by norm_num : (0 : ℚ) ≤ 1 / 4) hcov
  have hlog1 : Nat.log 2 1 = 0 := by decide
  have hp1 : 1 - (1 / (1 + 4 * (1 / 4 : ℚ))) ^ (Nat.log 2 1 + 1) = 1 / 2 := by
    rw [hlog1]; norm_num
  have hp2 : min (1 : ℚ) (4 * ((Nat.log 2 1 + 1 : ℕ) : ℚ) * (1 / 4 : ℚ)) = 1 := by
    rw [hlog1]; norm_num
  rw [hp1] at h1
  rw [hp2] at h2
  exact ⟨h1, h2⟩

/-- Concrete inhomogeneous Bernoulli evaluation on `Fin 2` (`p 0 = 1 / 3`, `p 1 = 1 / 2`) for
`H = {{0}, {1}}`, alongside `ratInhomBernProb_univ` and `ratInhomBernProb_const`. -/
example :
    let p : Fin 2 → ℚ := fun i => if i = 0 then 1 / 3 else 1 / 2
    let H : Finset (Finset (Fin 2)) := {{0}, {1}}
    ratInhomBernProb p (upperClosure H) = 2 / 3 ∧
      ratInhomBernProb p Finset.univ = 1 ∧
      ratInhomBernProb (fun _ : Fin 2 => (1 / 2 : ℚ)) (upperClosure H) =
        ratBernProb (1 / 2) (upperClosure H) := by
  intro p H
  refine ⟨?_, ratInhomBernProb_univ _, ratInhomBernProb_const _ _⟩
  have hU : upperClosure H = ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have hc0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hc1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  have hc01 : (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ := by decide
  rw [ratInhomBernProb, hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hc0, hc1, hc01]
  simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.prod_empty, p]
  norm_num

/-- Concrete non-vacuous witnesses for `inhom_paleyZygmund_coverCost_le`,
`inhom_halving_coverCost_le`, and `inhom_halving_coverCost_le_min` on `H = {{0}, {1}}` on `Fin 2`
with non-constant weights `q 0 = 1 / 4`, `q 1 = 1 / 2` (minimum cover cost `3 / 4`). -/
example :
    let q : Fin 2 → ℚ := fun i => if i = 0 then 1 / 4 else 1 / 2
    let H : Finset (Finset (Fin 2)) := {{0}, {1}}
    (3 / 4 : ℚ) ≤ (1 + 1 / 2) ^ 1 * ratInhomBernProb (inhomOddsStep q (1 / 2)) (upperClosure H) ∧
      (3 / 4 : ℚ) ≤ (5 / 4) * ratInhomBernProb
        (fun x => 1 - (1 / (4 * q x + 1)) ^ (Nat.log 2 1 + 1)) (upperClosure H) ∧
      (3 / 4 : ℚ) ≤ (5 / 4) * ratInhomBernProb
        (fun x => min 1 (4 * ((Nat.log 2 1 + 1 : ℕ) : ℚ) * q x)) (upperClosure H) := by
  intro q H
  have hq : ∀ x : Fin 2, 0 ≤ q x := by
    intro x
    dsimp only [q]
    split_ifs <;> norm_num
  have hcov : ∀ G : Finset (Finset (Fin 2)), (∀ S ∈ H, ∃ T ∈ G, T ⊆ S) →
      (3 / 4 : ℚ) ≤ ∑ T ∈ G, ratProdWt q T := by
    intro G hG
    have h0' : ∀ T : Finset (Fin 2), 0 ≤ ratProdWt q T := fun T => by
      induction T using Finset.induction_on with
      | empty => simp [ratProdWt]
      | insert a s ha ih =>
        rw [ratProdWt, Finset.prod_insert ha]
        exact mul_nonneg (hq a) ih
    have h0 : ∀ T ∈ G, 0 ≤ ratProdWt q T := fun T _ => h0' T
    by_cases hem : (∅ : Finset (Fin 2)) ∈ G
    · have h1 : ratProdWt q ∅ ≤ ∑ T ∈ G, ratProdWt q T :=
        Finset.single_le_sum h0 hem
      have h1' : ratProdWt q ∅ = 1 := by simp [ratProdWt]
      linarith
    · obtain ⟨T₀, hT₀G, hT₀sub⟩ := hG {0} (by decide)
      obtain ⟨T₁, hT₁G, hT₁sub⟩ := hG {1} (by decide)
      have hT₀ : T₀ = {0} := by
        rcases Finset.subset_singleton_iff.mp hT₀sub with rfl | rfl
        · exact absurd hT₀G hem
        · rfl
      have hT₁ : T₁ = {1} := by
        rcases Finset.subset_singleton_iff.mp hT₁sub with rfl | rfl
        · exact absurd hT₁G hem
        · rfl
      have hsub : ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))) ⊆ G := by
        intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl
        · exact hT₀ ▸ hT₀G
        · exact hT₁ ▸ hT₁G
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun T hTG _ => h0 T hTG
      have hval : ∑ T ∈ ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))),
          ratProdWt q T = 3 / 4 := by
        rw [Finset.sum_pair (by decide)]
        simp only [ratProdWt, Finset.prod_singleton, q]
        norm_num
      linarith
  have hw : ∀ S ∈ H, S.card ≤ 1 := by decide
  exact ⟨inhom_paleyZygmund_coverCost_le hw hq (by norm_num) hcov,
    inhom_halving_coverCost_le hw hq hcov, inhom_halving_coverCost_le_min hw hq hcov⟩

end CslibFrontierTests.RaoEncodingStep
