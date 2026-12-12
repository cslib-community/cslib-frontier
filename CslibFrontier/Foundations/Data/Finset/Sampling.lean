/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Expect.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Finding a good sample

Estimates for finding, by uniform sampling, a point of a finite type at which a function is
large, and for bounding the samples that land in a set often.

*Reverse averaging.* If `f ≤ 1` has average `μ`, then `f ≤ θ + (1 - θ) 𝟙[θ ≤ f]` pointwise, so
`μ ≤ θ + (1 - θ) dens {θ ≤ f}` (`Fintype.expect_le_add_mul_dens_filter`): `f` is at least `θ` on
a set of density at least `(μ - θ) / (1 - θ)` when `θ < 1`
(`Fintype.expect_sub_div_le_dens_filter`), and at least `μ - θ` when `0 ≤ θ`
(`Fintype.expect_sub_le_dens_filter`). This is the reverse of Markov's inequality
`Fintype.mul_dens_filter_le_expect`, for functions bounded above instead of below.

*Repeated trials.* `k` independent uniform samples all miss a set of density `p` with probability
`(1 - p) ^ k` (`Fintype.dens_filter_forall_apply_notMem`), so some sample lands in it with
probability `1 - (1 - p) ^ k` (`Fintype.dens_filter_exists_apply_mem`). This is at least `1 / 2`
once `k p ≥ 1` (`Fintype.half_le_dens_filter_exists_apply_mem`): by Bernoulli's inequality
`(1 + p) ^ k ≥ 1 + k p ≥ 2`, while `(1 - p) ^ k (1 + p) ^ k = (1 - p ^ 2) ^ k ≤ 1`
(`one_sub_pow_le_half`).

*Many trials in a set.* Among the tuples indexed by `ι` with entries in `G`, at most
`2 ^ card ι * #D ^ h * #G ^ (card ι - h)` have at least `h` entries in `D`
(`Fintype.card_filter_le_card_apply_mem_le`).

*Telling a point apart from a small set.* Let `val x g` be the value of a point `x` at a position
`g`, where two distinct points agree at at most half of the positions. A point outside a set `Y`
of `2 ^ k` points has the values of some member of `Y` on a tuple of `k + j` positions for at most a
`2 ^ -j` share of the tuples (`Fintype.two_pow_mul_card_confusedTuples_le`). With `k + 20`
positions per tuple, some `R > N` tuples tell every point outside `Y` apart from `Y` on all but a
tenth of the tuples, when there are at most `2 ^ N` points (`Fintype.exists_mostly_separating`).

## Main definitions

* `Fintype.confusedTuples`: the tuples of positions on which a point has the values of some member
  of a set.

## Main results

* `Fintype.expect_le_add_mul_dens_filter`, `Fintype.expect_sub_div_le_dens_filter`,
  `Fintype.expect_sub_le_dens_filter`: reverse averaging.
* `Fintype.dens_filter_forall_apply_notMem`, `Fintype.dens_filter_exists_apply_mem`,
  `Fintype.cast_dens_filter_exists_apply_mem`: the exact law of repeated trials.
* `Fintype.one_sub_pow_le_dens_filter_exists_apply_mem`,
  `Fintype.half_le_dens_filter_exists_apply_mem`: lower bounds for repeated trials.
* `one_sub_pow_le_half`: `k` trials of success probability `p ≥ 1 / k` all fail with probability
  at most `1 / 2`.
* `Fintype.card_filter_le_card_apply_mem_le`: few tuples have many entries in a small set.
* `Fintype.two_pow_mul_card_confusedTuples_le`, `Fintype.exists_mostly_separating`: tuples of
  positions that tell the points outside a small set apart from it.
-/

public section

open Finset
open scoped BigOperators

/-- If `p ≤ 1` and `k p ≥ 1`, then `(1 - p) ^ k ≤ 1 / 2`: `k` independent trials, each
succeeding with probability `p`, all fail with probability at most `1 / 2`. -/
theorem one_sub_pow_le_half {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {p : 𝕜} (hp₁ : p ≤ 1) {k : ℕ} (hk : 1 ≤ k * p) : (1 - p) ^ k ≤ 1 / 2 := by
  have hp₀ : 0 ≤ p := by
    by_contra! hp
    have : (k : 𝕜) * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hp.le
    linarith
  have hbern : 2 ≤ (1 + p) ^ k := by
    linarith [one_add_mul_le_pow (show (-2 : 𝕜) ≤ p by linarith) k]
  have hprod : (1 - p) ^ k * (1 + p) ^ k ≤ 1 :=
    mul_pow (1 - p) (1 + p) k ▸ pow_le_one₀ (by nlinarith) (by nlinarith)
  nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - p) k]

namespace Fintype

variable {ι α 𝕜 : Type*} [Fintype ι] [Fintype α]

/-! ### Reverse averaging -/

section ReverseAveraging

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Nonempty α] {f : α → 𝕜}

/-- **Reverse averaging.** A function bounded above by `1` averages to at most `θ` plus `1 - θ`
times the density of the set where it is at least `θ`. -/
theorem expect_le_add_mul_dens_filter (hf : ∀ a, f a ≤ 1) (θ : 𝕜)
    [DecidablePred fun a => θ ≤ f a] :
    𝔼 a, f a ≤ θ + (1 - θ) * (dens {a | θ ≤ f a} : 𝕜) := by
  have h (a : α) : f a ≤ θ + (1 - θ) * (if θ ≤ f a then 1 else 0) := by
    split_ifs with ha
    · linarith [hf a]
    · linarith [not_le.mp ha]
  calc 𝔼 a, f a ≤ 𝔼 a, (θ + (1 - θ) * (if θ ≤ f a then 1 else 0 : 𝕜)) :=
        expect_le_expect fun a _ => h a
    _ = _ := by rw [expect_add_distrib, expect_const, ← mul_expect, expect_boole]

/-- **Reverse averaging.** If `θ < 1`, a function bounded above by `1` with average `μ` is at
least `θ` on a set of density at least `(μ - θ) / (1 - θ)`. -/
theorem expect_sub_div_le_dens_filter (hf : ∀ a, f a ≤ 1) {θ : 𝕜}
    [DecidablePred fun a => θ ≤ f a] (hθ : θ < 1) :
    (𝔼 a, f a - θ) / (1 - θ) ≤ dens {a | θ ≤ f a} := by
  rw [div_le_iff₀ (sub_pos.mpr hθ)]
  linarith [expect_le_add_mul_dens_filter hf θ]

/-- **Reverse averaging.** If `0 ≤ θ`, a function bounded above by `1` with average `μ` is at least
`θ` on a set of density at least `μ - θ`. -/
theorem expect_sub_le_dens_filter (hf : ∀ a, f a ≤ 1) {θ : 𝕜} [DecidablePred fun a => θ ≤ f a]
    (hθ : 0 ≤ θ) : 𝔼 a, f a - θ ≤ dens {a | θ ≤ f a} := by
  have hd : (0 : 𝕜) ≤ dens {a | θ ≤ f a} := NNRat.cast_nonneg _
  nlinarith [expect_le_add_mul_dens_filter hf θ]

end ReverseAveraging

/-! ### Repeated trials -/

section RepeatedTrials

variable [DecidableEq ι]

/-- Independent uniform coordinates all belong to `t` with probability `dens t ^ card ι`. -/
theorem dens_piFinset_const (t : Finset α) :
    dens (piFinset fun _ : ι => t) = dens t ^ card ι := by
  rw [dens_piFinset, prod_const, card_univ]

private theorem dens_add_dens_compl {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (t : Finset β) : dens t + dens tᶜ = 1 := by
  rw [dens_eq_card_div_card, dens_eq_card_div_card, ← add_div, ← Nat.cast_add,
    card_add_card_compl, div_self (Nat.cast_ne_zero.mpr card_ne_zero)]

private theorem dens_compl {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (t : Finset β) : dens tᶜ = 1 - dens t :=
  eq_tsub_of_add_eq ((add_comm _ _).trans (dens_add_dens_compl t))

variable (s : Finset α)

/-- **Repeated trials.** `card ι` independent uniform samples all miss `s` with probability
`dens sᶜ ^ card ι`. -/
theorem dens_filter_forall_apply_notMem [DecidableEq α]
    [DecidablePred fun ω : ι → α => ∀ j, ω j ∉ s] :
    dens {ω : ι → α | ∀ j, ω j ∉ s} = dens sᶜ ^ card ι := by
  rw [← dens_piFinset_const]
  exact congrArg dens (Finset.ext fun _ => by simp [mem_piFinset])

private theorem filter_exists_apply_mem_eq [DecidableEq α]
    [DecidablePred fun ω : ι → α => ∃ j, ω j ∈ s] :
    ({ω : ι → α | ∃ j, ω j ∈ s} : Finset (ι → α)) = (piFinset fun _ => sᶜ)ᶜ := by
  ext ω
  simp [mem_piFinset]

variable [Nonempty α] [DecidablePred fun ω : ι → α => ∃ j, ω j ∈ s]

/-- **Repeated trials.** Some of `card ι` independent uniform samples lands in `s` with
probability `1 - (1 - dens s) ^ card ι`. -/
theorem dens_filter_exists_apply_mem :
    dens {ω : ι → α | ∃ j, ω j ∈ s} = 1 - (1 - dens s) ^ card ι := by
  classical
  rw [filter_exists_apply_mem_eq, dens_compl, dens_piFinset_const, dens_compl]

/-- **Repeated trials**, in a field: some of `card ι` independent uniform samples lands in `s`
with probability `1 - (1 - dens s) ^ card ι`. -/
theorem cast_dens_filter_exists_apply_mem [Field 𝕜] [CharZero 𝕜] :
    (dens {ω : ι → α | ∃ j, ω j ∈ s} : 𝕜) = 1 - (1 - (dens s : 𝕜)) ^ card ι := by
  rw [dens_filter_exists_apply_mem, NNRat.cast_sub (pow_le_one₀ zero_le tsub_le_self),
    NNRat.cast_one, NNRat.cast_pow, NNRat.cast_sub dens_le_one, NNRat.cast_one]

variable {s}

/-- **Repeated trials.** If a uniform sample lands in `s` with probability at least `q`, some of
`card ι` independent uniform samples lands in `s` with probability at least
`1 - (1 - q) ^ card ι`. -/
theorem one_sub_pow_le_dens_filter_exists_apply_mem [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {q : 𝕜} (hq : q ≤ dens s) :
    1 - (1 - q) ^ card ι ≤ dens {ω : ι → α | ∃ j, ω j ∈ s} := by
  rw [cast_dens_filter_exists_apply_mem]
  have h₀ : (0 : 𝕜) ≤ 1 - dens s := sub_nonneg.mpr (mod_cast dens_le_one)
  exact sub_le_sub_left (pow_le_pow_left₀ h₀ (sub_le_sub_left hq 1) _) 1

/-- **Repeated trials.** If a uniform sample lands in `s` with probability at least `q` and
`card ι * q ≥ 1`, some of `card ι` independent uniform samples lands in `s` with probability at
least `1 / 2`. -/
theorem half_le_dens_filter_exists_apply_mem [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {q : 𝕜} (hq : q ≤ dens s) (hι : 1 ≤ card ι * q) :
    1 / 2 ≤ (dens {ω : ι → α | ∃ j, ω j ∈ s} : 𝕜) := by
  have hq₁ : q ≤ 1 := hq.trans (mod_cast dens_le_one)
  linarith [one_sub_pow_le_half hq₁ hι,
    one_sub_pow_le_dens_filter_exists_apply_mem (ι := ι) hq]

end RepeatedTrials

/-! ### Many trials in a set -/

/-- Among the tuples of members of `G` indexed by `ι`, at most
`2 ^ card ι * #D ^ h * #G ^ (card ι - h)` have at least `h` entries in `D`: choose `h` positions
and fill them from `D`. -/
theorem card_filter_le_card_apply_mem_le [DecidableEq ι] {β : Type*} [DecidableEq β] (h : ℕ)
    (G D : Finset β) :
    #{t ∈ piFinset fun _ : ι => G | h ≤ #{i | t i ∈ D}} ≤
      2 ^ card ι * #D ^ h * #G ^ (card ι - h) := by
  calc #{t ∈ piFinset fun _ : ι => G | h ≤ #{i | t i ∈ D}}
      ≤ #((powersetCard h univ).biUnion fun J =>
          piFinset fun i : ι => if i ∈ J then D else G) := by
        refine Finset.card_le_card fun t ht => ?_
        obtain ⟨htT, hcard⟩ := mem_filter.mp ht
        obtain ⟨J, hJ, rfl⟩ := exists_subset_card_eq hcard
        refine mem_biUnion.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ J, rfl⟩,
          mem_piFinset.mpr fun i => ?_⟩
        split_ifs with hi
        · exact (mem_filter.mp (hJ hi)).2
        · exact mem_piFinset.mp htT i
    _ ≤ ∑ J ∈ powersetCard h univ, #(piFinset fun i : ι => if i ∈ J then D else G) :=
        card_biUnion_le
    _ = ∑ _J ∈ powersetCard h (univ : Finset ι), #D ^ h * #G ^ (card ι - h) := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [mem_powersetCard] at hJ
        rw [card_piFinset]
        simp only [apply_ite Finset.card, prod_ite, prod_const, filter_mem_eq_inter, univ_inter,
          hJ.2]
        rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset hJ.1, hJ.2,
          card_univ]
    _ ≤ 2 ^ card ι * #D ^ h * #G ^ (card ι - h) := by
        rw [Finset.sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ h)

/-! ### Telling a point apart from a small set -/

section Separating

variable {X G V : Type*} [Fintype G] [DecidableEq G] [DecidableEq V]

/-- The tuples of `t` positions at which `x` has the values of some member of `Y`, where `val x g`
is the value of `x` at the position `g`. -/
abbrev confusedTuples (val : X → G → V) (Y : Finset X) (t : ℕ) (x : X) : Finset (Fin t → G) :=
  Y.biUnion fun y => piFinset fun _ => {g | val x g = val y g}

variable {val : X → G → V}

/-- If two distinct points agree at at most half of the positions, a point outside a set `Y` of
at most `2 ^ k` points has the values of some member of `Y` at all positions of at most a `2 ^ -j`
share of the tuples of `k + j` positions. -/
theorem two_pow_mul_card_confusedTuples_le
    (hval : ∀ x y, x ≠ y → 2 * #{g | val x g = val y g} ≤ card G) {Y : Finset X} {k j : ℕ}
    (hY : #Y ≤ 2 ^ k) {x : X} (hx : x ∉ Y) :
    2 ^ j * #(confusedTuples val Y (k + j) x) ≤ card G ^ (k + j) := by
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ k) ?_ (Nat.two_pow_pos k)
  have hy : ∀ y ∈ Y, 2 ^ (k + j) * #(piFinset fun _ : Fin (k + j) =>
      ({g | val x g = val y g} : Finset G)) ≤ card G ^ (k + j) := fun y hy => by
    rw [card_piFinset_const, ← mul_pow]
    exact Nat.pow_le_pow_left (hval x y (ne_of_mem_of_not_mem hy hx).symm) _
  rw [← mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ _ hy).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ hY

/-- **Separating most tuples.** Suppose two distinct members of `X` agree at at most half of the
positions in `G`, and `X` has at most `2 ^ N` members. For a set `Y` of at most `2 ^ k` members and
`R > N`, there are `R` tuples of `k + 20` positions such that every point outside `Y` has the values
of some member of `Y` at all positions of at most a tenth of the tuples. The proof counts: for one
point, a random choice fails with probability at most `2 ^ R 2 ^ (-20 (R / 10 + 1))`, which is less
than `2 ^ -N`. -/
theorem exists_mostly_separating [Fintype X] [Nonempty G]
    (hval : ∀ x y, x ≠ y → 2 * #{g | val x g = val y g} ≤ card G) {Y : Finset X} {k N R : ℕ}
    (hY : #Y ≤ 2 ^ k) (hX : card X ≤ 2 ^ N) (hR : N < R) :
    ∃ A : Fin R → Fin (k + 20) → G,
      ∀ x ∉ Y, 10 * #{r | A r ∈ confusedTuples val Y (k + 20) x} ≤ R := by
  classical
  by_contra! h
  let T : Finset (Fin (k + 20) → G) := univ
  have hT : #T = card G ^ (k + 20) := by rw [card_univ, card_fun, card_fin]
  let bad (x : X) : Finset (Fin R → Fin (k + 20) → G) :=
    {A ∈ piFinset fun _ => T | R / 10 + 1 ≤ #{r | A r ∈ confusedTuples val Y (k + 20) x}}
  have hbad (x : X) (hx : x ∉ Y) : 2 ^ (20 * (R / 10 + 1)) * #(bad x) ≤ 2 ^ R * #T ^ R := by
    have hcount : #(bad x) ≤ 2 ^ R * #(confusedTuples val Y (k + 20) x) ^ (R / 10 + 1) *
        #T ^ (R - (R / 10 + 1)) := by
      simpa only [card_fin] using
        card_filter_le_card_apply_mem_le (ι := Fin R) (R / 10 + 1) T
          (confusedTuples val Y (k + 20) x)
    have hD : 2 ^ 20 * #(confusedTuples val Y (k + 20) x) ≤ #T :=
      (two_pow_mul_card_confusedTuples_le hval hY hx).trans_eq hT.symm
    calc 2 ^ (20 * (R / 10 + 1)) * #(bad x)
        ≤ 2 ^ (20 * (R / 10 + 1)) * _ := Nat.mul_le_mul_left _ hcount
      _ = 2 ^ R * (2 ^ 20 * #(confusedTuples val Y (k + 20) x)) ^ (R / 10 + 1) *
            #T ^ (R - (R / 10 + 1)) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ 2 ^ R * #T ^ (R / 10 + 1) * #T ^ (R - (R / 10 + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _))
      _ = 2 ^ R * #T ^ R := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hcover : (piFinset fun _ : Fin R => T) ⊆ ({x | x ∉ Y} : Finset X).biUnion bad := by
    intro A hA
    obtain ⟨x, hx, hA'⟩ := h A
    exact mem_biUnion.2 ⟨x, by simpa using hx, mem_filter.2 ⟨hA, by omega⟩⟩
  have htot : 2 ^ (20 * (R / 10 + 1)) * #T ^ R ≤ 2 ^ N * (2 ^ R * #T ^ R) := by
    rw [← card_piFinset_const T R]
    refine (Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)).trans ?_
    rw [mul_sum, card_piFinset_const]
    refine (sum_le_card_nsmul _ _ (2 ^ R * #T ^ R) fun x hx =>
      hbad x (by simpa using hx)).trans ?_
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans hX)
  rw [← mul_assoc, ← pow_add] at htot
  have hpos : 0 < #T := by rw [hT]; exact Nat.pow_pos card_pos
  have := Nat.le_of_mul_le_mul_right htot (Nat.pow_pos hpos)
  rw [Nat.pow_le_pow_iff_right one_lt_two] at this
  omega

end Separating

end Fintype
