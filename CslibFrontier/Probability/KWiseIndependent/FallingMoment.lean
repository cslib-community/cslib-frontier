/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.KWiseIndependent.Restriction
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Falling-Moment Tail Bounds and Low-Bit Masking for `k`-Wise Independent Hash Families

For an `r`-wise independent hash family `H : ι → X → Y`
(`Cslib.Probability.IsKWiseIndependentHash`) and hit predicates `P z : Y → Prop` over `z ∈ R`
with total expected hit count at most `μ`, the falling binomial moment
`𝔼 t, (#{z ∈ R | P z (H t z)}).choose r` satisfies
`(r! : ℝ) * 𝔼 t, (#{z ∈ R | P z (H t z)}).choose r ≤ μ ^ r` (`expect_choose_hit_le`). By Markov's
inequality on the integer event `r ≤ #{z ∈ R | P z (H t z)}`, this yields the elementary
symmetric-polynomial tail bound
`(r! : ℝ) * dens {t | r ≤ #{z ∈ R | P z (H t z)}} ≤ μ ^ r` (`dens_card_hit_ge_le`;
cf. [SchmidtSiegelSrinivasan1995]).

This module also provides `isKWiseIndependentHash_mask_le`, showing that masking a `Fin (2 ^ b)`-
valued `k`-wise independent hash family to its low `sOut ≤ b` bits via `&&& (2 ^ sOut - 1)`
preserves `k`-wise independence.

## Main results

* `Cslib.Probability.expect_choose_hit_le`: falling-moment binomial expectation bound
  `(r! : ℝ) * 𝔼 t, (#{z ∈ R | P z (H t z)}).choose r ≤ μ ^ r`.
* `Cslib.Probability.dens_card_hit_ge_le`: `r`-hit tail density bound
  `(r! : ℝ) * dens {t | r ≤ #{z ∈ R | P z (H t z)}} ≤ μ ^ r`.
* `Cslib.Probability.isKWiseIndependentHash_mask_le`: low-bit masking of a `Fin (2 ^ b)`-valued
  `k`-wise independent hash family to `sOut ≤ b` bits preserves `k`-wise independence.

## References

* [J. P. Schmidt, A. Siegel, and A. Srinivasan, *Chernoff–Hoeffding Bounds for Applications with
  Limited Independence*][SchmidtSiegelSrinivasan1995]
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

private theorem sum_powersetCard_succ_eq {X : Type*} [DecidableEq X] (R : Finset X) (p : X → ℝ)
    (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * (∑ T ∈ R.powersetCard (r + 1), ∏ z ∈ T, p z) =
      ∑ x ∈ R, ∑ T ∈ (R.powersetCard (r + 1)).filter (x ∈ ·), p x * ∏ z ∈ T.erase x, p z := by
  rw [Finset.mul_sum]
  calc ∑ T ∈ R.powersetCard (r + 1), ((r + 1 : ℕ) : ℝ) * ∏ z ∈ T, p z
      = ∑ T ∈ R.powersetCard (r + 1), ∑ x ∈ R,
          if x ∈ T then p x * ∏ z ∈ T.erase x, p z else 0 := by
        refine Finset.sum_congr rfl fun T hT => ?_
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          ← nsmul_eq_mul, ← hcard, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun x hx => (Finset.mul_prod_erase T p hx).symm
    _ = ∑ x ∈ R, ∑ T ∈ (R.powersetCard (r + 1)).filter (x ∈ ·),
          p x * ∏ z ∈ T.erase x, p z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm

private theorem sum_powersetCard_succ_prod_le {X : Type*} (R : Finset X) (p : X → ℝ)
    (hp : ∀ z ∈ R, 0 ≤ p z) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * (∑ T ∈ R.powersetCard (r + 1), ∏ z ∈ T, p z) ≤
      (∑ x ∈ R, p x) * (∑ T' ∈ R.powersetCard r, ∏ z ∈ T', p z) := by
  classical
  rw [sum_powersetCard_succ_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  have hbij : ∑ T ∈ (R.powersetCard (r + 1)).filter (x ∈ ·), p x * ∏ z ∈ T.erase x, p z =
      ∑ T' ∈ (R.powersetCard r).filter (x ∉ ·), p x * ∏ z ∈ T', p z :=
    Finset.sum_nbij' (·.erase x) (insert x)
      (fun T hT => by
        obtain ⟨hTR, hxT⟩ := Finset.mem_filter.mp hT
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hTR
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset x T).trans hsub, by
            rw [Finset.card_erase_of_mem hxT, hcard, Nat.add_sub_cancel]⟩,
          Finset.notMem_erase x T⟩)
      (fun T' hT' => by
        obtain ⟨hT'R, hxT'⟩ := Finset.mem_filter.mp hT'
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT'R
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hx hsub, by
            rw [Finset.card_insert_of_notMem hxT', hcard]⟩,
          Finset.mem_insert_self x T'⟩)
      (fun T hT => Finset.insert_erase (Finset.mem_filter.mp hT).2)
      (fun T' hT' => Finset.erase_insert (Finset.mem_filter.mp hT').2)
      (fun _ _ => rfl)
  rw [hbij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T' hT' _ =>
    mul_nonneg (hp x hx)
      (Finset.prod_nonneg fun z hz => hp z ((Finset.mem_powersetCard.mp hT').1 hz))

private theorem sum_powersetCard_prod_le {X : Type*} (R : Finset X) (p : X → ℝ)
    (hp : ∀ z ∈ R, 0 ≤ p z) :
    ∀ r : ℕ, (r.factorial : ℝ) * (∑ T ∈ R.powersetCard r, ∏ z ∈ T, p z) ≤ (∑ z ∈ R, p z) ^ r
  | 0 => by simp
  | r + 1 =>
    calc ((r + 1).factorial : ℝ) * (∑ T ∈ R.powersetCard (r + 1), ∏ z ∈ T, p z)
        = (r.factorial : ℝ) *
            (((r + 1 : ℕ) : ℝ) * (∑ T ∈ R.powersetCard (r + 1), ∏ z ∈ T, p z)) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ ≤ (r.factorial : ℝ) * ((∑ x ∈ R, p x) * (∑ T' ∈ R.powersetCard r, ∏ z ∈ T', p z)) :=
          mul_le_mul_of_nonneg_left (sum_powersetCard_succ_prod_le R p hp r) (Nat.cast_nonneg _)
      _ = (∑ x ∈ R, p x) * ((r.factorial : ℝ) * (∑ T' ∈ R.powersetCard r, ∏ z ∈ T', p z)) := by
          ring
      _ ≤ (∑ x ∈ R, p x) * (∑ x ∈ R, p x) ^ r :=
          mul_le_mul_of_nonneg_left (sum_powersetCard_prod_le R p hp r) (Finset.sum_nonneg hp)
      _ = (∑ x ∈ R, p x) ^ (r + 1) := (pow_succ' _ r).symm

/-- Falling-moment binomial expectation bound under `r`-wise independence:
`(r! : ℝ) * 𝔼 t, (#{z ∈ R | P z (H t z)}).choose r ≤ μ ^ r`. -/
theorem expect_choose_hit_le {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {r : ℕ} {H : ι → X → Y}
    (hh : IsKWiseIndependentHash r H) (R : Finset X) (P : X → Y → Prop) [DecidableRel P]
    {μ : ℝ} (hmean : ∑ z ∈ R, (𝔼 y, if P z y then (1 : ℝ) else 0) ≤ μ) :
    (r.factorial : ℝ) *
      (𝔼 t : ι, (((#{z ∈ R | P z (H t z)}).choose r : ℕ) : ℝ)) ≤ μ ^ r := by
  classical
  let p (z : X) : ℝ := 𝔼 y, if P z y then (1 : ℝ) else 0
  have hp0 : ∀ z ∈ R, 0 ≤ p z := fun z _ =>
    Finset.expect_nonneg fun y _ => by split_ifs <;> positivity
  have hpt (t : ι) : (((#{z ∈ R | P z (H t z)}).choose r : ℕ) : ℝ) =
      ∑ T ∈ R.powersetCard r, ∏ z ∈ T, (if P z (H t z) then (1 : ℝ) else 0) := by
    rw [← Finset.card_powersetCard]
    have hpow : ({z ∈ R | P z (H t z)}).powersetCard r =
        (R.powersetCard r).filter fun T => ∀ z ∈ T, P z (H t z) := by
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      exact ⟨fun ⟨hsub, hc⟩ => ⟨⟨fun z hz => (hsub hz).1, hc⟩, fun z hz => (hsub hz).2⟩,
        fun ⟨⟨hsub, hc⟩, hall⟩ => ⟨fun z hz => ⟨hsub hz, hall z hz⟩, hc⟩⟩
    rw [hpow, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_boole]
    split_ifs <;> simp
  simp_rw [hpt]
  rw [Finset.expect_sum_comm]
  have hexp : ∀ T ∈ R.powersetCard r,
      (𝔼 t : ι, ∏ z ∈ T, (if P z (H t z) then (1 : ℝ) else 0)) = ∏ z ∈ T, p z :=
    fun T hT => hh.expect_prod (Finset.mem_powersetCard.mp hT).2.le
      (fun z y => if P z y then (1 : ℝ) else 0)
  rw [Finset.sum_congr rfl hexp]
  exact (sum_powersetCard_prod_le R p hp0 r).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg hp0) hmean r)

/-- `r`-hit tail density bound under `r`-wise independence:
`(r! : ℝ) * dens {t | r ≤ #{z ∈ R | P z (H t z)}} ≤ μ ^ r`. -/
theorem dens_card_hit_ge_le {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {r : ℕ} {H : ι → X → Y}
    (hh : IsKWiseIndependentHash r H) (R : Finset X) (P : X → Y → Prop) [DecidableRel P]
    {μ : ℝ} (hmean : ∑ z ∈ R, (𝔼 y, if P z y then (1 : ℝ) else 0) ≤ μ) :
    (r.factorial : ℝ) *
      (dens ({t : ι | r ≤ #{z ∈ R | P z (H t z)}} : Finset ι) : ℝ) ≤ μ ^ r := by
  have hle : (dens ({t : ι | r ≤ #{z ∈ R | P z (H t z)}} : Finset ι) : ℝ) ≤
      𝔼 t : ι, (((#{z ∈ R | P z (H t z)}).choose r : ℕ) : ℝ) := by
    rw [← Fintype.expect_boole]
    refine Finset.expect_le_expect fun t _ => ?_
    split_ifs with hge
    · exact_mod_cast Nat.choose_pos hge
    · positivity
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans
    (expect_choose_hit_le hh R P hmean)

/-- Low-bit masking of a `k`-wise independent `Fin (2 ^ b)`-valued hash family to `sOut ≤ b` bits
preserves `k`-wise independence. -/
theorem isKWiseIndependentHash_mask_le {ι X : Type*} [Fintype ι]
    {b sOut k : ℕ} (hle : sOut ≤ b) {H : ι → X → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash k H) :
    IsKWiseIndependentHash k (fun t x =>
      (⟨(H t x).val &&& (2 ^ sOut - 1),
        Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos sOut) Nat.one_pos)⟩ :
        Fin (2 ^ sOut))) := by
  convert hh.mod_two_pow hle using 1
  funext t x
  exact Fin.ext (Nat.and_two_pow_sub_one_eq_mod (H t x).val sOut)

end Cslib.Probability
