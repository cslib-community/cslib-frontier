/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
public import CslibFrontier.Init
public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.Restriction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Falling-Moment, Hash-Load, and Low-Bit Masking Bounds for `k`-Wise Independence

For an `r`-wise independent hash family `H : ι → X → Y`
(`Cslib.Probability.IsKWiseIndependentHash`) and hit predicates `P z : Y → Prop` over `z ∈ R`
with total expected hit count at most `μ`, the falling binomial moment
`𝔼 t, (#{z ∈ R | P z (H t z)}).choose r` satisfies
`(r! : ℝ) * 𝔼 t, (#{z ∈ R | P z (H t z)}).choose r ≤ μ ^ r` (`expect_choose_hit_le`). By Markov's
inequality on the integer event `r ≤ #{z ∈ R | P z (H t z)}`, this yields the elementary
symmetric-polynomial tail bound
`(r! : ℝ) * dens {t | r ≤ #{z ∈ R | P z (H t z)}} ≤ μ ^ r` (`dens_card_hit_ge_le`;
cf. [SchmidtSiegelSrinivasan1995]).

Also provides general `k`-wise low-bit masking (`maskLowBits`,
`IsKWiseIndependentHash.maskLowBits`), XOR-masked hash-load / collision-hit helpers (`hashLoad`,
`sum_hashLoad_eq`, `hashHitIndicator`, `hashLoad_restrict_eq_card_hit`,
`sum_expect_hashHitIndicator_eq`, `hashLoad_filter_and_eq`), and the disjoint-restriction
bounded-score tail bound `dens_sum_restrict_gt_le_two_pow`.

## Main results

* `Cslib.Probability.expect_choose_hit_le`: falling-moment binomial expectation bound
  `(r! : ℝ) * 𝔼 t, (#{z ∈ R | P z (H t z)}).choose r ≤ μ ^ r`.
* `Cslib.Probability.dens_card_hit_ge_le`: `r`-hit tail density bound
  `(r! : ℝ) * dens {t | r ≤ #{z ∈ R | P z (H t z)}} ≤ μ ^ r`.
* `Cslib.Probability.expect_fourth_pow_succ_hit_le`,
  `Cslib.Probability.expect_bucket_fourth_pow_fib_le`: `4`-wise and fibre `(4 + 1)`-wise
  independent fourth-moment bounds on `𝔼 [(1 + #hits) ^ 4]`.
* `Cslib.Probability.maskLowBits`, `Cslib.Probability.IsKWiseIndependentHash.maskLowBits`:
  low-`sOut`-bit projection preserving `k`-wise independence.
* `Cslib.Probability.hashLoad`, `Cslib.Probability.hashHitIndicator`,
  `Cslib.Probability.hashLoad_restrict_eq_card_hit`,
  `Cslib.Probability.sum_expect_hashHitIndicator_eq`,
  `Cslib.Probability.dens_sum_restrict_gt_le_two_pow`: general XOR-masked hash-load identities and
  `2 * (1 / 2) ^ m` tail concentration for bounded functions of disjoint hash restrictions.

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

/-- Restrict a bounded word `x : Fin (2 ^ b)` to its low `sOut` bits in `Fin (2 ^ sOut)`. -/
@[expose] def maskLowBits {b : ℕ} (sOut : ℕ) (x : Fin (2 ^ b)) : Fin (2 ^ sOut) :=
  ⟨x.val &&& (2 ^ sOut - 1), Nat.and_two_pow_sub_one_lt _ sOut⟩

/-- Restricting a `k`-wise independent hash family into `Fin (2 ^ b)` to its `sOut ≤ b` low bits
via `maskLowBits` preserves `k`-wise independence. -/
theorem IsKWiseIndependentHash.maskLowBits {ι X : Type*} [Fintype ι]
    {b sOut k : ℕ} (hle : sOut ≤ b) {H : ι → X → Fin (2 ^ b)}
    (hh : IsKWiseIndependentHash k H) :
    IsKWiseIndependentHash k (fun t x => Cslib.Probability.maskLowBits sOut (H t x)) := by
  convert hh.mod_two_pow hle using 1
  funext t x
  exact Fin.ext (Nat.and_two_pow_sub_one_eq_mod (H t x).val sOut)

/-- XOR-masked bin load across `Zsub` under offset map `offset` and pre-image map `inPre`. -/
@[expose] def hashLoad {α W : Type*} [DecidableEq W] {K : ℕ} (offset : α → ℕ)
    (Zsub : Finset α) (inPre : α → W) (ρ : (Zsub.image inPre) → Fin K) (s : Fin K) : ℕ :=
  #{u ∈ Zsub.attach |
    (offset u.val ^^^ (ρ ⟨inPre u.val, Finset.mem_image_of_mem inPre u.property⟩).val) = s.val}

/-- Collision-hit predicate on pre-image `z` and XOR-masked bin `s`. -/
@[expose] def hashHitIndicator {α W : Type*} {K : ℕ} (offset : α → ℕ)
    (Zsub : Finset α) (inPre : α → W) (s : Fin K) (z : W) (v : Fin K) : Prop :=
  ∃ u ∈ Zsub, inPre u = z ∧ (offset u ^^^ v.val) = s.val

/-- Total `hashLoad` across all `2 ^ kExp` bins equals `#Zsub`. -/
theorem sum_hashLoad_eq {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (offset : α → ℕ) (hoff : ∀ u, offset u < 2 ^ kExp)
    (Zsub : Finset α) (inPre : α → W) (ρ : (Zsub.image inPre) → Fin (2 ^ kExp)) :
    ∑ s : Fin (2 ^ kExp), hashLoad offset Zsub inPre ρ s = #Zsub := by
  let binFn (u : {u // u ∈ Zsub}) : Fin (2 ^ kExp) :=
    ⟨offset u.val ^^^ (ρ ⟨inPre u.val, Finset.mem_image_of_mem inPre u.property⟩).val,
      Nat.xor_lt_two_pow (hoff u.val) (ρ _).isLt⟩
  have hfib := (Finset.card_eq_sum_card_fiberwise (f := binFn) (s := Zsub.attach)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm
  calc ∑ s : Fin (2 ^ kExp), hashLoad offset Zsub inPre ρ s
      = ∑ s : Fin (2 ^ kExp), #{u ∈ Zsub.attach | binFn u = s} :=
        Finset.sum_congr rfl fun s _ => congrArg Finset.card
          (Finset.filter_congr fun u _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩)
    _ = #(Zsub.attach) := hfib
    _ = #Zsub := Finset.card_attach

/-- Rewrites restricted `hashLoad` as the count of hitting pre-images in `Zsub.image inPre`. -/
theorem hashLoad_restrict_eq_card_hit {α W : Type*} [DecidableEq W] {K : ℕ}
    (offset : α → ℕ) (Zsub : Finset α) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → offset u₁ = offset u₂ → u₁ = u₂)
    (h : W → Fin K) (s : Fin K)
    [DecidablePred (fun z => hashHitIndicator offset Zsub inPre s z (h z))] :
    hashLoad offset Zsub inPre ((Zsub.image inPre).restrict h) s =
      #{z ∈ Zsub.image inPre | hashHitIndicator offset Zsub inPre s z (h z)} := by
  unfold hashLoad
  refine Finset.card_bij (fun u _ => inPre u.val) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem inPre u.property,
      ⟨u.val, u.property, rfl, (Finset.mem_filter.mp hu).2⟩⟩
  · intro u₁ hu₁ u₂ hu₂ hz
    have hx₁ : offset u₁.val ^^^ (h (inPre u₁.val)).val = s.val := (Finset.mem_filter.mp hu₁).2
    have hx₂ : offset u₂.val ^^^ (h (inPre u₂.val)).val = s.val := (Finset.mem_filter.mp hu₂).2
    rw [hz] at hx₁
    have hus : offset u₁.val = offset u₂.val := by
      have hc := congrArg (· ^^^ (h (inPre u₂.val)).val) (hx₁.trans hx₂.symm)
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
    exact Subtype.ext (hinj u₁.val u₁.property u₂.val u₂.property hz hus)
  · intro z hz
    obtain ⟨_, u, huZ, rfl, hhit⟩ := Finset.mem_filter.mp hz
    exact ⟨⟨u, huZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hhit⟩, rfl⟩

private theorem expect_hashHitIndicator_eq {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (offset : α → ℕ) (hoff : ∀ u, offset u < 2 ^ kExp)
    (Zsub : Finset α) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → offset u₁ = offset u₂ → u₁ = u₂)
    (s : Fin (2 ^ kExp)) (z : W) [DecidablePred (hashHitIndicator offset Zsub inPre s z)] :
    (𝔼 v : Fin (2 ^ kExp), if hashHitIndicator offset Zsub inPre s z v then (1 : ℝ) else 0) =
      (#{u ∈ Zsub | inPre u = z} : ℝ) / ((2 ^ kExp : ℕ) : ℝ) := by
  rw [Fintype.expect_boole, nnratCast_dens, Fintype.card_fin]
  congr 1
  norm_cast
  refine (Finset.card_bij
    (fun u _ => (⟨offset u ^^^ s.val, Nat.xor_lt_two_pow (hoff u) s.isLt⟩ : Fin (2 ^ kExp)))
    ?_ ?_ ?_).symm
  · intro u hu
    obtain ⟨huZ, hz⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huZ, hz, ?_⟩
    dsimp only
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro u₁ hu₁ u₂ hu₂ hv
    have hus : offset u₁ = offset u₂ := by
      have hc := congrArg (· ^^^ s.val) (congrArg Fin.val hv)
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hc
    obtain ⟨hu₁Z, hz₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨hu₂Z, hz₂⟩ := Finset.mem_filter.mp hu₂
    exact hinj u₁ hu₁Z u₂ hu₂Z (hz₁.trans hz₂.symm) hus
  · intro v hv
    obtain ⟨_, u, huZ, hz, hhit⟩ := Finset.mem_filter.mp hv
    refine ⟨u, Finset.mem_filter.mpr ⟨huZ, hz⟩, Fin.ext ?_⟩
    dsimp only
    rw [← hhit, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Total expected hit count across `Zsub.image inPre` equals `#Zsub / 2 ^ kExp`. -/
theorem sum_expect_hashHitIndicator_eq {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (offset : α → ℕ) (hoff : ∀ u, offset u < 2 ^ kExp)
    (Zsub : Finset α) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → offset u₁ = offset u₂ → u₁ = u₂)
    (s : Fin (2 ^ kExp)) [DecidableRel (hashHitIndicator offset Zsub inPre s)] :
    ∑ z ∈ Zsub.image inPre,
        (𝔼 v : Fin (2 ^ kExp), if hashHitIndicator offset Zsub inPre s z v then (1 : ℝ) else 0) =
      (#Zsub : ℝ) / ((2 ^ kExp : ℕ) : ℝ) := by
  have hpt (z : W) :
      (𝔼 v : Fin (2 ^ kExp), if hashHitIndicator offset Zsub inPre s z v then (1 : ℝ) else 0) =
        (#{u ∈ Zsub | inPre u = z} : ℝ) / ((2 ^ kExp : ℕ) : ℝ) :=
    expect_hashHitIndicator_eq offset hoff Zsub inPre hinj s z
  simp_rw [hpt, ← Finset.sum_div, ← Nat.cast_sum]
  rw [← Finset.card_eq_sum_card_fiberwise (f := inPre) (s := Zsub) (t := Zsub.image inPre)
    (fun u hu => Finset.mem_image_of_mem inPre hu)]

/-- Rewrites restricted `hashLoad` on a conjunction filter as a flat filter cardinality. -/
theorem hashLoad_filter_and_eq {α W : Type*} [DecidableEq W] {K : ℕ}
    (offset : α → ℕ) (Z : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (inPre : α → W) (h : W → Fin K) (s : Fin K) :
    hashLoad offset (Z.filter fun u => P u ∧ Q u) inPre
        (((Z.filter fun u => P u ∧ Q u).image inPre).restrict h) s =
      #{u ∈ Z | P u ∧ Q u ∧ (offset u ^^^ (h (inPre u)).val) = s.val} := by
  unfold hashLoad
  refine Finset.card_bij (fun u _ => u.val) ?_ (fun _ _ _ _ heq => Subtype.ext heq) ?_
  · intro u hu
    obtain ⟨huZ, hP, hQ⟩ := Finset.mem_filter.mp u.property
    exact Finset.mem_filter.mpr ⟨huZ, hP, hQ, (Finset.mem_filter.mp hu).2⟩
  · intro u hu
    obtain ⟨huZ, hP, hQ, hxor⟩ := Finset.mem_filter.mp hu
    exact ⟨⟨u, Finset.mem_filter.mpr ⟨huZ, hP, hQ⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxor⟩, rfl⟩

/-- Bounded-score `2 * m * K`-wise independent tail bound `2 * (1 / 2) ^ m`. -/
theorem dens_sum_restrict_gt_le_two_pow {ι α β Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {m K kIndep : ℕ} (hm : 1 ≤ m)
    {H : ι → α → Y} (hh : IsKWiseIndependentHash kIndep H) (hk : 2 * m * K ≤ kIndep)
    (R : Finset β) (B : β → Finset α) (hB : ∀ b ∈ R, #(B b) ≤ K)
    (hdisj : (R : Set β).Pairwise fun b₁ b₂ => Disjoint (B b₁) (B b₂))
    (score : (b : β) → (B b → Y) → ℝ) (hscore : ∀ b ∈ R, ∀ u, score b u ∈ Set.Icc 0 1)
    {μ a : ℝ} (hmean : ∑ b ∈ R, (𝔼 t, score b ((B b).restrict (H t))) ≤ μ)
    (ha : 0 < a) (haμ : a ≤ μ) (h6 : 6 * (m : ℝ) * μ ≤ a ^ 2)
    [DecidablePred (fun t : ι => μ + a < ∑ b ∈ R, score b ((B b).restrict (H t)))] :
    (dens ({t : ι | μ + a < ∑ b ∈ R, score b ((B b).restrict (H t))} : Finset ι) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ m := by
  classical
  have hmμ : 2 * (m : ℝ) ≤ 3 * μ := by
    have hμ_pos : 0 < μ := ha.trans_le haμ
    have h6' : (6 * (m : ℝ)) * μ ≤ μ * μ :=
      h6.trans ((sq a).le.trans (mul_self_le_mul_self ha.le haμ))
    have h6m : 6 * (m : ℝ) ≤ μ := le_of_mul_le_mul_right h6' hμ_pos
    linarith
  have hconc := dens_abs_sum_restrict_sub_expect_le hm hh hk R B hB hdisj score hscore hmean
    hmμ ha
  have hrat : 3 * (m : ℝ) * μ / a ^ 2 ≤ (1 : ℝ) / 2 := by
    rw [div_le_iff₀ (pow_pos ha 2)]
    linarith
  have hsub : ({t : ι | μ + a < ∑ b ∈ R, score b ((B b).restrict (H t))} : Finset ι) ⊆
      ({t : ι | a ≤ |∑ b ∈ R,
        (score b ((B b).restrict (H t)) - 𝔼 t', score b ((B b).restrict (H t')))|} : Finset ι) := by
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_sub_distrib]
    exact (by linarith [ht.2, hmean] : a ≤ _).trans (le_abs_self _)
  have hdiv_nn : 0 ≤ 3 * (m : ℝ) * μ / a ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (ha.le.trans haμ))
      (sq_nonneg a)
  exact (NNRat.cast_le.mpr (Finset.dens_le_dens hsub)).trans
    (hconc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiv_nn hrat m) (by norm_num)))

/-- Under `kIndep`-wise independence with `4 ≤ kIndep`, bounds `𝔼 [(1 + #hits) ^ 4]` in terms of
an upper bound `μ` on the expected hit count. -/
theorem expect_fourth_pow_succ_hit_le {ι X Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {kIndep : ℕ} {H : ι → X → Y} (hk : 4 ≤ kIndep)
    (hh : IsKWiseIndependentHash kIndep H) (R : Finset X) (P : X → Y → Prop) [DecidableRel P]
    {μ : ℝ} (hmean : ∑ z ∈ R, (𝔼 y, if P z y then (1 : ℝ) else 0) ≤ μ) :
    𝔼 t : ι, (((1 + #{z ∈ R | P z (H t z)} : ℕ) : ℝ) ^ 4) ≤
      1 + 15 * μ + 25 * μ ^ 2 + 10 * μ ^ 3 + μ ^ 4 := by
  have : Nonempty ι := hh.nonempty
  have h1 := expect_choose_hit_le (hh.mono (by omega : 1 ≤ kIndep)) R P hmean
  have h2 := expect_choose_hit_le (hh.mono (by omega : 2 ≤ kIndep)) R P hmean
  have h3 := expect_choose_hit_le (hh.mono (by omega : 3 ≤ kIndep)) R P hmean
  have h4 := expect_choose_hit_le (hh.mono hk) R P hmean
  have hpt (t : ι) : (((1 + #{z ∈ R | P z (H t z)} : ℕ) : ℝ) ^ 4) =
      1 + 15 * ((#{z ∈ R | P z (H t z)} : ℕ) : ℝ) +
        50 * (((#{z ∈ R | P z (H t z)}).choose 2 : ℕ) : ℝ) +
        60 * (((#{z ∈ R | P z (H t z)}).choose 3 : ℕ) : ℝ) +
        24 * (((#{z ∈ R | P z (H t z)}).choose 4 : ℕ) : ℝ) := by
    have hnat := Nat.pow_four_add_one_eq_choose #{z ∈ R | P z (H t z)}
    rw [add_comm 1 #{z ∈ R | P z (H t z)}]
    exact_mod_cast hnat
  simp_rw [hpt, Nat.choose_one_right] at *
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  rw [show Nat.factorial 3 = 6 by decide] at h3
  rw [show Nat.factorial 4 = 24 by decide] at h4
  norm_num at h1 h2 h3 h4
  linarith

/-- Fibre fourth-moment bound: under `(kIndep + 1)`-wise independence with `4 ≤ kIndep`, bounds
`𝔼 [(1 + #hits_given_x0) ^ 4]` uniformly when every fibre `H t x₀ = y₀` has mean hit count
at most `μ`. -/
theorem expect_bucket_fourth_pow_fib_le {Bot X Y : Type*} [Fintype Bot] [Fintype Y]
    [DecidableEq Y] {kIndep : ℕ} {H : Bot → X → Y} (hh : IsKWiseIndependentHash (kIndep + 1) H)
    (hk : 4 ≤ kIndep) (x₀ : X) (R : Finset {z : X // z ≠ x₀})
    (P : Y → {z : X // z ≠ x₀} → Y → Prop) [∀ y₀, DecidableRel (P y₀)]
    {μ : ℝ} (hmean : ∀ y₀ : Y, ∑ z ∈ R, (𝔼 y : Y, if P y₀ z y then (1 : ℝ) else 0) ≤ μ) :
    𝔼 t : Bot, (((1 + #{z ∈ R | P (H t x₀) z (H t z.val)} : ℕ) : ℝ) ^ 4) ≤
      1 + 15 * μ + 25 * μ ^ 2 + 10 * μ ^ 3 + μ ^ 4 := by
  have : Nonempty Y := by
    have : Nonempty Bot := hh.nonempty
    exact ⟨H (Classical.arbitrary Bot) x₀⟩
  rw [hh.expect_eq_expect_fiber x₀]
  refine (Finset.expect_le_expect fun y₀ _ => ?_).trans_eq (Fintype.expect_const _)
  have hfib := (hh.fiber x₀ y₀).2
  refine (Finset.expect_le_expect fun s _ => le_of_eq ?_).trans
    (expect_fourth_pow_succ_hit_le hk hfib R (P y₀) (hmean y₀))
  congr 3
  refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
  rw [s.property]

end Cslib.Probability
