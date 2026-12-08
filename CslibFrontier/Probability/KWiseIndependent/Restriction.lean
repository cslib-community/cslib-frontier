/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KWiseIndependent
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity
import CslibFrontier.Foundations.Data.BitString.Prefix

/-!
# Restriction-Fiber Cardinalities and Conditioning for `k`-Wise Independent Hash Families

This module provides exact natural-number fiber-cardinality identities for restrictions
`T.restrict (h i) = y` (`#T ≤ k`) and full evaluations `h i = y` (`Fintype.card X ≤ k`) of a
`k`-wise independent hash family `h : ι → X → Y`, together with fiber conditioning of a
`(k + 1)`-wise independent hash family on a single evaluation `h θ x = v₀`.

## Main results

* `Cslib.Probability.IsKWiseIndependentHash.curry`: currying a `(k * Fintype.card J)`-wise
  independent family on `X × J → Y` yields a `k`-wise independent family on `X → (J → Y)`.
* `Cslib.Probability.IsKWiseIndependentHash.mod_two_pow`: projecting a `k`-wise independent family
  into `Fin (2 ^ m)` onto its low `b ≤ m` bits preserves `k`-wise independence.
* `Cslib.Probability.IsKWiseIndependentHash.card_filter_restrict_eq`: for `#T ≤ k` and `y : T → Y`
  with `[Nonempty Y]`,
  `Fintype.card Y ^ #T * #{i : ι | T.restrict (h i) = y} = Fintype.card ι`.
* `Cslib.Probability.IsKWiseIndependentHash.card_filter_eq_of_card_le`: for `Fintype.card X ≤ k` and
  `y : X → Y` with `[Nonempty Y]`,
  `#{i : ι | h i = y} * Fintype.card Y ^ Fintype.card X = Fintype.card ι`.
* `Cslib.Probability.IsKWiseIndependentHash.card_fiber_eq`: single-point fiber identity
  `Fintype.card Y * Fintype.card {θ // h θ x = v₀} = Fintype.card ι`.
* `Cslib.Probability.IsKWiseIndependentHash.fiber`: conditioning a `(k + 1)`-wise independent
  family on `h θ x = v₀` yields a nonempty fiber carrying a `k`-wise independent family on
  `{z : X // z ≠ x}`.
* `Cslib.Probability.IsKWiseIndependentHash.expect_eq_expect_fiber`: law of total expectation
  `(𝔼 s, f s) = 𝔼 a : Y, 𝔼 s : {s // h s x = a}, f s.val` across single-point hash fibers.
* `Cslib.Probability.IsKWiseIndependentHash.pi_sigma`: dependent product of `k`-wise
  independent hash families over disjoint index fibers `Σ j, W j`.
* `Cslib.Probability.dens_le_of_hash_fiber`: uniform fiber-wise upper bound on `(dens {θ | Bad θ})`
  under `(k + 1)`-wise independence by conditioning on `h θ x = v₀`.
-/

public section

namespace Cslib.Probability.IsKWiseIndependentHash

open Finset Fintype

/-- Currying a `(k * Fintype.card J)`-wise independent hash family on `X × J → Y` (with finite
index type `J`) yields a `k`-wise independent hash family on `X → (J → Y)`. -/
theorem curry {ι X J Y : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [Fintype Y]
    [DecidableEq Y] {k : ℕ} {h : ι → X × J → Y}
    (hh : IsKWiseIndependentHash (k * Fintype.card J) h) :
    IsKWiseIndependentHash k (fun θ x j => h θ (x, j)) where
  dens_filter_restrict_eq {T} hT y := by
    let Tp : Finset (X × J) := T ×ˢ (univ : Finset J)
    let yp : Tp → Y := fun ⟨p, hp⟩ => y ⟨p.1, (mem_product.mp hp).1⟩ p.2
    have hset : ({θ : ι | T.restrict (fun x j => h θ (x, j)) = y} : Finset ι) =
        ({θ : ι | Tp.restrict (h θ) = yp} : Finset ι) := by
      ext θ
      simp only [mem_filter, mem_univ, true_and, funext_iff, Finset.restrict]
      exact ⟨fun hθ ⟨⟨x, j⟩, hp⟩ => hθ ⟨x, (mem_product.mp hp).1⟩ j,
        fun hθ ⟨x, hx⟩ j => hθ ⟨(x, j), mem_product.mpr ⟨hx, mem_univ j⟩⟩⟩
    have hc : #Tp = #T * Fintype.card J := by simp [Tp]
    rw [hset, hh.dens_filter_restrict_eq (hc ▸ Nat.mul_le_mul_right _ hT) yp,
      hc, mul_comm #T, pow_mul, Fintype.card_fun, Nat.cast_pow]

/-- Projecting a `k`-wise independent hash family into `Fin (2 ^ m)` onto its low `b ≤ m` bits
(`· % 2 ^ b`) preserves `k`-wise independence. -/
theorem mod_two_pow {ι X : Type*} [Fintype ι] {k b m : ℕ} (hbm : b ≤ m)
    {h : ι → X → Fin (2 ^ m)} (hh : IsKWiseIndependentHash k h) :
    IsKWiseIndependentHash k
      (fun i x => (⟨(h i x).val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ : Fin (2 ^ b))) := by
  have hproj := ((hh.map_equiv (BitString.equivFin m).symm).comp_surjective_addMonoidHom
    (BitString.restrictBitsAddHom hbm)
    (BitString.restrictBitsAddHom_surjective hbm)).map_equiv (BitString.equivFin b)
  convert hproj using 1
  ext i x
  simp [BitString.val_equivFin_restrictBitsAddHom hbm]

variable {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Exact natural-number fiber cardinality of `T.restrict (h i) = y` under a `k`-wise independent
hash family `h : ι → X → Y` over a nonempty codomain `Y`. -/
theorem card_filter_restrict_eq {k : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash k h) {T : Finset X} (hT : #T ≤ k) (y : T → Y) :
    Fintype.card Y ^ #T * #{i : ι | T.restrict (h i) = y} = Fintype.card ι := by
  have := hh.nonempty
  have hdens := hh.dens_filter_restrict_eq hT y
  rw [Finset.dens_eq_card_div_card, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hdens
  exact_mod_cast (show ((Fintype.card Y ^ #T * #{i : ι | T.restrict (h i) = y} : ℕ) : ℚ≥0) =
      Fintype.card ι by
    push_cast
    rw [hdens, ← mul_assoc, mul_inv_cancel₀
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), one_mul])

/-- Exact natural-number fiber cardinality of `h i = y` on a finite domain `X` with
`Fintype.card X ≤ k` under a `k`-wise independent hash family `h : ι → X → Y`. -/
theorem card_filter_eq_of_card_le [Fintype X] {k : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash k h) (hX : Fintype.card X ≤ k) (y : X → Y) :
    #{i : ι | h i = y} * Fintype.card Y ^ Fintype.card X = Fintype.card ι := by
  let T : Finset X := Finset.univ
  have hT : #T ≤ k := by simpa [T] using hX
  have h1 := hh.card_filter_restrict_eq hT (fun a => y a.val)
  have hset :
      #{i : ι | T.restrict (h i) = fun a => y a.val} = #{i : ι | h i = y} := by
    congr 1
    ext i
    simp [T, funext_iff, Finset.restrict]
  have hT_card : #T = Fintype.card X := by simp [T]
  rw [hset, hT_card, Nat.mul_comm] at h1
  exact h1

/-- Exact single-point fiber cardinality `|Y| * |{θ // h θ x = v₀}| = |ι|` under `(k + 1)`-wise
independence. -/
theorem card_fiber_eq {k : ℕ} {h : ι → X → Y} (hh : IsKWiseIndependentHash (k + 1) h)
    (x : X) (v₀ : Y) :
    Fintype.card Y * Fintype.card {θ : ι // h θ x = v₀} = Fintype.card ι := by
  classical
  have hc := hh.card_filter_restrict_eq (T := {x}) (by simp) (fun _ => v₀)
  have hs : #{θ : ι | ({x} : Finset X).restrict (h θ) = fun _ => v₀} =
      Fintype.card {θ : ι // h θ x = v₀} := by
    rw [Fintype.card_subtype]; congr 1; ext θ; simp [funext_iff, Finset.restrict]
  rwa [Finset.card_singleton, pow_one, hs] at hc

/-- Conditioning a `(k + 1)`-wise independent hash family `h : ι → X → Y` on `h θ x = v₀` yields a
nonempty seed fiber `{θ : ι // h θ x = v₀}` carrying a `k`-wise independent hash family on
`{z : X // z ≠ x}`. -/
theorem fiber {k : ℕ} {h : ι → X → Y} (hh : IsKWiseIndependentHash (k + 1) h) (x : X) (v₀ : Y) :
    Nonempty {θ : ι // h θ x = v₀} ∧
    IsKWiseIndependentHash k
      (fun (θ : {θ : ι // h θ x = v₀}) (z : {z : X // z ≠ x}) => h θ.val z.val) := by
  classical
  have : Nonempty ι := hh.nonempty
  have hcard1 : Fintype.card Y * Fintype.card {θ : ι // h θ x = v₀} = Fintype.card ι :=
    hh.card_fiber_eq x v₀
  have hF_pos : 0 < Fintype.card {θ : ι // h θ x = v₀} := by
    by_contra h0; have := Fintype.card_pos (α := ι)
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hcard1; omega
  refine ⟨Fintype.card_pos_iff.mp hF_pos, ⟨fun {T} hT y => ?_⟩⟩
  let emb : {z : X // z ≠ x} ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let T' : Finset X := Insert.insert x (T.map emb)
  have hmemT {a : X} (ha : a ≠ x) (hm : a ∈ T.map emb) : ⟨a, ha⟩ ∈ T := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hm; exact hu
  let y' : T' → Y := fun ⟨a, ha⟩ =>
    if hz : a = x then v₀ else y ⟨⟨a, hz⟩, hmemT hz ((Finset.mem_insert.mp ha).resolve_left hz)⟩
  have hcardT' := hh.card_filter_restrict_eq (T := T') (by simp [T', emb]; omega) y'
  have hbij : #{θ : {θ : ι // h θ x = v₀} | T.restrict (fun z => h θ.val z.val) = y} =
      #{θ : ι | T'.restrict (h θ) = y'} := by
    refine Finset.card_bij (fun θ _ => θ.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro θ hθ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun ⟨a, ha⟩ => ?_⟩
      rcases eq_or_ne a x with rfl | hzx
      · simp [Finset.restrict, y', θ.property]
      · simpa [Finset.restrict, y', hzx] using congrFun (Finset.mem_filter.mp hθ).2
          ⟨⟨a, hzx⟩, hmemT hzx ((Finset.mem_insert.mp ha).resolve_left hzx)⟩
    · intro θ hθ; rw [Finset.mem_filter] at hθ
      have hx0 : h θ x = v₀ := by
        simpa [Finset.restrict, y'] using congrFun hθ.2 ⟨x, Finset.mem_insert_self _ _⟩
      refine ⟨⟨θ, hx0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun w => ?_⟩, rfl⟩
      simpa [Finset.restrict, y', w.val.property] using
        congrFun hθ.2 ⟨w.val.val, Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb w.property)⟩
  rw [show #T' = #T + 1 by simp [T', emb], pow_succ, mul_comm (Fintype.card Y ^ #T), mul_assoc,
    ← hbij, ← hcard1] at hcardT'
  rw [Finset.dens_eq_card_div_card, div_eq_iff (by exact_mod_cast hF_pos.ne'),
    eq_inv_mul_iff_mul_eq₀ (by positivity)]
  exact_mod_cast Nat.eq_of_mul_eq_mul_left Fintype.card_pos hcardT'

omit [Nonempty Y] in
open scoped BigOperators in
/-- Law of total expectation across single-point hash fibers of a `(k + 1)`-wise independent
hash family `h : ι → X → Y`. -/
theorem expect_eq_expect_fiber {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜] {k : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash (k + 1) h) (x : X) (f : ι → 𝕜) :
    (𝔼 s, f s) = 𝔼 a : Y, 𝔼 s : {s // h s x = a}, f s.val := by
  classical
  simp only [Fintype.expect_eq_sum_div_card]
  rw [← (Equiv.sigmaFiberEquiv (fun s => h s x)).sum_comp f, Fintype.sum_sigma,
    Finset.sum_div]
  conv_rhs => rw [Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  have : Nonempty Y := ⟨a⟩
  simp only [Equiv.sigmaFiberEquiv_apply, div_div]
  rw [mul_comm, ← Nat.cast_mul, hh.card_fiber_eq x a]

private noncomputable def sigmaFiber {J : Type*} {W : J → Type*}
    (T : Finset (Σ j : J, W j)) (j : J) : Finset (W j) :=
  open scoped Classical in
  T.biUnion fun p => if h : p.1 = j then {h ▸ p.2} else ∅

private theorem mem_sigmaFiber_iff {J : Type*} {W : J → Type*}
    {T : Finset (Σ j : J, W j)} {j : J} {w : W j} :
    w ∈ sigmaFiber T j ↔ (⟨j, w⟩ : Σ j : J, W j) ∈ T := by
  classical
  simp only [sigmaFiber, mem_biUnion]
  constructor
  · rintro ⟨⟨j', w'⟩, hmem, hw⟩
    split_ifs at hw with h
    · subst h
      rw [mem_singleton.mp hw]
      exact hmem
    · simp at hw
  · intro hmem
    exact ⟨⟨j, w⟩, hmem, by simp⟩

private theorem sum_card_sigmaFiber {J : Type*} [Fintype J] {W : J → Type*}
    (T : Finset (Σ j : J, W j)) : ∑ j : J, #(sigmaFiber T j) = #T := by
  classical
  rw [← card_sigma]
  refine card_bij (fun p _ => (⟨p.1, p.2⟩ : Σ j : J, W j))
    (fun p hp => mem_sigmaFiber_iff.mp (mem_sigma.mp hp).2)
    (fun ⟨j₁, w₁⟩ _ ⟨j₂, w₂⟩ _ h => by
      obtain ⟨rfl, hw⟩ := Sigma.mk.inj h
      cases eq_of_heq hw
      rfl)
    fun ⟨j, w⟩ hw =>
      ⟨⟨j, w⟩, mem_sigma.mpr ⟨mem_univ j, mem_sigmaFiber_iff.mpr hw⟩, rfl⟩

omit [Nonempty Y] in
/-- Dependent product of `k`-wise independent hash families on disjoint index fibers `W j`:
evaluating `(θ, ⟨j, w⟩) ↦ H j (θ j) w` across `Σ j, W j` is `k`-wise independent. -/
theorem pi_sigma {J : Type*} [Fintype J] [DecidableEq J]
    {Bot : Type*} [Fintype Bot] {W : J → Type*}
    {k : ℕ} {H : ∀ j : J, Bot → W j → Y} (hh : ∀ j, IsKWiseIndependentHash k (H j)) :
    IsKWiseIndependentHash k
      (fun (θ : J → Bot) (p : Σ j : J, W j) => H p.1 (θ p.1) p.2) where
  dens_filter_restrict_eq {T} hT y := by
    classical
    let yj (j : J) (w : sigmaFiber T j) : Y := y ⟨⟨j, w.val⟩, mem_sigmaFiber_iff.mp w.property⟩
    have hcard_sum := sum_card_sigmaFiber T
    have hset : ({θ : J → Bot | T.restrict (fun p => H p.1 (θ p.1) p.2) = y} :
          Finset (J → Bot)) =
        piFinset fun j => {b : Bot | (sigmaFiber T j).restrict (H j b) = yj j} := by
      ext θ
      simp only [mem_filter, mem_univ, true_and, mem_piFinset, funext_iff, Finset.restrict]
      exact ⟨fun hθ j ⟨w, hw⟩ => hθ ⟨⟨j, w⟩, mem_sigmaFiber_iff.mp hw⟩,
        fun hθ ⟨⟨j, w⟩, hmem⟩ => hθ j ⟨w, mem_sigmaFiber_iff.mpr hmem⟩⟩
    rw [hset, Fintype.dens_piFinset]
    have hprod :
        ∏ j : J, (Finset.dens {b : Bot | (sigmaFiber T j).restrict (H j b) = yj j} : ℚ≥0) =
          ∏ j : J, ((card Y : ℚ≥0) ^ #(sigmaFiber T j))⁻¹ :=
      prod_congr rfl fun j _ =>
        (hh j).dens_filter_restrict_eq
          ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hcard_sum ▸ hT))
          (yj j)
    rw [hprod, prod_inv_distrib, prod_pow_eq_pow_sum, hcard_sum]

end Cslib.Probability.IsKWiseIndependentHash

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

/-- Conditioning a `(k + 1)`-wise independent hash family `h` on `h θ x = v₀` yields a `k`-wise
independent family on `{y // y ≠ x}` (`IsKWiseIndependentHash.fiber`), bounding any seed event
uniformly across fibers. -/
theorem dens_le_of_hash_fiber {ι α Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] {k : ℕ} {h : ι → α → Y} (hh : IsKWiseIndependentHash (k + 1) h) (x : α)
    (Bad : ι → Prop) [DecidablePred Bad] {B : ℝ}
    (hfib : ∀ v₀ : Y, ∀ (_ : Nonempty {θ : ι // h θ x = v₀}),
      IsKWiseIndependentHash k (fun (θ : {θ : ι // h θ x = v₀}) (y : {y : α // y ≠ x}) =>
        h θ.val y.val) →
      (dens {θ : {θ : ι // h θ x = v₀} | Bad θ.val} : ℝ) ≤ B) :
    (dens {θ : ι | Bad θ} : ℝ) ≤ B := by
  classical
  rw [← Fintype.expect_boole, hh.expect_eq_expect_fiber x]
  refine (Finset.expect_le_expect (g := fun _ => B) fun v₀ _ => ?_).trans_eq
    (Fintype.expect_const B)
  obtain ⟨hne_v₀, hind_v₀⟩ := hh.fiber x v₀
  simpa only [Fintype.expect_boole] using hfib v₀ hne_v₀ hind_v₀

end Cslib.Probability
