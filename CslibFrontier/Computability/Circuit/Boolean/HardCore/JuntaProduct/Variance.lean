/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product.ConditionalExpectation
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Split
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Suffix conditional variance for junta mixtures on product spaces

Establishes the finite-product-space ANOVA / Efron–Stein orthogonal decomposition
[EfronStein1981] and derives the exact `s'`- and `n`-independent variance bound
(`variance_juntaMixture_le`) for convex mixtures of bounded functions depending on subsets of
coordinates with coordinate inclusion probabilities bounded by `τ`.

## Main results

* `Cslib.Circuits.Boolean.condExpect_eq_inter_of_dependsOn`: conditional expectation under
  `Cslib.Probability.PMF.fixedPi` ignores irrelevant coordinates.
* `Cslib.Circuits.Boolean.sum_pi_mul_condExpect`,
  `Cslib.Circuits.Boolean.sum_pi_mul_condExpect_of_dependsOn`: self-adjointness and tower property
  of `Cslib.Probability.PMF.condExpect` under `Cslib.Probability.PMF.pi`.
* `Cslib.Circuits.Boolean.variance_juntaMixture_le`: a mixture `P = ∑ k, w k * h k` of
  `[a, b]`-valued functions (`b - a ≤ L`) depending on coordinate sets `S k` with
  `∑_{k : i ∈ S k} w k ≤ τ` has variance at most `L ^ 2 * τ / 4` under
  `Cslib.Probability.PMF.pi` (in particular at most `τ` for `[-1, 1]`-valued functions,
  `variance_juntaMixture_Icc_neg_one_one_le`).
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib.Probability.PMF
open scoped BigOperators

section CondExpectProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Conditional expectation commutes with subtraction. -/
theorem condExpect_sub (μ : ∀ i, PMF (α i)) (f g : (∀ i, α i) → ℝ) (A : Finset ι)
    (x : ∀ i, α i) :
    condExpect μ (fun y => f y - g y) A x = condExpect μ f A x - condExpect μ g A x := by
  simp only [condExpect, mul_sub, sum_sub_distrib]

/-- Conditional expectation commutes with finite linear combinations. -/
theorem condExpect_sum_mul {κ : Type*} (μ : ∀ i, PMF (α i)) (s : Finset κ) (w : κ → ℝ)
    (g : κ → (∀ i, α i) → ℝ) (A : Finset ι) (x : ∀ i, α i) :
    condExpect μ (fun y => ∑ k ∈ s, w k * g k y) A x =
      ∑ k ∈ s, w k * condExpect μ (g k) A x := by
  simp only [condExpect, mul_sum, mul_left_comm _ (w _)]
  rw [sum_comm]

/-- Conditional expectation of a constant is that constant. -/
@[simp] theorem condExpect_const (μ : ∀ i, PMF (α i)) (c : ℝ) (A : Finset ι) (x : ∀ i, α i) :
    condExpect μ (fun _ => c) A x = c := by
  simp only [condExpect, ← sum_mul, sum_toReal, one_mul]

/-- Conditional expectation preserves interval bounds `[a, b]`. -/
theorem condExpect_mem_Icc (μ : ∀ i, PMF (α i)) {f : (∀ i, α i) → ℝ} {a b : ℝ}
    (hf : ∀ y, f y ∈ Set.Icc a b) (A : Finset ι) (x : ∀ i, α i) :
    condExpect μ f A x ∈ Set.Icc a b := by
  refine ⟨?_, sum_mul_le _ _ _ fun y => (hf y).2⟩
  have h := sum_mul_le (fixedPi μ A x) (fun y => -f y) (-a) fun y => by
    linarith [(hf y).1]
  simp only [mul_neg, sum_neg_distrib] at h
  change -condExpect μ f A x ≤ -a at h
  linarith

/-- Conditional expectation of a function depending only on `S` equals conditional expectation on
`A ∩ S`. -/
theorem condExpect_eq_inter_of_dependsOn (μ : ∀ i, PMF (α i)) {f : (∀ i, α i) → ℝ} {S : Finset ι}
    (hf : DependsOn f (S : Set ι)) (A : Finset ι) (x : ∀ i, α i) :
    condExpect μ f A x = condExpect μ f (A ∩ S) x := by
  let _ : ∀ i, Nonempty (α i) := fun i => ⟨(μ i).support_nonempty.some⟩
  let _ : Fintype {i // i ∈ S} := Subtype.fintype (· ∈ S)
  let restrictS : (∀ i, α i) → (∀ i : {i // i ∈ S}, α i.val) := fun y i => y i.val
  let lift : (∀ i : {i // i ∈ S}, α i.val) → (∀ i, α i) := fun u i =>
    if hi : i ∈ S then u ⟨i, hi⟩ else Classical.arbitrary (α i)
  have hlift (y : ∀ i, α i) : f y = f (lift (restrictS y)) :=
    hf fun i hi => by simp [lift, restrictS, Finset.mem_coe.mp hi]
  have hmap : (fixedPi μ A x).map restrictS = (fixedPi μ (A ∩ S) x).map restrictS := by
    rw [fixedPi, pi_map_restrict (· ∈ S), fixedPi, pi_map_restrict (· ∈ S)]
    refine congrArg pi (funext fun i => ?_)
    simp [i.property]
  calc condExpect μ f A x
      = ∑ y, (fixedPi μ A x y).toReal * f (lift (restrictS y)) :=
          sum_congr rfl fun y _ => by rw [← hlift y]
    _ = ∑ u, (((fixedPi μ A x).map restrictS) u).toReal * f (lift u) :=
          (sum_map_mul (fixedPi μ A x) restrictS (fun u => f (lift u))).symm
    _ = ∑ u, (((fixedPi μ (A ∩ S) x).map restrictS) u).toReal * f (lift u) := by
          rw [hmap]
    _ = ∑ y, (fixedPi μ (A ∩ S) x y).toReal * f (lift (restrictS y)) :=
          sum_map_mul (fixedPi μ (A ∩ S) x) restrictS (fun u => f (lift u))
    _ = condExpect μ f (A ∩ S) x :=
          sum_congr rfl fun y _ => by rw [← hlift y]

/-- A function depending only on `A` equals its conditional expectation on `A`. -/
private theorem condExpect_eq_self_of_dependsOn (μ : ∀ i, PMF (α i)) {f : (∀ i, α i) → ℝ}
    {A : Finset ι} (hf : DependsOn f (A : Set ι)) (x : ∀ i, α i) :
    condExpect μ f A x = f x := by
  rw [condExpect]
  have heq : ∀ y, (fixedPi μ A x y).toReal * f y = (fixedPi μ A x y).toReal * f x := fun y => by
    by_cases hy : y ∈ (fixedPi μ A x).support
    · have hmem := (mem_support_pi_iff _ y).mp hy
      have hagree : ∀ i ∈ A, y i = x i := fun i hi => by
        have h1 := hmem i
        simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff] at h1
        exact h1
      rw [hf hagree]
    · simp [(PMF.apply_eq_zero_iff (fixedPi μ A x) y).mpr hy]
  simp_rw [heq, ← sum_mul, sum_toReal, one_mul]

/-- Symmetry of the two-point transition kernel `(pi μ x) * (fixedPi μ A x y)`. -/
private theorem pi_mul_fixedPi_comm (μ : ∀ i, PMF (α i)) (A : Finset ι) (x y : ∀ i, α i) :
    (pi μ x).toReal * (fixedPi μ A x y).toReal = (pi μ y).toReal * (fixedPi μ A y x).toReal := by
  rw [fixedPi, fixedPi, pi_apply, pi_apply, pi_apply, pi_apply,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, PMF.pure_apply]
    by_cases hxy : y i = x i
    · simp [hxy]
    · have hyx : x i ≠ y i := fun h => hxy h.symm
      simp [hxy, hyx]
  · simp only [hi, ↓reduceIte, mul_comm]

/-- Self-adjointness of `condExpect μ · A` under `PMF.pi μ`. -/
theorem sum_pi_mul_condExpect (μ : ∀ i, PMF (α i)) (f g : (∀ i, α i) → ℝ) (A : Finset ι) :
    ∑ x, (pi μ x).toReal * f x * condExpect μ g A x =
      ∑ x, (pi μ x).toReal * condExpect μ f A x * g x := by
  calc ∑ x, (pi μ x).toReal * f x * condExpect μ g A x
      = ∑ x, ∑ y, ((pi μ x).toReal * (fixedPi μ A x y).toReal) * f x * g y := by
          refine sum_congr rfl fun x _ => ?_
          rw [condExpect, mul_sum]
          exact sum_congr rfl fun y _ => by ring
    _ = ∑ y, ∑ x, ((pi μ y).toReal * (fixedPi μ A y x).toReal) * f x * g y := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
          rw [pi_mul_fixedPi_comm]
    _ = ∑ y, (pi μ y).toReal * condExpect μ f A y * g y := by
          refine sum_congr rfl fun y _ => ?_
          rw [condExpect, mul_sum, sum_mul]
          exact sum_congr rfl fun x _ => by ring

/-- Tower-law specialization: conditioning `g` on `A` preserves expectations weighted by any
`A`-measurable factor `u`. -/
theorem sum_pi_mul_condExpect_of_dependsOn (μ : ∀ i, PMF (α i)) {u : (∀ i, α i) → ℝ}
    {A : Finset ι} (hu : DependsOn u (A : Set ι)) (g : (∀ i, α i) → ℝ) :
    ∑ x, (pi μ x).toReal * u x * g x =
      ∑ x, (pi μ x).toReal * u x * condExpect μ g A x := by
  rw [sum_pi_mul_condExpect]
  refine sum_congr rfl fun x _ => ?_
  rw [condExpect_eq_self_of_dependsOn μ hu x]

/-- Iterated conditional expectation projects onto the intersection of coordinate sets. -/
private theorem condExpect_condExpect (μ : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ) (A B : Finset ι)
    (x : ∀ i, α i) :
    condExpect μ (condExpect μ f A) B x = condExpect μ f (A ∩ B) x := by
  simp only [condExpect, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have hprod : ∑ y, (fixedPi μ B x y).toReal * ((fixedPi μ A y z).toReal * f z) =
      (∑ y, (fixedPi μ B x y).toReal * (fixedPi μ A y z).toReal) * f z := by
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by ring
  rw [hprod]
  congr 1
  simp only [fixedPi, pi_apply, ENNReal.toReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i a =>
    ((if i ∈ B then PMF.pure (x i) else μ i) a).toReal *
      ((if i ∈ A then PMF.pure a else μ i) (z i)).toReal]
  refine prod_congr rfl fun i _ => ?_
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
  · have hiAB : i ∈ A ∩ B := mem_inter.mpr ⟨hiA, hiB⟩
    simp only [hiA, hiB, hiAB, ↓reduceIte, PMF.pure_apply]
    by_cases hzx : z i = x i
    · rw [sum_eq_single (x i) (fun a _ ha => by simp [ha]) (by simp)]
      simp [hzx]
    · rw [sum_eq_zero fun a _ => ?_]
      · simp [hzx]
      · by_cases ha : a = x i
        · simp [ha, hzx]
        · simp [ha]
  · have hiAB : i ∉ A ∩ B := fun h => hiB (mem_inter.mp h).2
    simp only [hiA, hiB, hiAB, ↓reduceIte, PMF.pure_apply]
    rw [sum_eq_single (z i) (fun a _ ha => by simp [ha.symm]) (by simp)]
    simp
  · have hiAB : i ∉ A ∩ B := fun h => hiA (mem_inter.mp h).1
    simp only [hiA, hiB, hiAB, ↓reduceIte, PMF.pure_apply]
    rw [sum_eq_single (x i) (fun a _ ha => by simp [ha]) (by simp)]
    simp
  · have hiAB : i ∉ A ∩ B := fun h => hiA (mem_inter.mp h).1
    simp only [hiA, hiB, hiAB, ↓reduceIte, ← sum_mul, sum_toReal, one_mul]

/-- Covariance of two conditional expectations reduces to their intersection. -/
private theorem sum_pi_mul_condExpect_mul_condExpect (μ : ∀ i, PMF (α i))
    (f g : (∀ i, α i) → ℝ) (A B : Finset ι) :
    ∑ x, (pi μ x).toReal * condExpect μ f A x * condExpect μ g B x =
      ∑ x, (pi μ x).toReal * f x * condExpect μ g (A ∩ B) x := by
  rw [sum_pi_mul_condExpect]
  calc ∑ x, (pi μ x).toReal * condExpect μ (condExpect μ f A) B x * g x
      = ∑ x, (pi μ x).toReal * condExpect μ f (A ∩ B) x * g x := by
          refine sum_congr rfl fun x _ => ?_
          rw [condExpect_condExpect]
    _ = ∑ x, (pi μ x).toReal * f x * condExpect μ g (A ∩ B) x :=
          (sum_pi_mul_condExpect μ f g (A ∩ B)).symm

end CondExpectProps

section ANOVA

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Orthogonal ANOVA / Efron–Stein component of `f` on coordinate set `T`, defined by Möbius
inversion of `A ↦ condExpect μ f A`. -/
private noncomputable def anovaTerm (μ : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ)
    (T : Finset ι) (x : ∀ i, α i) : ℝ :=
  ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T \ A).card * condExpect μ f A x

private theorem anovaTerm_empty (μ : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    anovaTerm μ f ∅ x = ∑ y, (pi μ y).toReal * f y := by
  simp only [anovaTerm, powerset_empty, sum_singleton, sdiff_empty, card_empty, pow_zero, one_mul,
    condExpect_empty]

private theorem anovaTerm_sum_mul {κ : Type*} (μ : ∀ i, PMF (α i)) (s : Finset κ) (w : κ → ℝ)
    (g : κ → (∀ i, α i) → ℝ) (T : Finset ι) (x : ∀ i, α i) :
    anovaTerm μ (fun y => ∑ k ∈ s, w k * g k y) T x =
      ∑ k ∈ s, w k * anovaTerm μ (g k) T x := by
  simp only [anovaTerm, condExpect_sum_mul, mul_sum, mul_left_comm _ (w _)]
  rw [sum_comm]

omit [Fintype ι] in
/-- Alternating sum over `A ⊆ T` vanishes whenever `F` is invariant under toggling `i₀ ∈ T`. -/
private theorem sum_powerset_neg_one_pow_sdiff_eq_zero {T : Finset ι} {i₀ : ι} (hi₀T : i₀ ∈ T)
    (F : Finset ι → ℝ) (hF : ∀ A ∈ T.powerset, F (symmDiff A {i₀}) = F A) :
    ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T \ A).card * F A = 0 := by
  refine sum_involution (fun A _ => symmDiff A {i₀}) (fun A hA => ?_) (fun A _ _ h => ?_)
    (fun A hA => ?_) (fun A _ => by simp)
  · rw [hF A hA]
    by_cases hiA : i₀ ∈ A
    · have hsub : T \ symmDiff A {i₀} = insert i₀ (T \ A) := by
        ext j
        simp only [mem_sdiff, mem_symmDiff, mem_singleton, mem_insert]
        by_cases hj : j = i₀
        · subst hj; simp [hi₀T, hiA]
        · simp [hj]
      rw [hsub, card_insert_of_notMem (fun hmem => (mem_sdiff.mp hmem).2 hiA), pow_succ]
      ring
    · have hsub : T \ symmDiff A {i₀} = (T \ A).erase i₀ := by
        ext j
        simp only [mem_sdiff, mem_symmDiff, mem_singleton, mem_erase]
        by_cases hj : j = i₀
        · subst hj; simp [hi₀T, hiA]
        · simp [hj]
      have hmem : i₀ ∈ T \ A := mem_sdiff.mpr ⟨hi₀T, hiA⟩
      have hlen : (T \ A).card - 1 + 1 = (T \ A).card :=
        Nat.sub_add_cancel (card_pos.mpr ⟨i₀, hmem⟩)
      rw [hsub, card_erase_of_mem hmem, ← hlen, Nat.add_sub_cancel, pow_succ]
      ring
  · have := congrArg (fun B => i₀ ∈ B) h
    by_cases hiA : i₀ ∈ A <;> simp [mem_symmDiff, hiA] at this
  · rw [mem_powerset] at hA ⊢
    intro j hj
    simp only [mem_symmDiff, mem_singleton] at hj
    rcases hj with ⟨hjA, _⟩ | ⟨rfl, _⟩
    · exact hA hjA
    · exact hi₀T

/-- Alternating sum over subsets `T` with `A ⊆ T ⊆ univ` equals `1` if `A = univ` and `0`
otherwise. -/
private theorem sum_powerset_neg_one_pow_sdiff (A : Finset ι) :
    ∑ T ∈ univ.powerset with A ⊆ T, (-1 : ℝ) ^ (T \ A).card =
      if A = univ then 1 else 0 := by
  by_cases hA : A = univ
  · subst hA
    have hfilt : (univ.powerset.filter fun T : Finset ι => univ ⊆ T) = {univ} := by
      ext T
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Subset.antisymm h1 h2, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
    rw [hfilt, sum_singleton, sdiff_self, bot_eq_empty, card_empty, pow_zero]
    simp only [↓reduceIte]
  · have hne : (univ \ A).Nonempty := sdiff_nonempty.2 fun h =>
      hA (eq_univ_iff_forall.2 fun i => h (mem_univ i))
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀A : i₀ ∉ A := (mem_sdiff.mp hi₀).2
    rw [ite_eq_right_iff.mpr fun h => absurd h hA]
    refine sum_involution (fun T _ => symmDiff T {i₀}) (fun T hT => ?_) (fun T _ _ h => ?_)
      (fun T hT => ?_) (fun T _ => by simp)
    · rw [mem_filter] at hT
      by_cases hiT : i₀ ∈ T
      · have hsub : symmDiff T {i₀} \ A = (T \ A).erase i₀ := by
          ext j
          simp only [mem_sdiff, mem_symmDiff, mem_singleton, mem_erase]
          by_cases hj : j = i₀
          · subst hj; simp [hi₀A, hiT]
          · simp [hj]
        have hmem : i₀ ∈ T \ A := mem_sdiff.mpr ⟨hiT, hi₀A⟩
        have hlen : (T \ A).card - 1 + 1 = (T \ A).card :=
          Nat.sub_add_cancel (card_pos.mpr ⟨i₀, hmem⟩)
        rw [hsub, card_erase_of_mem hmem, ← hlen, Nat.add_sub_cancel, pow_succ]
        ring
      · have hsub : symmDiff T {i₀} \ A = insert i₀ (T \ A) := by
          ext j
          simp only [mem_sdiff, mem_symmDiff, mem_singleton, mem_insert]
          by_cases hj : j = i₀
          · subst hj; simp [hi₀A, hiT]
          · simp [hj]
        rw [hsub, card_insert_of_notMem (fun hmem => hiT (mem_sdiff.mp hmem).1), pow_succ]
        ring
    · have := congrArg (fun S => i₀ ∈ S) h
      by_cases hiT : i₀ ∈ T <;> simp [mem_symmDiff, hiT] at this
    · rw [mem_filter, mem_powerset] at hT ⊢
      refine ⟨subset_univ _, fun j hj => ?_⟩
      simp only [mem_symmDiff, mem_singleton]
      exact Or.inl ⟨hT.2 hj, fun heq => hi₀A (heq ▸ hj)⟩

/-- Reconstruction identity: `f` is the sum of its ANOVA terms `anovaTerm μ f T`. -/
private theorem sum_powerset_anovaTerm (μ : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ)
    (x : ∀ i, α i) :
    ∑ T ∈ (univ : Finset ι).powerset, anovaTerm μ f T x = f x := by
  simp only [anovaTerm]
  have hswap :
      ∑ T ∈ (univ : Finset ι).powerset,
          ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T \ A).card * condExpect μ f A x =
        ∑ A ∈ (univ : Finset ι).powerset,
          (∑ T ∈ (univ : Finset ι).powerset with A ⊆ T, (-1 : ℝ) ^ (T \ A).card) *
            condExpect μ f A x := by
    calc ∑ T ∈ (univ : Finset ι).powerset,
            ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T \ A).card * condExpect μ f A x
        = ∑ T ∈ (univ : Finset ι).powerset, ∑ A ∈ (univ : Finset ι).powerset,
            if A ⊆ T then (-1 : ℝ) ^ (T \ A).card * condExpect μ f A x else 0 := by
          refine sum_congr rfl fun T _ => ?_
          rw [← sum_filter]
          refine sum_congr (by ext A; simp [mem_powerset]) fun _ _ => rfl
      _ = ∑ A ∈ (univ : Finset ι).powerset, ∑ T ∈ (univ : Finset ι).powerset,
            if A ⊆ T then (-1 : ℝ) ^ (T \ A).card * condExpect μ f A x else 0 := sum_comm
      _ = ∑ A ∈ (univ : Finset ι).powerset,
            (∑ T ∈ (univ : Finset ι).powerset with A ⊆ T, (-1 : ℝ) ^ (T \ A).card) *
              condExpect μ f A x := by
          refine sum_congr rfl fun A _ => ?_
          rw [sum_filter, sum_mul]
          refine sum_congr rfl fun T _ => ?_
          split_ifs <;> simp
  rw [hswap]
  simp_rw [sum_powerset_neg_one_pow_sdiff]
  rw [sum_eq_single univ (fun A _ hA => by simp [hA]) (fun h => absurd (mem_powerset.mpr
    (subset_univ _)) h)]
  simp [condExpect_univ]

/-- If `f` depends only on `S`, then `anovaTerm μ f T` vanishes whenever `¬ T ⊆ S`. -/
private theorem anovaTerm_eq_zero_of_dependsOn (μ : ∀ i, PMF (α i)) {f : (∀ i, α i) → ℝ}
    {S T : Finset ι} (hf : DependsOn f (S : Set ι)) (hTS : ¬ T ⊆ S) (x : ∀ i, α i) :
    anovaTerm μ f T x = 0 := by
  obtain ⟨i₀, hi₀T, hi₀S⟩ := not_subset.mp hTS
  refine sum_powerset_neg_one_pow_sdiff_eq_zero hi₀T (fun A => condExpect μ f A x) fun A _ => ?_
  rw [condExpect_eq_inter_of_dependsOn μ hf, condExpect_eq_inter_of_dependsOn μ hf A x]
  congr 1
  ext j
  simp only [mem_inter, mem_symmDiff, mem_singleton]
  by_cases hj : j = i₀
  · subst hj; simp [hi₀S]
  · simp [hj]

/-- Orthogonality of distinct ANOVA components under `PMF.pi μ`. -/
private theorem sum_pi_mul_anovaTerm_mul_anovaTerm (μ : ∀ i, PMF (α i)) (f g : (∀ i, α i) → ℝ)
    {T T' : Finset ι} (hTT' : T ≠ T') :
    ∑ x, (pi μ x).toReal * anovaTerm μ f T x * anovaTerm μ g T' x = 0 := by
  wlog hsub : ¬ T ⊆ T' generalizing f g T T'
  · have hsub' : ¬ T' ⊆ T := fun h => hTT' (Subset.antisymm (not_not.mp hsub) h)
    have hcomm := this g f hTT'.symm hsub'
    rw [← hcomm]
    exact sum_congr rfl fun x _ => by ring
  obtain ⟨i₀, hi₀T, hi₀T'⟩ := not_subset.mp hsub
  calc ∑ x, (pi μ x).toReal * anovaTerm μ f T x * anovaTerm μ g T' x
      = ∑ B ∈ T'.powerset, (-1 : ℝ) ^ (T' \ B).card *
          ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T \ A).card *
            ∑ x, (pi μ x).toReal * f x * condExpect μ g (A ∩ B) x := by
          simp only [anovaTerm, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun B _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun A _ => ?_
          have hcond :
              ∑ x, (pi μ x).toReal * ((-1 : ℝ) ^ (T \ A).card * condExpect μ f A x) *
                  ((-1 : ℝ) ^ (T' \ B).card * condExpect μ g B x) =
                ∑ x, (-1 : ℝ) ^ (T' \ B).card * ((-1 : ℝ) ^ (T \ A).card *
                  ((pi μ x).toReal * condExpect μ f A x * condExpect μ g B x)) :=
            sum_congr rfl fun x _ => by ring
          rw [hcond, ← mul_sum, ← mul_sum, sum_pi_mul_condExpect_mul_condExpect, mul_sum, mul_sum]
    _ = 0 := by
          refine sum_eq_zero fun B hB => ?_
          have hi₀B : i₀ ∉ B := fun h => hi₀T' ((mem_powerset.mp hB) h)
          have hinner : ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T \ A).card *
              ∑ x, (pi μ x).toReal * f x * condExpect μ g (A ∩ B) x = 0 := by
            refine sum_powerset_neg_one_pow_sdiff_eq_zero hi₀T _ fun A _ => ?_
            have hinter : symmDiff A {i₀} ∩ B = A ∩ B := by
              ext j
              simp only [mem_inter, mem_symmDiff, mem_singleton]
              by_cases hj : j = i₀
              · subst hj; simp [hi₀B]
              · simp [hj]
            simp only [hinter]
          rw [hinner, mul_zero]

/-- Parseval identity for variance under `PMF.pi μ`:
`Var(f) = ∑_{T ≠ ∅} 𝔼[(anovaTerm μ f T)²]`. -/
private theorem variance_eq_sum_anovaTerm_sq (μ : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ) :
    ∑ x, (pi μ x).toReal * (f x - ∑ y, (pi μ y).toReal * f y) ^ 2 =
      ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅,
        ∑ x, (pi μ x).toReal * anovaTerm μ f T x ^ 2 := by
  have hdiff (x : ∀ i, α i) :
      f x - ∑ y, (pi μ y).toReal * f y =
        ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅, anovaTerm μ f T x := by
    have hfull := sum_powerset_anovaTerm μ f x
    have hsplit :
        ∑ T ∈ (univ : Finset ι).powerset, anovaTerm μ f T x =
          anovaTerm μ f ∅ x + ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅, anovaTerm μ f T x := by
      rw [← sum_filter_add_sum_filter_not (univ : Finset ι).powerset (· = ∅)]
      have h0 : ((univ : Finset ι).powerset.filter (· = ∅)) = {∅} := by
        ext T; simp
      rw [h0, sum_singleton, add_comm]
    rw [hsplit, anovaTerm_empty] at hfull
    linarith
  simp_rw [hdiff, sq, sum_mul_sum]
  calc ∑ x, (pi μ x).toReal *
          ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅,
            ∑ T' ∈ (univ : Finset ι).powerset with T' ≠ ∅,
              anovaTerm μ f T x * anovaTerm μ f T' x
      = ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅,
          ∑ T' ∈ (univ : Finset ι).powerset with T' ≠ ∅,
            ∑ x, (pi μ x).toReal * anovaTerm μ f T x * anovaTerm μ f T' x := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun T _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun T' _ => sum_congr rfl fun x _ => by ring
    _ = ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅,
          ∑ x, (pi μ x).toReal * (anovaTerm μ f T x * anovaTerm μ f T x) := by
          refine sum_congr rfl fun T hT => ?_
          rw [sum_eq_single T (fun T' _ hne => sum_pi_mul_anovaTerm_mul_anovaTerm μ f f hne.symm)
            (fun h => absurd hT h)]
          exact sum_congr rfl fun x _ => by ring

/-- Popoviciu's variance bound: an `[a, b]`-valued function with `b - a ≤ L` has variance at most
`L ^ 2 / 4` under any finite `PMF`. -/
private theorem variance_le_of_mem_Icc {Ω : Type*} [Fintype Ω] (ν : PMF Ω) {h : Ω → ℝ}
    {a b L : ℝ} (hh : ∀ x, h x ∈ Set.Icc a b) (hL : b - a ≤ L) :
    ∑ x, (ν x).toReal * (h x - ∑ y, (ν y).toReal * h y) ^ 2 ≤ L ^ 2 / 4 := by
  let m : ℝ := (a + b) / 2
  let e : ℝ := ∑ y, (ν y).toReal * h y
  have hvar_le : ∑ x, (ν x).toReal * (h x - e) ^ 2 ≤ ∑ x, (ν x).toReal * (h x - m) ^ 2 := by
    have hid : ∑ x, (ν x).toReal * (h x - m) ^ 2 - ∑ x, (ν x).toReal * (h x - e) ^ 2 =
        (e - m) ^ 2 := by
      have hexp : ∀ x, (ν x).toReal * (h x - m) ^ 2 - (ν x).toReal * (h x - e) ^ 2 =
          2 * (e - m) * ((ν x).toReal * h x) + (m ^ 2 - e ^ 2) * (ν x).toReal := fun x => by ring
      rw [← sum_sub_distrib]
      simp_rw [hexp, sum_add_distrib, ← mul_sum, sum_toReal, mul_one]
      change 2 * (e - m) * e + (m ^ 2 - e ^ 2) = (e - m) ^ 2
      ring
    linarith [sq_nonneg (e - m)]
  refine hvar_le.trans ?_
  refine sum_mul_le ν (fun x => (h x - m) ^ 2) (L ^ 2 / 4) fun x => ?_
  have h1 : |h x - m| ≤ L / 2 := by
    rw [abs_le]
    obtain ⟨ha, hb⟩ := hh x
    dsimp only [m]
    exact ⟨by linarith, by linarith⟩
  have h2 : (h x - m) ^ 2 ≤ (L / 2) ^ 2 := by
    rw [← sq_abs (h x - m)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- Pointwise component bound for a convex mixture in `variance_juntaMixture_le`. -/
private theorem anovaTerm_mixture_sq_le {κ : Type*} [Fintype κ] (μ : ∀ i, PMF (α i))
    {w : κ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    {h : κ → (∀ i, α i) → ℝ} {S : κ → Finset ι} {τ : ℝ}
    (hdep : ∀ k, DependsOn (h k) (S k : Set ι))
    (hτ : ∀ i, ∑ k with i ∈ S k, w k ≤ τ)
    {T : Finset ι} (hTne : T ≠ ∅) :
    let P : (∀ i, α i) → ℝ := fun x => ∑ k, w k * h k x
    ∑ x, (pi μ x).toReal * anovaTerm μ P T x ^ 2 ≤
      τ * ∑ k, w k * ∑ x, (pi μ x).toReal * anovaTerm μ (h k) T x ^ 2 := by
  intro P
  obtain ⟨iT, hiT⟩ := Finset.ne_empty_iff_nonempty.mp hTne
  have hP_eq (x : ∀ i, α i) :
      anovaTerm μ P T x =
        ∑ k, (if T ⊆ S k then Real.sqrt (w k) else 0) *
          (Real.sqrt (w k) * anovaTerm μ (h k) T x) := by
    dsimp only [P]
    rw [anovaTerm_sum_mul]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : T ⊆ S k
    · simp only [hk, ↓reduceIte, ← mul_assoc, Real.mul_self_sqrt (hw0 k)]
    · simp only [hk, ↓reduceIte, zero_mul]
      rw [anovaTerm_eq_zero_of_dependsOn μ (hdep k) hk x, mul_zero]
  have hcs (x : ∀ i, α i) :
      anovaTerm μ P T x ^ 2 ≤ τ * ∑ k, w k * anovaTerm μ (h k) T x ^ 2 := by
    rw [hP_eq x]
    have hsq := sum_mul_sq_le_sq_mul_sq univ
      (fun k => if T ⊆ S k then Real.sqrt (w k) else 0)
      (fun k => Real.sqrt (w k) * anovaTerm μ (h k) T x)
    have hleft : ∑ k, (if T ⊆ S k then Real.sqrt (w k) else 0) ^ 2 ≤ τ := by
      calc ∑ k, (if T ⊆ S k then Real.sqrt (w k) else 0) ^ 2
          = ∑ k with T ⊆ S k, w k := by
              rw [sum_filter]
              refine sum_congr rfl fun k _ => ?_
              split_ifs
              · exact Real.sq_sqrt (hw0 k)
              · ring
        _ ≤ ∑ k with iT ∈ S k, w k :=
              sum_le_sum_of_subset_of_nonneg (fun k hk =>
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2 hiT⟩)
                fun k _ _ => hw0 k
        _ ≤ τ := hτ iT
    have hright : ∑ k, (Real.sqrt (w k) * anovaTerm μ (h k) T x) ^ 2 =
        ∑ k, w k * anovaTerm μ (h k) T x ^ 2 :=
      sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hw0 k)]
    have hr0 : 0 ≤ ∑ k, w k * anovaTerm μ (h k) T x ^ 2 :=
      sum_nonneg fun k _ => mul_nonneg (hw0 k) (sq_nonneg _)
    calc (∑ k, (if T ⊆ S k then Real.sqrt (w k) else 0) *
            (Real.sqrt (w k) * anovaTerm μ (h k) T x)) ^ 2
        ≤ (∑ k, (if T ⊆ S k then Real.sqrt (w k) else 0) ^ 2) *
            ∑ k, (Real.sqrt (w k) * anovaTerm μ (h k) T x) ^ 2 := hsq
      _ ≤ τ * ∑ k, w k * anovaTerm μ (h k) T x ^ 2 := by
            rw [hright]
            exact mul_le_mul_of_nonneg_right hleft hr0
  calc ∑ x, (pi μ x).toReal * anovaTerm μ P T x ^ 2
      ≤ ∑ x, (pi μ x).toReal * (τ * ∑ k, w k * anovaTerm μ (h k) T x ^ 2) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcs x) ENNReal.toReal_nonneg
    _ = τ * ∑ k, w k * ∑ x, (pi μ x).toReal * anovaTerm μ (h k) T x ^ 2 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring

/-- **Suffix conditional variance bound** on an arbitrary finite product probability space
`PMF.pi μ`: if `P = ∑ k, w k * h k` is a convex mixture (`w k ≥ 0`, `∑ w k = 1`) of
`[a, b]`-valued functions (`b - a ≤ L`) where `h k` depends only on `S k` and every coordinate `i`
satisfies `∑ k with i ∈ S k, w k ≤ τ` (`0 ≤ τ`), then `Var(P) ≤ L ^ 2 * τ / 4`. -/
theorem variance_juntaMixture_le {κ : Type*} [Fintype κ] (μ : ∀ i, PMF (α i))
    {w : κ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {h : κ → (∀ i, α i) → ℝ} {S : κ → Finset ι} {a b L τ : ℝ} (hτ0 : 0 ≤ τ)
    (hh : ∀ k x, h k x ∈ Set.Icc a b) (hL : b - a ≤ L)
    (hdep : ∀ k, DependsOn (h k) (S k : Set ι))
    (hτ : ∀ i, ∑ k with i ∈ S k, w k ≤ τ) :
    let P : (∀ i, α i) → ℝ := fun x => ∑ k, w k * h k x
    ∑ x, (pi μ x).toReal * (P x - ∑ y, (pi μ y).toReal * P y) ^ 2 ≤ L ^ 2 * τ / 4 := by
  intro P
  rw [variance_eq_sum_anovaTerm_sq]
  calc ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅,
          ∑ x, (pi μ x).toReal * anovaTerm μ P T x ^ 2
      ≤ ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅,
          τ * ∑ k, w k * ∑ x, (pi μ x).toReal * anovaTerm μ (h k) T x ^ 2 :=
          sum_le_sum fun T hT => anovaTerm_mixture_sq_le μ hw0 hdep hτ (mem_filter.mp hT).2
    _ = τ * ∑ k, w k * ∑ T ∈ (univ : Finset ι).powerset with T ≠ ∅,
          ∑ x, (pi μ x).toReal * anovaTerm μ (h k) T x ^ 2 := by
          rw [← mul_sum, sum_comm]
          exact congrArg (τ * ·) (sum_congr rfl fun k _ => (mul_sum _ _ _).symm)
    _ = τ * ∑ k, w k * ∑ x, (pi μ x).toReal *
          (h k x - ∑ y, (pi μ y).toReal * h k y) ^ 2 := by
          refine congrArg (τ * ·) (sum_congr rfl fun k _ => ?_)
          rw [variance_eq_sum_anovaTerm_sq]
    _ ≤ τ * ∑ k, w k * (L ^ 2 / 4) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hτ0
          exact mul_le_mul_of_nonneg_left (variance_le_of_mem_Icc (pi μ) (hh k) hL) (hw0 k)
    _ = L ^ 2 * τ / 4 := by
          rw [← sum_mul, hw1, one_mul]
          ring

/-- Specialization of `variance_juntaMixture_le` to `[-1, 1]`-valued mixtures (`L = 2`), giving
variance at most `τ`. -/
theorem variance_juntaMixture_Icc_neg_one_one_le {κ : Type*} [Fintype κ] (μ : ∀ i, PMF (α i))
    {w : κ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {h : κ → (∀ i, α i) → ℝ} {S : κ → Finset ι} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hh : ∀ k x, h k x ∈ Set.Icc (-1 : ℝ) 1)
    (hdep : ∀ k, DependsOn (h k) (S k : Set ι))
    (hτ : ∀ i, ∑ k with i ∈ S k, w k ≤ τ) :
    let P : (∀ i, α i) → ℝ := fun x => ∑ k, w k * h k x
    ∑ x, (pi μ x).toReal * (P x - ∑ y, (pi μ y).toReal * P y) ^ 2 ≤ τ := by
  have hle := variance_juntaMixture_le μ hw0 hw1 hτ0 hh (L := 2) (by norm_num) hdep hτ
  linarith

end ANOVA

end Cslib.Circuits.Boolean
