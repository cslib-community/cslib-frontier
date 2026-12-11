/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
import CslibFrontier.Computability.Communication.Nondeterministic.LocalSeparation.Construction
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring

/-!
# The cost of a local budget for Boolean rectangle covers

The local load of an input is the number of rectangles containing it on its own side.
The total cost here is the number of rectangles in the cover of the ones, before taking
logarithms. Overlap is permitted.

## Main results

* `exists_local_cover_separation` gives, for every `k ≥ 128`, a finite nonzero Boolean
  matrix of minimum possible maximum load exactly `k`. Under this constraint the total
  number of rectangles is at least `4^k / k^16` times the unrestricted minimum.

Take a large residue class of the middle level of a Boolean cube, using the sum of the
positions modulo the dimension. This rules out a single exchange. Use these words in the
tree of stages, reserving logarithmically many slots for the stage addresses. Both the
upper estimate on unrestricted cost and the lower estimate on local cost are linear in the
number of layers. Cancelling that factor leaves the size of the code up to polynomial loss.

This is an original finite lower bound. All covers in the conclusion use the library's
`IsCover` predicate, and the comparison is with `coverNumberFun`.
-/

public section

namespace Cslib.Communication.Nondeterministic.LocalCover

open Finset

/-- A residue class of the coordinate sum gives a constant-weight code in which any
two distinct words differ by at least two removals and two insertions. -/
private theorem exists_constant_weight_code {d : ℕ} (hd : 0 < d) (s : ℕ) :
    ∃ C : Finset (Finset (Fin d)), d.choose s ≤ d * C.card ∧
      (∀ S ∈ C, S.card = s) ∧
      ∀ S ∈ C, ∀ T ∈ C, S ≠ T → 2 ≤ (S \ T).card := by
  let : NeZero d := ⟨hd.ne'⟩
  let all := powersetCard s (univ : Finset (Fin d))
  let checksum (S : Finset (Fin d)) := ∑ i ∈ S, i
  let code (b : Fin d) := all.filter fun S => checksum S = b
  obtain ⟨b, _, hb⟩ := exists_max_image univ (fun b => (code b).card) univ_nonempty
  have hw (S) (hS : S ∈ code b) : S.card = s :=
    (mem_powersetCard.mp (mem_filter.mp hS).1).2
  refine ⟨code b, ?_, hw, ?_⟩
  · have bound := card_le_mul_card_image_of_maps_to (s := all) (f := checksum)
      (fun _ _ => mem_univ _) (code b).card hb
    simpa [all, Nat.mul_comm (code b).card] using bound
  intro S hS T hT hne
  by_contra! hsmall
  have hcard := (hw S hS).trans (hw T hT).symm
  have hpos : 0 < (S \ T).card :=
    card_pos.mpr (sdiff_nonempty.mpr fun h => hne (eq_of_subset_of_card_le h hcard.ge))
  have hone : (S \ T).card = 1 := by omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hone
  obtain ⟨j, hj⟩ := card_eq_one.mp ((card_sdiff_comm hcard).symm.trans hone)
  have hsum : checksum S = checksum T := (mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm
  have he := (sum_sdiff_eq_sum_sdiff_iff (s := S) (t := T) (f := id)).mpr hsum
  rw [hi, hj, sum_singleton, sum_singleton] at he
  change i = j at he
  subst j
  have hmem := mem_sdiff.mp (show i ∈ S \ T by rw [hi, mem_singleton])
  exact hmem.2 (mem_sdiff.mp (show i ∈ T \ S by rw [hj, mem_singleton])).1

end Cslib.Communication.Nondeterministic.LocalCover

namespace Cslib.Communication.Nondeterministic.LocalCover

-- Two blocks of log k + 2 bits encode a stage. Each row and column pays twice this length.
private theorem exists_rate_parameters {k : ℕ} (hk : 128 ≤ k) :
    ∃ s ℓ n : ℕ, n + 1 = k ∧ 0 < s ∧ (2 * s) * (2 * s + 1) ≤ 2 ^ ℓ ∧
      s + 2 * ℓ ≤ n ∧
      4 ^ k * (2 * s) * (2 * (2 * (2 * s) + 4 * ℓ + 2 * n + 8 * (2 * s * (2 * s + 1)))) ≤
        k ^ 16 * (2 * s).choose s := by
  let ℓ := (Nat.log 2 k + 2) * 2
  let s := k - (2 * ℓ + 1)
  have hlog := Nat.mul_log_le_add_sq Nat.one_lt_two 8 k
  have hs : 4 ≤ s := by omega
  have heq : s + 2 * ℓ + 1 = k := by omega
  have hsize : 2 * s * (2 * s + 1) ≤ (2 * k) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hwidth : 2 ^ ℓ = (2 ^ Nat.log 2 k * 4) ^ 2 := by
    rw [show ℓ = (Nat.log 2 k + 2) * 2 from rfl, Nat.pow_mul, Nat.pow_add]
  refine ⟨s, ℓ, s + 2 * ℓ, heq, by omega, hsize.trans ?_, le_rfl, ?_⟩
  · have h := Nat.lt_pow_succ_log_self Nat.one_lt_two k
    rw [Nat.pow_succ] at h
    rw [hwidth]
    exact Nat.pow_le_pow_left (by omega) _
  have hbits : 2 ^ ℓ ≤ (k * 4) ^ 2 := by
    rw [hwidth]
    exact Nat.pow_le_pow_left
      (Nat.mul_le_mul_right 4 (Nat.pow_log_le_self 2 (by omega))) _
  have hcost : 2 * (2 * (2 * s) + 4 * ℓ + 2 * (s + 2 * ℓ) + 8 * (2 * s * (2 * s + 1))) ≤
      128 * k ^ 2 := by
    have : k ≤ k ^ 2 := Nat.le_self_pow (by decide) _
    rw [Nat.mul_pow] at hsize
    omega
  have hgap : 4 ^ k = 4 ^ s * (2 ^ ℓ) ^ 4 * 4 := by
    have h : 4 ^ (2 * ℓ) = (2 ^ ℓ) ^ 4 := by
      rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1
      omega
    rw [← heq, Nat.pow_succ, Nat.pow_add, h]
  have hbin : 4 ^ s ≤ k * (2 * s).choose s :=
    (Nat.four_pow_lt_mul_centralBinom s hs).le.trans (Nat.mul_le_mul_right _ (by omega))
  rw [hgap]
  calc
    _ ≤ k * (2 * s).choose s * ((k * 4) ^ 2) ^ 4 * 4 * (2 * k) * (128 * k ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul hbin (Nat.pow_le_pow_left hbits _))) (by omega)) hcost
    _ = 67108864 * k ^ 12 * (2 * s).choose s := by ring
    _ ≤ k ^ 4 * k ^ 12 * (2 * s).choose s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((by decide : 67108864 ≤ 128 ^ 4).trans (Nat.pow_le_pow_left hk _)))
    _ = _ := by rw [← Nat.pow_add]

end Cslib.Communication.Nondeterministic.LocalCover

namespace Cslib.Communication.Nondeterministic

open Finset LocalCover

open Classical in
private theorem isCover_decide_iff {X W : Type} (P : X → X → Prop)
    {C : W → Set X × Set X} :
    IsCover true (fun x y b => decide (P x y) = b) Set.univ Set.univ C ↔
      ∀ x y, P x y ↔ ∃ w, x ∈ (C w).1 ∧ y ∈ (C w).2 := by
  rw [isCover_fun_iff]
  simp only [Set.mem_univ, forall_true_left, decide_eq_true_eq]
  exact ⟨fun ⟨h, g⟩ x y => ⟨g x y, fun ⟨w, hx, hy⟩ => h w x hx y hy⟩,
    fun h => ⟨fun w x hx y hy => (h x y).mpr ⟨w, hx, hy⟩, fun x y => (h x y).mp⟩⟩

private theorem exists_large_layer {k : ℕ} (hk : 128 ≤ k) :
    ∃ (n : ℕ) (D : Layer n), n + 1 = k ∧ Nonempty D.X ∧
      4 ^ k * (2 * Fintype.card D.A + Fintype.card D.T) ≤ k ^ 16 * Fintype.card D.S := by
  obtain ⟨s, ℓ, n, heq, hs, hℓ, hn, hrate⟩ := exists_rate_parameters hk
  obtain ⟨C, hbin, hsize, hdist⟩ := exists_constant_weight_code (show 0 < 2 * s by omega) s
  obtain ⟨D, hDC, hcost⟩ := exists_layer_of_code C hs hsize hdist hℓ hn
  refine ⟨n, D, heq, ?_, ?_⟩
  · have hpos : 0 < 2 * s * C.card := (Nat.choose_pos (show s ≤ 2 * s by omega)).trans_le hbin
    have hDS : 0 < Fintype.card D.S := by
      rw [hDC]
      exact Nat.pos_of_mul_pos_left hpos
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp hDS
    by_contra h
    obtain ⟨f, -⟩ := D.path id id (fun x => (h ⟨x⟩).elim)
    exact h ⟨f z⟩
  · rw [hDC]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * s by omega)
    calc
      _ = 4 ^ k * (2 * s) * (2 * Fintype.card D.A + Fintype.card D.T) := by ring
      _ ≤ 4 ^ k * (2 * s) * (2 * (2 * (2 * s) + 4 * ℓ + 2 * n + 8 * (2 * s * (2 * s + 1)))) :=
        Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hrate
      _ ≤ _ := Nat.mul_le_mul_left (k ^ 16) hbin
      _ = _ := by ring

open Classical in
/-- For each `k ≥ 128` some nonzero Boolean matrix admits a cover of its ones
at local load `k`. Every cover obeying that budget uses it in full on some row
and has at least `4^k / k^16` times as many witnesses as a minimum unrestricted
cover. The inequality is written without division or rounding. -/
theorem exists_local_cover_separation (k : ℕ) (hk : 128 ≤ k) :
    ∃ (X : Type) (_ : Fintype X) (f : X → X → Bool), (∃ x y, f x y = true) ∧
      (∃ (κ : Type) (_ : Fintype κ) (C : κ → Set X × Set X),
        IsCover true (fun x y b => f x y = b) Set.univ Set.univ C ∧
        (∀ x, #{w | x ∈ (C w).1} ≤ k) ∧ (∀ y, #{w | y ∈ (C w).2} ≤ k)) ∧
      ∀ (κ : Type) [Fintype κ] (C : κ → Set X × Set X),
        IsCover true (fun x y b => f x y = b) Set.univ Set.univ C →
        (∀ x, #{w | x ∈ (C w).1} ≤ k) → (∀ y, #{w | y ∈ (C w).2} ≤ k) →
        (∃ x, #{w | x ∈ (C w).1} = k) ∧
          ((4 ^ k : ℕ) : ℕ∞) * coverNumberFun true f Set.univ Set.univ ≤
            ↑(k ^ 16 * Fintype.card κ) := by
  obtain ⟨n, D, rfl, hX, hrate⟩ := exists_large_layer hk
  obtain ⟨L, _, hL, ⟨G⟩⟩ := exists_guard n
  let f := fun i j => decide (edge G D i j)
  refine ⟨L × (D.A ⊕ D.X), inferInstance, f, ?_, ?_, ?_⟩
  · obtain ⟨i⟩ := hL
    obtain ⟨x⟩ := hX
    exact ⟨(i, .inr x), (i, .inr x), by simp [f, edge]⟩
  · obtain ⟨W, _, U, V, hu, hv, hc⟩ := exists_local_cover G D
    refine ⟨W, inferInstance, fun w => ({i | w ∈ U i}, {j | w ∈ V j}),
      (isCover_decide_iff (edge G D)).mpr hc, ?_, ?_⟩
    · intro i
      simpa using hu i
    · intro j
      simpa using hv j
  intro κ _ C hC hu hv
  obtain ⟨hcard, hfull⟩ := card_le_of_local_cover G D
    (fun i => univ.filter fun w => i ∈ (C w).1)
    (fun j => univ.filter fun w => j ∈ (C w).2) hu hv
    (by simpa using (isCover_decide_iff (edge G D)).mp hC)
  refine ⟨hfull, ?_⟩
  obtain ⟨W, _, U, V, hW, hc⟩ := exists_small_cover G D
  have hsmall := IsCover.coverNumberFun_le
    ((isCover_decide_iff (edge G D) (C := fun w => ({i | w ∈ U i}, {j | w ∈ V j}))).mpr hc)
  rw [hW] at hsmall
  have hpos : (0 : ℕ∞) ≤ ↑(4 ^ (n + 1) : ℕ) := zero_le
  refine (mul_le_mul_of_nonneg_left hsmall hpos).trans ?_
  rw [← Nat.cast_mul, Nat.cast_le]
  calc
    _ = Fintype.card L * (4 ^ (n + 1) * (2 * Fintype.card D.A + Fintype.card D.T)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hrate
    _ = (n + 1) ^ 16 * (Fintype.card L * Fintype.card D.S) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

end Cslib.Communication.Nondeterministic
