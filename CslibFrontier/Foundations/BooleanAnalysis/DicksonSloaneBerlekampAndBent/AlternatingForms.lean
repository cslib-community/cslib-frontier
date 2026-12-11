/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Data.Nat.Choose.Basic

-- Accesses private `ZMod 2`, Walsh, ANF, and polar-form helpers from `Basic`.
import all CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Bilinear Forms on `𝔽₂ⁿ` and Quadratic Fiber Weight Counts

This module establishes the exact cardinality of `RM(2, n)` (`card_boolAlgDeg_le_two`), the
`Prop`-valued `structure` `IsAltSymBilin` characterizing alternating symmetric `𝔽₂`-bilinear forms
on `𝔽₂ⁿ`, their canonical upper-triangular quadratic lifts `quadOfAlt`, and the exact fiber count
`card_fiber_weight_of_alt` of quadratic Boolean functions of non-balanced weight over a fixed
alternating form.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.card_boolAlgDeg_le_two`: the exact cardinality
  `2 ^ (1 + n + n.choose 2)` of the second-order Reed–Muller code `RM(2, n)`.

## Implementation notes

* `IsAltSymBilin` is structured with named fields `add_right`, `symm`, and `self_zero` so
  downstream symplectic counting avoids positional `∧`-projection chains.
* Every alternating bilinear form `B` lifts canonically to the quadratic Boolean function
  `quadOfAlt B x = ∑_{i < j} B(e_i, e_j) x_i x_j` with `quadPolarForm (quadOfAlt B) = B`.
* The fiber `{f | deg(f) ≤ 2, quadPolarForm f = B}` is an affine translate `f₀ + ⟨·, α⟩ + c`, so
  counting codewords of weight `2 ^ (n - 1) ∓ 2 ^ (n - 1 - h)` reduces directly to the flat Walsh
  support of `f₀` from `quadratic_boolWalshSum_spectrum`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Cardinality of `RM(2, n)` and alternating bilinear forms -/

/-- Exact cardinality of the second-order binary Reed–Muller code `RM(2, n)`. -/
theorem card_boolAlgDeg_le_two (n : ℕ) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).card =
      2 ^ (1 + n + n.choose 2) := by
  let S2 : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) => S.card ≤ 2
  -- Partition `S2` by monomial size `0`, `1`, `2`.
  have hS2_card : S2.card = 1 + n + n.choose 2 := by
    have hsplit : S2 = (univ.powersetCard 0 ∪ univ.powersetCard 1) ∪ univ.powersetCard 2 := by
      ext S
      simp only [S2, mem_filter, mem_univ, true_and, mem_union, mem_powersetCard,
        Finset.subset_univ]
      omega
    have hd01 : Disjoint (univ.powersetCard 0 : Finset (Finset (Fin n))) (univ.powersetCard 1) := by
      rw [Finset.disjoint_left]
      intro S h0 h1
      have c0 := (mem_powersetCard.mp h0).2
      have c1 := (mem_powersetCard.mp h1).2
      omega
    have hd012 : Disjoint ((univ.powersetCard 0 : Finset (Finset (Fin n))) ∪ univ.powersetCard 1)
        (univ.powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro S h01 h2
      have c2 := (mem_powersetCard.mp h2).2
      rcases mem_union.mp h01 with h0 | h1
      · have c0 := (mem_powersetCard.mp h0).2
        omega
      · have c1 := (mem_powersetCard.mp h1).2
        omega
    rw [hsplit, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    simp
  -- Functions of degree `≤ 2` biject with coefficient tables `S2 → ZMod 2`.
  have hbij : (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 => boolAlgDeg f ≤ 2).card =
      (univ : Finset (S2 → ZMod 2)).card := by
    refine Finset.card_bij (fun f _ (S : S2) => boolAnfCoeff f S.val) ?_ ?_ ?_
    · intro _ _
      exact mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      have hd₁ : boolAlgDeg f₁ ≤ 2 := (mem_filter.mp hf₁).2
      have hd₂ : boolAlgDeg f₂ ≤ 2 := (mem_filter.mp hf₂).2
      ext x
      rw [anf_expansion f₁ x, anf_expansion f₂ x]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : S.card ≤ 2
      · have hmem : S ∈ S2 := mem_filter.mpr ⟨mem_univ _, hS⟩
        rw [congrFun heq ⟨S, hmem⟩]
      · rw [(boolAlgDeg_le_iff f₁ 2).mp hd₁ S (by omega),
          (boolAlgDeg_le_iff f₂ 2).mp hd₂ S (by omega)]
    · intro c _
      let f : (Fin n → ZMod 2) → ZMod 2 :=
        fun x => ∑ S : Finset (Fin n),
          (if hS : S ∈ S2 then c ⟨S, hS⟩ else 0) * ∏ i ∈ S, x i
      refine ⟨f, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        refine boolAlgDeg_le_of_sum_monomials f (fun S => if hS : S ∈ S2 then c ⟨S, hS⟩ else 0)
          ?_ (fun _ => rfl)
        intro S hS
        have hnot : S ∉ S2 := by
          simp only [S2, mem_filter, mem_univ, true_and, not_le]
          exact hS
        simp [hnot]
      · ext ⟨S, hS⟩
        rw [boolAnfCoeff_unique f (fun T => if hT : T ∈ S2 then c ⟨T, hT⟩ else 0) (fun _ => rfl) S]
        simp [hS]
  rw [hbij, Finset.card_univ, Fintype.card_pi]
  simp [hS2_card]

/-- Predicate characterizing an alternating symmetric `𝔽₂`-bilinear form on `𝔽₂ⁿ`. -/
private structure IsAltSymBilin {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Prop where
  add_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂
  symm : ∀ u v, B u v = B v u
  self_zero : ∀ u, B u u = 0

private instance instDecidableIsAltSymBilin {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) : Decidable (IsAltSymBilin B) :=
  decidable_of_iff
    ((∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂) ∧
     (∀ u v, B u v = B v u) ∧
     (∀ u, B u u = 0))
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem isAltSymBilin_add_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u₁ u₂ v : Fin n → ZMod 2) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by
  rw [hB.symm, hB.add_right, hB.symm v u₁, hB.symm v u₂]

private theorem isAltSymBilin_zero_right {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u : Fin n → ZMod 2) : B u 0 = 0 := by
  have h := hB.add_right u 0 0
  rw [add_zero] at h
  have h' := congrArg (· + B u 0) h
  simp only [zmod2_add_self, zero_add] at h'
  exact h'.symm

private theorem isAltSymBilin_zero_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (v : Fin n → ZMod 2) : B 0 v = 0 := by
  rw [hB.symm]
  exact isAltSymBilin_zero_right hB v

private theorem isAltSymBilin_smul_left {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (c : ZMod 2) (u v : Fin n → ZMod 2) : B (c • u) v = c * B u v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [isAltSymBilin_zero_left hB]
  · simp

private theorem isAltSymBilin_smul_right {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (c : ZMod 2) (u v : Fin n → ZMod 2) : B u (c • v) = c * B u v := by
  rw [hB.symm, isAltSymBilin_smul_left hB, hB.symm]

private theorem isAltSymBilin_sum_left {n : ℕ} {ι : Type*}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (s : Finset ι) (g : ι → Fin n → ZMod 2) (v : Fin n → ZMod 2) :
    B (∑ i ∈ s, g i) v = ∑ i ∈ s, B (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isAltSymBilin_zero_left hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, isAltSymBilin_add_left hB, ih]

private theorem isAltSymBilin_sum_right {n : ℕ} {ι : Type*}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B)
    (u : Fin n → ZMod 2) (s : Finset ι) (g : ι → Fin n → ZMod 2) :
    B u (∑ i ∈ s, g i) = ∑ i ∈ s, B u (g i) := by
  rw [hB.symm, isAltSymBilin_sum_left hB]
  exact sum_congr rfl fun i _ => hB.symm _ _

private def altRad {n : ℕ} {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2}
    (hB : IsAltSymBilin B) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {u | ∀ v, B u v = 0}
  zero_mem' v := isAltSymBilin_zero_left hB v
  add_mem' {u₁ u₂} hu₁ hu₂ v := by rw [isAltSymBilin_add_left hB, hu₁ v, hu₂ v, add_zero]
  smul_mem' c {u} hu v := by rw [isAltSymBilin_smul_left hB, hu v, mul_zero]

private theorem card_submodule_eq_pow_finrank {n : ℕ}
    (S : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ S)] :
    (univ.filter fun u : Fin n → ZMod 2 => u ∈ S).card =
      2 ^ Module.finrank (ZMod 2) S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : S ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) S) → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have h1 : (univ.filter fun u : Fin n → ZMod 2 => u ∈ S).card = Fintype.card S :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e.toEquiv, Fintype.card_pi]
  simp [Fintype.card_fin]

/-! ### Canonical quadratic lift and fiber weight counts -/

private def quadOfAlt {n : ℕ} (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
    B (Pi.single i 1) (Pi.single j 1) * (x i * x j)

private theorem boolAlgDeg_quadOfAlt_le {n : ℕ}
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) :
    boolAlgDeg (quadOfAlt B) ≤ 2 := by
  have hinner : ∀ (s : Finset (Fin n)) (i : Fin n),
      boolAlgDeg (fun x : Fin n → ZMod 2 =>
        ∑ j ∈ s, B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) ≤ 2 := fun s i => by
    induction s using Finset.induction_on with
    | empty => simp [boolAlgDeg_const]
    | @insert j s hj ih =>
      have heq : (fun x : Fin n → ZMod 2 =>
          ∑ k ∈ insert j s, B (Pi.single i 1) (Pi.single k 1) * (x i * x k)) =
          (fun x => B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) +
          (fun x => ∑ k ∈ s, B (Pi.single i 1) (Pi.single k 1) * (x i * x k)) :=
        funext fun _ => Finset.sum_insert hj
      rw [heq]
      refine (boolAlgDeg_add_le _ _).trans (max_le ?_ ih)
      calc boolAlgDeg (fun x => B (Pi.single i 1) (Pi.single j 1) * (x i * x j))
          ≤ boolAlgDeg (fun _ : Fin n → ZMod 2 => B (Pi.single i 1) (Pi.single j 1)) +
              boolAlgDeg (fun x => x i * x j) := boolAlgDeg_mul_le _ _
        _ ≤ 0 + (1 + 1) := Nat.add_le_add (le_of_eq (boolAlgDeg_const _))
            ((boolAlgDeg_mul_le _ _).trans
              (Nat.add_le_add (boolAlgDeg_coord_le_one i) (boolAlgDeg_coord_le_one j)))
        _ = 2 := rfl
  have houter : ∀ s : Finset (Fin n),
      boolAlgDeg (fun x : Fin n → ZMod 2 =>
        ∑ i ∈ s, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
          B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) ≤ 2 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [boolAlgDeg_const]
    | @insert i s hi ih =>
      have heq : (fun x : Fin n → ZMod 2 =>
          ∑ a ∈ insert i s, ∑ j ∈ univ.filter (fun j : Fin n => a < j),
            B (Pi.single a 1) (Pi.single j 1) * (x a * x j)) =
          (fun x => ∑ j ∈ univ.filter (fun j : Fin n => i < j),
            B (Pi.single i 1) (Pi.single j 1) * (x i * x j)) +
          (fun x => ∑ a ∈ s, ∑ j ∈ univ.filter (fun j : Fin n => a < j),
            B (Pi.single a 1) (Pi.single j 1) * (x a * x j)) :=
        funext fun _ => Finset.sum_insert hi
      rw [heq]
      exact (boolAlgDeg_add_le _ _).trans (max_le (hinner _ i) ih)
  exact houter univ

private theorem quadPolarForm_quadOfAlt {n : ℕ}
    {B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2} (hB : IsAltSymBilin B) :
    quadPolarForm (quadOfAlt B) = B := by
  ext u v
  have hpair : ∀ x₁ x₂ y₁ y₂ : ZMod 2,
      (x₁ + y₁) * (x₂ + y₂) + x₁ * x₂ + y₁ * y₂ = x₁ * y₂ + y₁ * x₂ :=
    fun x₁ x₂ y₁ y₂ => by
      fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
  have hpol : quadPolarForm (quadOfAlt B) u v =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j + v i * u j) := by
    unfold quadPolarForm quadOfAlt
    simp only [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    rw [← mul_add, ← mul_add]
    congr 1
    exact hpair (u i) (u j) (v i) (v j)
  rw [hpol]
  -- Expand `B u v` in the standard basis and split into upper (`i < j`) and lower (`j < i`) parts.
  have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hu, hv, isAltSymBilin_sum_left hB]
  have hBexp : (∑ i : Fin n, B (u i • Pi.single i 1) (∑ j : Fin n, v j • Pi.single j 1)) =
      ∑ i : Fin n, ∑ j : Fin n, B (Pi.single i 1) (Pi.single j 1) * (u i * v j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [isAltSymBilin_sum_right hB]
    refine sum_congr rfl fun j _ => ?_
    rw [isAltSymBilin_smul_left hB, isAltSymBilin_smul_right hB]
    ring
  rw [hBexp]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) =
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) +
      (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) := by
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hdisj : Disjoint (univ.filter fun j : Fin n => i < j)
        (univ.filter fun j : Fin n => j < i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hnot
    have hij : i = j := le_antisymm hnot.2 hnot.1
    subst hij
    rw [hB.self_zero, zero_mul]
  rw [hsplit]
  have hswap : (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i),
        B (Pi.single i 1) (Pi.single j 1) * (u i * v j)) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => i < j),
        B (Pi.single i 1) (Pi.single j 1) * (v i * u j) := by
    have h1 : ∀ f : Fin n → Fin n → ZMod 2,
        (∑ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin n => j < i), f i j) =
        ∑ j : Fin n, ∑ i ∈ univ.filter (fun i : Fin n => j < i), f i j := fun f => by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hB.symm (Pi.single j 1) (Pi.single i 1), mul_comm (u j) (v i)]
  rw [hswap]
  sum_ring

private theorem card_fiber_weight_of_alt {n h : ℕ} (hh1 : 1 ≤ h) (hhn : 2 * h ≤ n)
    (B : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) (hB : IsAltSymBilin B)
    (hrad : (univ.filter fun u : Fin n → ZMod 2 => ∀ v, B u v = 0).card = 2 ^ (n - 2 * h)) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
      boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h)).card = 2 ^ (2 * h) ∧
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
      boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)).card = 2 ^ (2 * h) := by
  -- Step 1: Take the canonical lift `f₀ = quadOfAlt B` and extract its flat Walsh spectrum.
  let f₀ := quadOfAlt B
  have hf₀ : boolAlgDeg f₀ ≤ 2 := boolAlgDeg_quadOfAlt_le B
  have hpol₀ : quadPolarForm f₀ = B := quadPolarForm_quadOfAlt hB
  have hfr : Module.finrank (ZMod 2) (polarRadical f₀ hf₀) = n - 2 * h := by
    classical
    have hcard := card_submodule_eq_pow_finrank (polarRadical f₀ hf₀)
    have heq : (univ.filter fun u : Fin n → ZMod 2 => u ∈ polarRadical f₀ hf₀) =
        univ.filter fun u : Fin n → ZMod 2 => ∀ v, B u v = 0 := by
      ext u
      simp only [mem_filter, mem_univ, true_and]
      change (∀ v, quadPolarForm f₀ u v = 0) ↔ ∀ v, B u v = 0
      rw [hpol₀]
    rw [heq, hrad] at hcard
    exact Nat.pow_right_injective (by omega : 1 < 2) hcard.symm
  have hrank : 2 * h + Module.finrank (ZMod 2) (polarRadical f₀ hf₀) = n := by omega
  obtain ⟨_, hS_card, hspec_sq, _⟩ := quadratic_boolWalshSum_spectrum hf₀ hrank
  have hval_pm : ∀ α : Fin n → ZMod 2, boolWalshSum f₀ α ≠ 0 →
      boolWalshSum f₀ α = (2 : ℤ) ^ (n - h) ∨ boolWalshSum f₀ α = -((2 : ℤ) ^ (n - h)) := by
    intro α hne
    have hsq := hspec_sq α hne
    have hexp : (2 : ℤ) ^ (2 * n - 2 * h) = ((2 : ℤ) ^ (n - h)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      omega
    rw [hexp] at hsq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hwt_iff : ∀ f : (Fin n → ZMod 2) → ZMod 2,
      (boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ↔
        boolWalshSum f 0 = (2 : ℤ) ^ (n - h)) ∧
      (boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h) ↔
        boolWalshSum f 0 = -((2 : ℤ) ^ (n - h))) := fun f => by
    have hsub : n - 1 - h = (n - h) - 1 := by omega
    rw [hsub]
    exact ⟨boolHammingWeight_eq_sub_iff_walsh_zero (by omega) (by omega) (by omega) f,
      boolHammingWeight_eq_add_iff_walsh_zero (by omega) (by omega) f⟩
  -- Step 2: Characterize the fiber over `B` as affine translates `f₀ + ⟨·, α⟩ + c`.
  have hfib_iff : ∀ f : (Fin n → ZMod 2) → ZMod 2,
      (boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B) ↔
        ∃ (α : Fin n → ZMod 2) (c : ZMod 2), ∀ x, f x = f₀ x + dotProduct x α + c := fun f => by
    constructor
    · rintro ⟨hf, hpol⟩
      let g : (Fin n → ZMod 2) → ZMod 2 := fun x => f x + f₀ x
      have hg0 : ∀ u v, quadPolarForm g u v = 0 := fun u v => by
        have heq : quadPolarForm f u v = quadPolarForm f₀ u v := by rw [hpol, hpol₀]
        unfold quadPolarForm at heq ⊢
        dsimp only [g]
        calc (f (u + v) + f₀ (u + v)) + (f u + f₀ u) + (f v + f₀ v) + (f 0 + f₀ 0)
            = (f (u + v) + f u + f v + f 0) + (f₀ (u + v) + f₀ u + f₀ v + f₀ 0) := by ring
          _ = 0 := by rw [heq, zmod2_add_self]
      let α : Fin n → ZMod 2 := fun i => g (Pi.single i 1) + g 0
      let c : ZMod 2 := g 0
      have hlin : ∀ u v, g (u + v) + g 0 = (g u + g 0) + (g v + g 0) := fun u v => by
        have h := hg0 u v
        unfold quadPolarForm at h
        apply zmod2_eq_of_add_eq_zero
        calc g (u + v) + g 0 + ((g u + g 0) + (g v + g 0))
            = (g (u + v) + g u + g v + g 0) + (g 0 + g 0) := by ring
          _ = 0 := by rw [h, zmod2_add_self, add_zero]
      have hg_eq : ∀ x, g x + g 0 = dotProduct x α := fun x => by
        have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
          ext k
          simp [Pi.single_apply]
        have hsum_g : ∀ s : Finset (Fin n),
            g (∑ i ∈ s, x i • Pi.single i (1 : ZMod 2)) + g 0 =
              ∑ i ∈ s, x i * α i := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [zmod2_add_self]
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finset.sum_insert hi, hlin, ih]
            congr 1
            rcases zmod2_eq_zero_or_one (x i) with h0 | h1
            · simp [h0, zmod2_add_self]
            · simp [h1, α]
        conv_lhs => rw [hx]
        exact hsum_g univ
      refine ⟨α, c, fun x => ?_⟩
      have hx := hg_eq x
      dsimp only [g, c] at hx ⊢
      apply zmod2_eq_of_add_eq_zero
      calc f x + (f₀ x + dotProduct x α + (f 0 + f₀ 0))
          = (f x + f₀ x + (f 0 + f₀ 0)) + dotProduct x α := by ring
        _ = 0 := by rw [hx, zmod2_add_self]
    · rintro ⟨α, c, hfeq⟩
      have hlin_deg : boolAlgDeg (fun x : Fin n → ZMod 2 => dotProduct x α) ≤ 1 := by
        have hsum : ∀ s : Finset (Fin n),
            boolAlgDeg (fun x : Fin n → ZMod 2 => ∑ i ∈ s, x i * α i) ≤ 1 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [boolAlgDeg_const]
          | @insert i s hi ih =>
            have heq : (fun x : Fin n → ZMod 2 => ∑ j ∈ insert i s, x j * α j) =
                (fun x => x i * α i) + (fun x => ∑ j ∈ s, x j * α j) :=
              funext fun _ => Finset.sum_insert hi
            rw [heq]
            refine (boolAlgDeg_add_le _ _).trans (max_le ?_ ih)
            calc boolAlgDeg (fun x => x i * α i)
                ≤ boolAlgDeg (fun x => x i) + boolAlgDeg (fun _ : Fin n → ZMod 2 => α i) :=
                  boolAlgDeg_mul_le _ _
              _ ≤ 1 + 0 := Nat.add_le_add (boolAlgDeg_coord_le_one i)
                  (le_of_eq (boolAlgDeg_const _))
              _ = 1 := rfl
        exact hsum univ
      have hfun : f = (f₀ + (fun x => dotProduct x α)) + (fun _ => c) := funext hfeq
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact (boolAlgDeg_add_le _ _).trans
          (max_le ((boolAlgDeg_add_le _ _).trans (max_le hf₀ (hlin_deg.trans (by omega))))
            (by
              rw [boolAlgDeg_const]
              exact Nat.zero_le 2))
      · ext u v
        rw [← hpol₀]
        unfold quadPolarForm
        rw [hfeq (u + v), hfeq u, hfeq v, hfeq 0, add_dotProduct, zero_dotProduct]
        have h1 : ∀ a b c₀ : ZMod 2,
            (a + b + c₀) + (a + c₀) + (b + c₀) + (0 + c₀) = 0 := fun a b c₀ => by
          fin_cases a <;> fin_cases b <;> fin_cases c₀ <;> rfl
        have hz := h1 (dotProduct u α) (dotProduct v α) c
        calc (f₀ (u + v) + (dotProduct u α + dotProduct v α) + c) +
              (f₀ u + dotProduct u α + c) + (f₀ v + dotProduct v α + c) + (f₀ 0 + 0 + c)
            = (f₀ (u + v) + f₀ u + f₀ v + f₀ 0) +
              ((dotProduct u α + dotProduct v α + c) + (dotProduct u α + c) +
                (dotProduct v α + c) + (0 + c)) := by ring
          _ = f₀ (u + v) + f₀ u + f₀ v + f₀ 0 := by rw [hz, add_zero]
  -- Step 3: Biject each sign class `boolWalshSum f 0 = ± 2 ^ (n - h)` with the Walsh support
  -- of `f₀`.
  have hwalsh_shift : ∀ (α : Fin n → ZMod 2) (c : ZMod 2),
      boolWalshSum (fun x => f₀ x + dotProduct x α + c) 0 =
        zmod2Sign c * boolWalshSum f₀ α := fun α c => by
    rw [boolWalshSum_eq_sum_sign, boolWalshSum_eq_sum_sign, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [dotProduct_zero, add_zero]
    rw [← zmod2Sign_add, add_comm c]
  have hbij_sign : ∀ s : ℤ, s = 1 ∨ s = -1 →
      (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧
        boolWalshSum f 0 = s * (2 : ℤ) ^ (n - h)).card = 2 ^ (2 * h) := fun s hs => by
    rw [← hS_card]
    symm
    refine Finset.card_bij
      (fun α _ x => f₀ x + dotProduct x α +
        if boolWalshSum f₀ α = s * (2 : ℤ) ^ (n - h) then 0 else 1) ?_ ?_ ?_
    · intro α hα
      have hne : boolWalshSum f₀ α ≠ 0 := (mem_filter.mp hα).2
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · exact ((hfib_iff _).mpr ⟨α, _, fun _ => rfl⟩).1
      · exact ((hfib_iff _).mpr ⟨α, _, fun _ => rfl⟩).2
      · rw [hwalsh_shift]
        rcases hval_pm α hne with hpos | hneg <;> rcases hs with rfl | rfl
        · simp [hpos, zmod2Sign_zero]
        · have hne' : (2 : ℤ) ^ (n - h) ≠ -((2 : ℤ) ^ (n - h)) := by
            have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (n - h) := by positivity
            linarith only [hpos2]
          simp [hpos, hne', zmod2Sign_one]
        · have hne' : -((2 : ℤ) ^ (n - h)) ≠ (2 : ℤ) ^ (n - h) := by
            have hpos2 : (0 : ℤ) < (2 : ℤ) ^ (n - h) := by positivity
            linarith only [hpos2]
          simp [hneg, hne', zmod2Sign_one]
        · simp [hneg, zmod2Sign_zero]
    · intro α₁ _ α₂ _ heq
      have h0 := congrFun heq 0
      simp only [zero_dotProduct, add_zero] at h0
      have hc_eq : (if boolWalshSum f₀ α₁ = s * (2 : ℤ) ^ (n - h) then (0 : ZMod 2) else 1) =
          if boolWalshSum f₀ α₂ = s * (2 : ℤ) ^ (n - h) then 0 else 1 := by
        simpa [zmod2_add_cancel_left] using congrArg (f₀ 0 + ·) h0
      ext i
      have hi := congrFun heq (Pi.single i 1)
      rw [hc_eq] at hi
      have h1 := congrArg (· + if boolWalshSum f₀ α₂ = s * (2 : ℤ) ^ (n - h) then 0 else 1) hi
      simp only [zmod2_add_cancel_right] at h1
      have h2 := congrArg (f₀ (Pi.single i 1) + ·) h1
      simp only [zmod2_add_cancel_left] at h2
      simpa [dotProduct, Pi.single_apply] using h2
    · intro f hf
      rcases (mem_filter.mp hf).2 with ⟨hdeg, hpol, hws⟩
      obtain ⟨α, c, hfeq⟩ := (hfib_iff f).mp ⟨hdeg, hpol⟩
      have hfun : f = fun x => f₀ x + dotProduct x α + c := funext hfeq
      rw [hfun, hwalsh_shift] at hws
      have hne : boolWalshSum f₀ α ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hws
        have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
        exact mul_ne_zero hsne (pow_ne_zero _ (by decide)) hws.symm
      refine ⟨α, mem_filter.mpr ⟨mem_univ _, hne⟩, ?_⟩
      ext x
      rw [hfeq x]
      congr 1
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (n - h) := by positivity
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zmod2Sign_zero, one_mul] at hws
        simp [hws]
      · rw [zmod2Sign_one, neg_one_mul] at hws
        have hne' : boolWalshSum f₀ α ≠ s * (2 : ℤ) ^ (n - h) := by
          rcases hs with rfl | rfl <;> linarith only [hws, h2pos]
        simp [hne']
  constructor
  · have h1 := hbij_sign 1 (Or.inl rfl)
    simp only [one_mul] at h1
    rw [← h1]
    congr 1
    ext f
    simp [hwt_iff f]
  · have h2 := hbij_sign (-1) (Or.inr rfl)
    simp only [neg_one_mul] at h2
    rw [← h2]
    congr 1
    ext f
    simp [hwt_iff f]

end

end Cslib.BooleanAnalysis.DicksonBent
