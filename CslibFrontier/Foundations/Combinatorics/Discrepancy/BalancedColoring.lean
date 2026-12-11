/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced colouring by squared discrepancy

Given finitely many real-valued weight classes `w : I → X → ℝ` on a finite domain `X` and a
nonempty finite set of colours `Z`, greedy colouring with respect to the total squared discrepancy
potential produces a colouring `f : X → Z` in which every class `i` and colour `z` has squared
discrepancy at most the total squared weight `∑ j, ∑ x, (w j x) ^ 2`
(`Cslib.Combinatorics.Discrepancy.balanced_coloring`).

Applying this to the vertex-indicator class and the per-colour edge-load classes of a bipartite
graph yields a colouring of the free endpoints that simultaneously controls the number of vertices
of each colour and the number of edges of each ordered colour pair
(`Cslib.Combinatorics.Discrepancy.bipartite_balanced_coloring`). We also include the elementary
label-multiplicity API (`Cslib.Combinatorics.Discrepancy.multiplicity`,
`Cslib.Combinatorics.Discrepancy.exists_even_labels`).

## Main definitions

* `Cslib.Combinatorics.Discrepancy.multiplicity`: the number of elements receiving a given label.

## Main results

* `Cslib.Combinatorics.Discrepancy.balanced_coloring`: simultaneous squared-discrepancy bound over
  all weight classes and colours.
* `Cslib.Combinatorics.Discrepancy.bipartite_balanced_coloring`: balanced colouring of one side of
  a bipartite graph controlling vertex counts and ordered edge-colour pair counts.
* `Cslib.Combinatorics.Discrepancy.exists_even_labels`: distributing a finite set evenly among
  finitely many labels.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Diagonal.Cuts` (lines 1–246).
-/

public section

namespace Cslib.Combinatorics.Discrepancy

open Finset

section SquaredDiscrepancy

variable {X Z I : Type*} [Fintype Z] [Nonempty Z] [DecidableEq Z]

private noncomputable def dev (s : Finset X) (f : X → Z) (w : X → ℝ) (z : Z) : ℝ :=
  ∑ x ∈ s, ((if f x = z then w x else 0) - w x / Fintype.card Z)

private theorem sum_dev (s : Finset X) (f : X → Z) (w : X → ℝ) :
    ∑ z, dev s f w z = 0 := by
  unfold dev
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  simp [sum_sub_distrib, mul_div_cancel₀, Fintype.card_ne_zero]

private theorem step (d : Z → ℝ) (hd : ∑ z, d z = 0) (u : ℝ) (c : Z) :
    ∑ z, (d z + ((if c = z then u else 0) - u / Fintype.card Z)) ^ 2 ≤
      (∑ z, (d z) ^ 2) + 2 * u * d c + u ^ 2 := by
  let k : ℝ := Fintype.card Z
  have hk : 0 < k := by unfold k; exact_mod_cast Fintype.card_pos (α := Z)
  have expand (z : Z) : (d z + ((if c = z then u else 0) - u / k)) ^ 2 =
      (d z) ^ 2 + (if c = z then 2 * u * d z + u ^ 2 - 2 * u * (u / k) else 0) +
        (u / k) ^ 2 - 2 * (u / k) * d z := by split <;> ring
  change (∑ z, (d z + ((if c = z then u else 0) - u / k)) ^ 2) ≤ _
  simp only [expand, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hd, mul_zero, sub_zero]
  have he : k * (u / k) ^ 2 - 2 * u * (u / k) = -(u ^ 2 / k) := by field_simp; ring
  dsimp only [k] at he hk ⊢
  linarith [div_nonneg (sq_nonneg u) hk.le]

variable [Fintype I]

private theorem energy (w : I → X → ℝ) (s : Finset X) :
    ∃ f : X → Z, ∑ i, ∑ z, (dev s f (w i) z) ^ 2 ≤ ∑ i, ∑ x ∈ s, (w i x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance, by simp [dev]⟩
  | @insert x s hx ih =>
    obtain ⟨f, hf⟩ := ih
    have hsum : ∑ z, (∑ i, 2 * w i x * dev s f (w i) z) ≤ ∑ _z : Z, (0 : ℝ) := by
      rw [sum_comm]
      simp [← mul_sum, sum_dev]
    obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hsum
    let g (y : X) := if y = x then c else f y
    have hg (i : I) (z : Z) : dev (insert x s) g (w i) z =
        dev s f (w i) z + ((if c = z then w i x else 0) - w i x / Fintype.card Z) := by
      unfold dev
      rw [sum_insert hx, add_comm, show g x = c by simp [g]]
      congr 1
      apply sum_congr rfl
      intro y hy
      rw [show g y = f y by simp [g, show y ≠ x by rintro rfl; exact hx hy]]
    refine ⟨g, ?_⟩
    simp only [hg, sum_insert hx]
    have hb := sum_le_sum (s := univ) (fun i _ => step _ (sum_dev s f (w i)) (w i x) c)
    simp only [sum_add_distrib] at hb ⊢
    linarith

/-- Every weight class and colour has squared discrepancy at most the sum of squared weights
across all classes. Weights may have either sign. -/
theorem balanced_coloring [Fintype X] (w : I → X → ℝ) :
    ∃ f : X → Z, ∀ i z,
      ((∑ x, if f x = z then w i x else 0) - (∑ x, w i x) / Fintype.card Z) ^ 2 ≤
        ∑ j, ∑ x, (w j x) ^ 2 := by
  obtain ⟨f, hf⟩ := energy (Z := Z) w univ
  refine ⟨f, fun i z => ?_⟩
  rw [sum_div, ← sum_sub_distrib]
  calc
    _ ≤ ∑ y, (dev univ f (w i) y) ^ 2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ z)
    _ ≤ _ := (single_le_sum (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)).trans hf

end SquaredDiscrepancy

section BipartiteColoring

variable {V E Z : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq Z]

private def load (src : E → V) (col : E → Z) (y : Z) (v : V) : ℝ :=
  Fintype.card {e // src e = v ∧ col e = y}

private theorem load_sum (src : E → V) (col : E → Z) (y : Z) (p : V → Prop) [DecidablePred p] :
    ∑ v, (if p v then load src col y v else 0) = Fintype.card {e // p (src e) ∧ col e = y} := by
  rw [← sum_filter]
  have h := sum_card_fiberwise_eq_card_filter (univ.filter (fun e => col e = y))
    (univ.filter p) src
  simp only [load, Fintype.card_subtype, ← Nat.cast_sum]
  congr 1
  simpa only [filter_filter, mem_filter, mem_univ, true_and, and_comm] using h

private theorem load_total (src : E → V) (col : E → Z) (y : Z) :
    ∑ v, load src col y v = Fintype.card {e // col e = y} := by
  simpa using load_sum src col y (fun _ => True)

private theorem load_sq [Fintype Z] (src : E → V) (col : E → Z) {D : ℕ}
    (hd : ∀ v, Fintype.card {e // src e = v} ≤ D) :
    ∑ y, ∑ v, (load src col y v) ^ 2 ≤ (D : ℝ) * Fintype.card E := by
  calc
    _ ≤ ∑ y, ∑ v, (D : ℝ) * load src col y v := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro v _
      have h := (Fintype.card_subtype_mono (fun e => src e = v ∧ col e = y)
        (fun e => src e = v) (fun _ h => h.1)).trans (hd v)
      rw [pow_two, load]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [← mul_sum, load_total, Fintype.card_subtype, ← Nat.cast_sum]
      rw [sum_card_fiberwise_eq_card_filter]
      simp

private theorem scaled {x y d k m : ℝ} (hm : 0 ≤ m) (hk : 0 < k)
    (h : (x - y / k) ^ 2 ≤ (d + 1) * m) (hsize : (d + 1) * k ^ 4 ≤ m) :
    x * k ^ 2 ≤ y * k + m := by
  have hsq : (x * k ^ 2 - y * k) ^ 2 ≤ m ^ 2 := calc
    _ = (x - y / k) ^ 2 * k ^ 4 := by field_simp
    _ ≤ (d + 1) * m * k ^ 4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((d + 1) * k ^ 4) * m := by ring
    _ ≤ m ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hsize hm
  linarith only [le_of_sq_le_sq hsq hm]

/-- Colour the free endpoints of a bipartite graph, controlling both the number of vertices in
each colour and the number of edges of each ordered colour pair. -/
theorem bipartite_balanced_coloring [Fintype Z] [Nonempty Z] (src : E → V) (col : E → Z)
    {M D : ℕ} (hv : Fintype.card V ≤ M)
    (hd : ∀ v, Fintype.card {e // src e = v} ≤ D)
    (hc : ∀ y, Fintype.card {e // col e = y} * Fintype.card Z ≤ M)
    (hsize : (D + 1) * (Fintype.card Z) ^ 4 ≤ M) :
    ∃ f : V → Z,
      (∀ z, Fintype.card {v // f v = z} * Fintype.card Z ≤ 2 * M) ∧
      (∀ z y, Fintype.card {e // f (src e) = z ∧ col e = y} * (Fintype.card Z) ^ 2 ≤ 2 * M) := by
  have hk : 0 < Fintype.card Z := Fintype.card_pos
  have he : Fintype.card E ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      Fintype.card E * Fintype.card Z
          = (∑ y : Z, Fintype.card {e // col e = y}) * Fintype.card Z := by
            congr 1
            simp only [Fintype.card_subtype]
            rw [sum_card_fiberwise_eq_card_filter]
            simp
      _ = ∑ y : Z, Fintype.card {e // col e = y} * Fintype.card Z := sum_mul ..
      _ ≤ ∑ _y : Z, M := sum_le_sum fun y _ => hc y
      _ = M * Fintype.card Z := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  let w : Option Z → V → ℝ
    | none, _ => 1
    | some y, v => load src col y v
  have hsq : ∑ i, ∑ v, (w i v) ^ 2 ≤ ((D : ℝ) + 1) * M := by
    rw [Fintype.sum_option]
    simp only [w, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
    calc
      _ ≤ (Fintype.card V : ℝ) + D * Fintype.card E := add_le_add_right (load_sq src col hd) _
      _ ≤ (M : ℝ) + D * M := by gcongr
      _ = _ := by ring
  obtain ⟨f, hf⟩ := balanced_coloring (Z := Z) w
  have h (i : Option Z) (z : Z) :
      (∑ v, if f v = z then w i v else 0) * (Fintype.card Z : ℝ) ^ 2 ≤
        (∑ v, w i v) * Fintype.card Z + M :=
    scaled (by positivity) (by exact_mod_cast hk) ((hf i z).trans hsq) (by exact_mod_cast hsize)
  refine ⟨f, ?_, ?_⟩
  · intro z
    have hh := h none z
    simp only [w, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype] at hh
    have hh' : Fintype.card {v // f v = z} * (Fintype.card Z) ^ 2 ≤
        Fintype.card V * Fintype.card Z + M := by exact_mod_cast hh
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [mul_assoc, ← pow_two]
    exact hh'.trans (by nlinarith)
  · intro z y
    have hh := h (some y) z
    simp only [w, load_sum, load_total] at hh
    have hh' : Fintype.card {e // f (src e) = z ∧ col e = y} * (Fintype.card Z) ^ 2 ≤
        Fintype.card {e // col e = y} * Fintype.card Z + M := by exact_mod_cast hh
    have := hc y
    omega

end BipartiteColoring

section LabelMultiplicity

variable {A B Z : Type*} [Fintype A] [Fintype B] [DecidableEq Z]

/-- The number of sites carrying the specified label. -/
@[expose] def multiplicity (f : A → Z) (z : Z) : ℕ := Fintype.card {a // f a = z}

/-- Label multiplicity splits additively across a disjoint union. -/
theorem multiplicity_sum (f : A ⊕ B → Z) (z : Z) :
    multiplicity f z = multiplicity (f ∘ Sum.inl) z + multiplicity (f ∘ Sum.inr) z := by
  unfold multiplicity
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  rfl

/-- Label multiplicity of `Sum.elim f g` is the sum of the multiplicities of `f` and `g`. -/
theorem multiplicity_elim (f : A → Z) (g : B → Z) (z : Z) :
    multiplicity (Sum.elim f g) z = multiplicity f z + multiplicity g z :=
  multiplicity_sum _ z

/-- Any finite set can be labelled by a nonempty finite label set `Z` so that each label appears
at most `(Fintype.card A) / (Fintype.card Z) + 1` times. -/
theorem exists_even_labels [Fintype Z] [Nonempty Z] :
    ∃ f : A → Z, ∀ z, multiplicity f z * Fintype.card Z ≤ Fintype.card A + Fintype.card Z := by
  let r := Fintype.card Z
  let n := Fintype.card A
  let m := n / r + 1
  have h : n ≤ r * m ∧ r * m ≤ n + r := by
    have : n % r < r := Nat.mod_lt n (Fintype.card_pos (α := Z))
    have := Nat.mod_add_div n r
    simp only [m, Nat.mul_add, mul_one]
    omega
  obtain ⟨e⟩ : Nonempty (A ↪ Z × Fin m) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact h.1)
  refine ⟨fun x => (e x).1, fun z => ?_⟩
  have hinj : Function.Injective (fun x : {x // (e x).1 = z} => (e x.val).2) :=
    fun x y he => Subtype.ext (e.injective (Prod.ext (x.property.trans y.property.symm) he))
  have hm := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hm
  exact (Nat.mul_le_mul_right r hm).trans (by rw [mul_comm]; exact h.2)

end LabelMultiplicity

end Cslib.Combinatorics.Discrepancy
