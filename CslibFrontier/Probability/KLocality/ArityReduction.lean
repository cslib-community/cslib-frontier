/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.KLocality.Energy
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Tactic.NormNum

/-!
# Lowering the order of constraints with one bit each

Record the AND of two distinguished inputs to each constraint. With this bit the
indicator of each value of the pair becomes affine. Multiply that indicator by
the rejection test on the remaining `d` bits, which has degree at most `d`. A
quadratic penalty for an incorrect AND dominates any negative value of the
affine expression.

## Main results

* `localizationComplexity_uniform_pair_le` gives an order-`d + 1` lift for systems
  of constraints on `d + 2` inputs for `d ≥ 1`, even when constraints share inputs.
* `localizationComplexity_uniform_quaternary_le` specializes this to systems of
  four-bit constraints with arbitrary (possibly overlapping) input wiring.
* `localizationComplexity_uniform_four_le` specializes this to four-bit products.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {ι J I : Type*}

private noncomputable def gateCost (a b z : Bool) : ℝ :=
  (bitVal ℝ a + bitVal ℝ b - 2 * bitVal ℝ z) *
    (bitVal ℝ a + bitVal ℝ b - 2 * bitVal ℝ z - 1)

private theorem gateCost_degree (a b z : ι) :
    (fun x : ι → Bool => gateCost (x a) (x b) (x z)) ∈ lowDegree ℝ ι 2 := by
  have hd := Submodule.sub_mem _ (Submodule.add_mem _
    (bitVal_mem_lowDegree (R := ℝ) a) (bitVal_mem_lowDegree b))
    (Submodule.smul_mem _ (2 : ℝ) (bitVal_mem_lowDegree z))
  convert mul_mem_lowDegree hd (Submodule.sub_mem _ hd (const_mem_lowDegree 1 1)) using 1
  funext x
  simp [gateCost]

private noncomputable def pairWeight (u v a b z : Bool) : ℝ :=
  if u then
    if v then bitVal ℝ z else bitVal ℝ a - bitVal ℝ z
  else
    if v then bitVal ℝ b - bitVal ℝ z else 1 - bitVal ℝ a - bitVal ℝ b + bitVal ℝ z

private theorem pairWeight_degree (u v : Bool) (a b z : ι) :
    (fun x : ι → Bool => pairWeight u v (x a) (x b) (x z)) ∈ lowDegree ℝ ι 1 := by
  have ha := bitVal_mem_lowDegree (R := ℝ) a
  have hb := bitVal_mem_lowDegree (R := ℝ) b
  have hz := bitVal_mem_lowDegree (R := ℝ) z
  cases u <;> cases v
  · exact Submodule.add_mem _ (Submodule.sub_mem _ (one_sub_mem_lowDegree ha) hb) hz
  · exact Submodule.sub_mem _ hb hz
  · exact Submodule.sub_mem _ ha hz
  exact hz

private theorem pairWeight_spec (u v a b z d : Bool) :
    let e := gateCost a b z + pairWeight u v a b z * bitVal ℝ d
    0 ≤ e ∧ (e = 0 ↔ z = (a && b) ∧ (u = a → v = b → d = false)) := by
  cases u <;> cases v <;> cases a <;> cases b <;> cases z <;> cases d <;>
    norm_num [gateCost, pairWeight]

variable [Fintype I] [Nonempty I]

private theorem pair_energy (S : (Bool → Bool) → (I → Bool) → Prop)
    (f : Bool → ι) (g : I → ι) (z : ι) :
    ∃ E ∈ lowDegree ℝ ι (1 + Fintype.card I), (∀ x, 0 ≤ E x) ∧ ∀ x, E x = 0 ↔
      S (x ∘ f) (x ∘ g) ∧ x z = (x (f false) && x (f true)) := by
  classical
  let a := f false
  let b := f true
  let row (r : Bool × Bool) (i : Bool) := if i then r.2 else r.1
  let reject (r : Bool × Bool) (y : I → Bool) := decide (¬ S (row r) y)
  have hr (r) : (fun x => bitVal ℝ (reject r (x ∘ g))) ∈ lowDegree ℝ ι (Fintype.card I) :=
    comp_mem_lowDegree (φ := fun x => x ∘ g) (fun i => bitVal_mem_lowDegree (g i))
      (mem_lowDegree_self (fun y => bitVal ℝ (reject r y)))
  have hg := lowDegree_mono (Nat.add_le_add_left (Fintype.card_pos (α := I)) 1)
    (gateCost_degree a b z)
  let E (r : Bool × Bool) (x : ι → Bool) := gateCost (x a) (x b) (x z) +
    pairWeight r.1 r.2 (x a) (x b) (x z) * bitVal ℝ (reject r (x ∘ g))
  have hd (r : Bool × Bool) : E r ∈ lowDegree ℝ ι (1 + Fintype.card I) :=
    Submodule.add_mem _ hg (mul_mem_lowDegree (pairWeight_degree r.1 r.2 a b z) (hr r))
  have he (r : Bool × Bool) (x : ι → Bool) :
      0 ≤ E r x ∧ (E r x = 0 ↔ x z = (x a && x b) ∧
        (r.1 = x a → r.2 = x b → reject r (x ∘ g) = false)) :=
    pairWeight_spec r.1 r.2 (x a) (x b) (x z) (reject r (x ∘ g))
  refine ⟨∑ r, E r, sum_mem_lowDegree _ (fun r _ => hd r), fun x => ?_, fun x => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun r _ => (he r x).1
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun r _ => (he r x).1)]
  have hrow : row (x a, x b) = x ∘ f := by
    funext i
    cases i <;> rfl
  constructor
  · intro h
    obtain ⟨hz, hr'⟩ := (he (x a, x b) x).2.mp (h _ (Finset.mem_univ _))
    exact ⟨by simpa [reject, hrow] using hr' rfl rfl, hz⟩
  rintro ⟨hx, hz⟩ ⟨u, v⟩ _
  refine (he _ x).2.mpr ⟨hz, ?_⟩
  change u = x a → v = x b → _
  rintro rfl rfl
  simp [reject, hrow, hx]

variable [Finite ι] [Fintype J]

/-- For each constraint distinguish two inputs, indexed by `Bool`, and let `I`
index its remaining inputs. If `I` is nonempty, one hidden AND per constraint
lowers the required order by one. The input maps may overlap. -/
theorem localizationComplexity_uniform_pair_le (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : J → Bool → ι) (g : J → I → ι) (S : J → (Bool → Bool) → (I → Bool) → Prop)
    (ha : ∀ x, x ∈ A ↔ ∀ j, S j (x ∘ f j) (x ∘ g j)) :
    localizationComplexity (1 + Fintype.card I) (uniformOfFinset A hA) ≤ Fintype.card J := by
  classical
  let e := Fintype.equivFin J
  let w (x : ι → Bool) (i : Fin (Fintype.card J)) :=
    x (f (e.symm i) false) && x (f (e.symm i) true)
  let l := Sum.inl (α := ι) (β := Fin (Fintype.card J))
  choose E hd hn he using fun j => pair_energy (S j) (l ∘ f j) (l ∘ g j) (.inr (e j))
  apply localizationComplexity_uniform_le_of_graph A hA w
    (sum_mem_lowDegree Finset.univ (fun j _ => hd j))
  · intro x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => hn j x
  intro x y
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j _), ha]
  simp only [Finset.mem_univ, forall_const, he, forall_and]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h
    funext i
    simpa [w, l] using (h (e.symm i)).symm
  rintro rfl j
  simp [w, l]

/-- A uniform law on solutions of any system of four-bit constraints admits an
order-three lift with one hidden bit per constraint. Inputs may overlap. -/
theorem localizationComplexity_uniform_quaternary_le (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : J → Bool × Bool → ι) (S : J → Set (Bool × Bool → Bool))
    (ha : ∀ x, x ∈ A ↔ ∀ j, x ∘ f j ∈ S j) :
    localizationComplexity 3 (uniformOfFinset A hA) ≤ Fintype.card J := by
  let T (j : J) (a b : Bool → Bool) :=
    (fun i : Bool × Bool => if i.1 then b i.2 else a i.2) ∈ S j
  have he (x : ι → Bool) (j : J) :
      T j (x ∘ fun i => f j (false, i)) (x ∘ fun i => f j (true, i)) ↔ x ∘ f j ∈ S j := by
    unfold T
    have hx : (fun i : Bool × Bool => if i.1 then x (f j (true, i.2))
        else x (f j (false, i.2))) = x ∘ f j := by
      funext ⟨i, k⟩
      cases i <;> rfl
    simp only [Function.comp_apply, hx]
  simpa using localizationComplexity_uniform_pair_le A hA
    (fun j i => f j (false, i)) (fun j i => f j (true, i)) T (fun x => by simp only [he, ha])

/-- Every uniform product of four-bit relations costs at most one hidden bit
per block at order three. -/
theorem localizationComplexity_uniform_four_le (A : Finset (J × Bool × Bool → Bool))
    (hA : A.Nonempty) (S : J → Set (Bool × Bool → Bool))
    (ha : ∀ x, x ∈ A ↔ ∀ j, (fun i => x (j, i)) ∈ S j) :
    localizationComplexity 3 (uniformOfFinset A hA) ≤ Fintype.card J :=
  localizationComplexity_uniform_quaternary_le A hA Prod.mk S ha

end Cslib.BitString
