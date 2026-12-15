/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.GramVectors

/-!
# Supported conditional integer weights for local Gram vectors

The moments of a joint witness give vectors with consistent marginals on every
small set of variables. Each nonzero vector indexes a family of signed integer
marginals pinned to its pattern, supported where the vectors are nonzero.

## Main results

* `Joint.strong` realizes joint support by Euclidean vectors and signed weights.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type} [Fintype I] {d n : ℕ} {H : I → Finset J}
    {F : Set (Pattern I d)} {a : Pattern I d} {g : Pair I d → ℤ}

open scoped Classical in
omit [Fintype I] in
/-- A pattern representing the assignment on `S`. Coordinates outside `S` are ignored. -/
@[expose] public noncomputable def onScope (S : Finset I) (hs : #S ≤ d) (b : S → Bool) :
    Pattern I d :=
  ⟨S, hs, fun i => if h : i ∈ S then b ⟨i, h⟩ else false⟩

open scoped Classical in
omit [Fintype I] in
/-- Projection from every larger scope up to the width bound. This also equates
pattern representatives differing only off their scope. -/
@[expose] public def Marginals {A : Type} [AddCommMonoid A] (f : Pattern I d → A) :=
  ∀ (i : Pattern I d) (S : Finset I) (hs : #S ≤ d), i.vars ⊆ S →
    f i = ∑ b : S → Bool, if matchesOn i (onScope S hs b).bits then f (onScope S hs b) else 0

open scoped Classical in
/-- A local Euclidean-vector and signed-integer-marginal condition at width `d`.
It is modeled on vector formulations of SDP plus affine integer relaxations but is
stated directly here; it is not claimed to match a published definition.

The vectors have consistent marginals, the empty pattern has a unit vector, and
vectors of patterns that disagree on a shared variable are orthogonal. A nonzero
vector sits on a pattern that satisfies every exact-one row whose variables it
contains, so rows enter only when `#(incidentAt H l) ≤ d` (for `Cubic` instances,
when `d ≥ 3`). Nonnegative inner products and consistency on unions wider than `d`
are not required. Each nonzero vector at `a` carries signed integer weights `w` with
consistent marginals and total weight one. They are pinned to the indicator of `a`
only on the scope `a.vars` and vanish where the vectors vanish; they need not
vanish on patterns incompatible with `a`. -/
@[expose] public def Strong (H : I → Finset J) (d : ℕ) :=
  ∃ v : Pattern I d → EuclideanSpace ℝ (Pattern I d),
    Marginals v ∧ inner ℝ (v (empty I d)) (v (empty I d)) = 1 ∧
    (∀ i, v i ≠ 0 → Allowed H ∅ (empty I d) i.vars i.bits) ∧
    (∀ i j x, x ∈ i.vars → x ∈ j.vars → i.bits x ≠ j.bits x → inner ℝ (v i) (v j) = 0) ∧
    ∀ a, v a ≠ 0 → ∃ w : Pattern I d → ℤ,
      Marginals w ∧ w (empty I d) = 1 ∧
      (∀ i, i.vars = a.vars → w i = if matchesOn a i.bits then 1 else 0) ∧
      ∀ i, w i ≠ 0 → v i ≠ 0

open scoped Classical in
omit [Fintype I] in
private theorem table_marginal (x : I → Bool) (j : Pattern I d) :
    Marginals (fun i => table x (i, j)) := by
  intro i S hs h
  let b : S → Bool := fun u => x u
  rw [sum_eq_single b]
  · have hb : matchesOn (onScope S hs b) x := by
      intro u hu
      change u ∈ S at hu
      simp [onScope, hu, b]
    have eq : matchesOn i (onScope S hs b).bits ↔ matchesOn i x := by
      unfold matchesOn
      exact forall_congr' fun u => forall_congr' fun hu => by rw [← hb u (h hu)]
    simp only [eq, table, both, hb, true_and]
    by_cases hm : matchesOn i x <;> simp [hm]
  · intro c _ hne
    have hc : ¬ matchesOn (onScope S hs c) x := by
      intro hc
      apply hne
      funext u
      simpa [onScope, u.property, b] using (hc u.val u.property).symm
    simp [table, both, hc]
  · simp

open scoped Classical in
private theorem matrix_marginal (h : Solves H F a n g) (j : Pattern I d) :
    Marginals (fun i => g (i, j)) := by
  intro i S hs hi
  let split (m : Pair I d → ℤ) (b : S → Bool) :=
    if matchesOn i (onScope S hs b).bits then m (onScope S hs b, j) else 0
  let D : (Pair I d → ℤ) →+ ℤ :=
    { toFun m := m (i, j) - ∑ b, split m b
      map_zero' := by simp [split]
      map_add' m m' := by
        have he (b) : split (m + m') b = split m b + split m' b := by
          unfold split
          split <;> simp
        simp only [Pi.add_apply, he, sum_add_distrib, add_sub_add_comm] }
  have le : #(S ∪ j.vars) ≤ 2 * d :=
    (card_union_le _ _).trans (by have := j.small; omega)
  have he := h ⟨D, 0, S ∪ j.vars, le, ?_, ?_⟩
  · exact sub_eq_zero.mp (he.trans (smul_zero _))
  · intro m m' eq
    change m (i, j) - ∑ b, split m b = m' (i, j) - ∑ b, split m' b
    rw [eq (i, j) (union_subset_union hi Subset.rfl)]
    congr 1
    exact sum_congr rfl fun b _ => by
      unfold split
      rw [eq (onScope S hs b, j) Subset.rfl]
  · intro x _
    exact sub_eq_zero.mpr (table_marginal x j i S hs hi)

open scoped Classical in
private theorem vector_marginal {v : Pattern I d → EuclideanSpace ℝ (Pattern I d)}
    (h : ∀ j, Marginals (fun i => inner ℝ (v i) (v j))) : Marginals v := by
  intro i S hs hi
  let w (b : S → Bool) :=
    if matchesOn i (onScope S hs b).bits then v (onScope S hs b) else 0
  have he (j) : inner ℝ (v i - ∑ b, w b) (v j) = 0 := by
    rw [inner_sub_left, sum_inner, sub_eq_zero]
    refine (h j i S hs hi).trans ?_
    exact sum_congr rfl fun b _ => by unfold w; split <;> simp
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change inner ℝ (v i - ∑ b, w b) (v i - ∑ b, w b) = 0
  rw [inner_sub_right, he, inner_sum]
  have z (b) : inner ℝ (v i - ∑ b, w b) (w b) = 0 := by
    conv => lhs; rhs; unfold w
    split
    · exact he _
    · exact inner_zero_right _
  simp only [z, sum_const_zero, sub_zero]

open scoped Classical in
private theorem signed_marginal (h : Solves H F a 1 g) :
    Marginals (fun i => g (i, i)) ∧ g (empty I d, empty I d) = 1 ∧
      ∀ i, i.vars = a.vars → g (i, i) = if matchesOn a i.bits then 1 else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have eq : (fun i => g (i, i)) = fun i => g (i, a) :=
      funext fun i => (h.anchor i).trans (h.symm a i)
    rw [eq]
    exact matrix_marginal h _
  · simpa using (h.forget (F' := ∅) (Set.empty_subset F)).normalize
  · intro i he
    have eq (x) (hx : Allowed H F a (scope (i, i)) x) :
        table x (i, i) = if matchesOn a i.bits then 1 else 0 := by
      have hm : matchesOn i x ↔ matchesOn a i.bits := by
        unfold matchesOn
        rw [he]
        exact forall_congr' fun u => forall_congr' fun hu => by rw [hx.1 u hu, eq_comm]
      simp only [table, both, hm, and_self]
    simpa using h.spec (i, i) _ eq

open scoped Classical in
private theorem vectors (hp : Positive (fun i j => g (i, j)))
    (h : Solves H F a n g) :
    ∃ v : Pattern I d → EuclideanSpace ℝ (Pattern I d), Marginals v ∧
      ∀ i j, inner ℝ (v i) (v j) = (g (i, j) : ℝ) / n := by
  let B (i j : Pattern I d) : ℝ := (g (i, j) : ℝ) / n
  have symm (i j) : B i j = B j i := by unfold B; rw [h.symm]
  have pos (x : Pattern I d → ℝ) : 0 ≤ ∑ i, ∑ j, x i * x j * B i j := by
    simp only [B, ← mul_div_assoc, ← sum_div]
    exact div_nonneg (hp x) (Nat.cast_nonneg _)
  obtain ⟨v, hv⟩ := Cslib.exists_gram_vectors B symm pos
  refine ⟨v, vector_marginal ?_, fun i j => (hv i j).symm⟩
  intro j i S hs hi
  simp only [← hv, B]
  have eq := matrix_marginal h j i S hs hi
  dsimp only at eq
  rw [eq, Int.cast_sum, sum_div]
  exact sum_congr rfl fun b _ => by split <;> simp

open scoped Classical in
/-- Original consequence of the joint support conditions, including all
projections and a separate signed integer solution for every supported pin. -/
public theorem Joint.strong (h : Joint H d) : Strong H d := by
  obtain ⟨F, n, G, ⟨hn, hp, _, hG⟩, _, signed⟩ := h
  obtain ⟨v, hm, hv⟩ := vectors hp hG
  have vanish (i) (hz : G (i, i) = 0) : v i = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [hv, hz, Int.cast_zero, zero_div])
  refine ⟨v, hm, ?_, ?_, ?_, ?_⟩
  · rw [hv, hG.normalize, Int.cast_natCast, div_self (by exact_mod_cast hn.ne')]
  · intro i hi
    by_contra hbad
    have hz : G (i, i) = 0 := by
      have he (x) (hx : Allowed H F (empty I d) (scope (i, i)) x) :
          table x (i, i) = 0 := by
        refine ite_eq_right fun hmatch => hbad ⟨by simp [matchesOn, empty], ?_, by simp⟩
        intro l hl hsub
        rw [← hx.2.1 l hl (hsub.trans subset_union_left)]
        unfold tally
        exact congrArg Finset.card (filter_congr fun j hj => by rw [hmatch.1 j (hsub hj)])
      simpa using hG.spec (i, i) 0 he
    exact hi (vanish i hz)
  · intro i j x hi hj hx
    simp [hv, hG.incompatible hi hj hx]
  · intro a ha
    have ha' : a ∉ F := fun hmem => ha (vanish a (hG.zero hmem))
    obtain ⟨z, hz, hz'⟩ := signed a ha'
    obtain ⟨hproj, hmass, hpin⟩ := signed_marginal hz
    refine ⟨fun i => z (i, i), hproj, hmass, hpin, ?_⟩
    intro i hi hzero
    have pos : 0 < (G (a, i) : ℝ) / n :=
      div_pos (by exact_mod_cast hz' i hi) (by exact_mod_cast hn)
    rw [← hv, hzero, inner_zero_right] at pos
    exact lt_irrefl _ pos

end Cslib.Logic.PL.CoupledFlow
