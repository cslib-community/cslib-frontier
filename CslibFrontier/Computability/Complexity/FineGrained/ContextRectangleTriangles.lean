/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import Mathlib.Data.Finset.Lattice.Fold
import CslibFrontier.Foundations.Combinatorics.ContextRectangles

/-!
# Three-block context rectangles as triangle tensor contractions

On three input blocks `x : Fin 3 → U`, suppose each test `i` selects two distinct coordinates
`a i ≠ b i` in `Fin 3` and uses the remaining coordinate `-(a i + b i)` as its context. At fixed
context, an unambiguous family of rectangles `Q i z` describes the accepting pairs on
`(x (a i), x (b i))`.

Applying `Cslib.exists_sum_eq_context_rectangles` splits the face-weighted solution sum into a
bounded exception set `E` and a sum over label vectors `t`. For each label vector `t`, every
selected rectangle side omits one coordinate—the left side omits `b i` and the right side omits
`a i`—so all rectangle tests fold directly into the three vertices of a triangle
`Cslib.Circuits.Frontier.TensorNetwork`.

## Main definitions

* `Cslib.Complexity.contextRectangleTriangle`: a three-edge triangle tensor network whose vertex
  `v` multiplies its face weight by the `0`–`1` indicator of all rectangle-side checks incident
  to `v`.

## Main results

* `Cslib.Complexity.exists_sum_eq_context_triangle_contractions`: original finite counting
  reduction decomposing face-weighted three-block counts into a bounded exception set plus a sum
  of triangle tensor contractions.
-/

namespace Cslib.Complexity

open Finset Cslib.Circuits.Frontier

/-- A triangle tensor network with edge `e` opposite vertex `e`. Each test `i` reads the
context coordinate `-(a i + b i)` and the distinct symbol pair `(a i, b i)` in `Fin 3`.
Vertex `b i` enforces the left side of the selected rectangle `T i (x (-(a i + b i))) (t i)`,
vertex `a i` enforces the right side, and each vertex multiplies its face weight `weight v` by
the `0`–`1` indicator of its incident checks. -/
@[expose] public def contextRectangleTriangle {I U R : Type*} [Fintype I] [DecidableEq U] [Zero R]
    (a b : I → Fin 3) (hab : ∀ i, a i ≠ b i) {k : I → ℕ}
    (T : ∀ i, U → Fin (k i) → Finset U × Finset U)
    (weight : ∀ v : Fin 3, (↑({v}ᶜ : Set (Fin 3)) → U) → R)
    (t : ∀ i, Fin (k i)) :
    TensorNetwork R U (Fin 3) (Fin 3) where
  src e := e + 1
  tgt e := e + 2
  tensor v x :=
    if (∀ i, b i = v → x (a i) ∈ (T i (x (-(a i + b i))) (t i)).1) ∧
       (∀ i, a i = v → x (b i) ∈ (T i (x (-(a i + b i))) (t i)).2)
    then weight v (fun e => x e) else 0
  tensor_congr v x y h := by
    have hinc : ∀ e : Fin 3, e ≠ v → x e = y e := fun e he =>
      h e ((by decide : ∀ e v : Fin 3, e ≠ v → e + 1 = v ∨ e + 2 = v) e v he)
    have hctx : ∀ p q : Fin 3, p ≠ q → -(p + q) ≠ p ∧ -(p + q) ≠ q := by decide
    have hw : (fun e : ↑({v}ᶜ : Set (Fin 3)) => x e) =
        (fun e : ↑({v}ᶜ : Set (Fin 3)) => y e) :=
      funext fun e => hinc e e.property
    rw [hw]
    refine if_congr (and_congr (forall_congr' fun i => imp_congr_right fun hbi => ?_)
      (forall_congr' fun i => imp_congr_right fun hai => ?_)) rfl rfl
    · subst hbi
      rw [hinc (a i) (hab i), hinc (-(a i + b i)) (hctx (a i) (b i) (hab i)).2]
    · subst hai
      rw [hinc (b i) (hab i).symm, hinc (-(a i + b i)) (hctx (a i) (b i) (hab i)).1]

/-- For three input blocks `x : Fin 3 → U`, suppose each test `i` reads two distinct coordinates
`a i ≠ b i` with context `-(a i + b i)` and admits an unambiguous rectangle family
`Q i (x (-(a i + b i)))` on `(x (a i), x (b i))`. For any local thresholds `w`, the face-weighted
solution sum splits into a bounded exception set `E` and a sum of contractions of
`contextRectangleTriangle`. Both `E` and the labelled rectangles `T` work simultaneously for
every commutative semiring `R` and every choice of face weights (including post-hoc pairwise
constraints). -/
public theorem exists_sum_eq_context_triangle_contractions {I U : Type*}
    [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    (P : I → (Fin 3 → U) → Prop) [∀ i, DecidablePred (P i)]
    (a b : I → Fin 3) (hab : ∀ i, a i ≠ b i)
    (Q : I → U → Finset (Finset U × Finset U))
    (hQ : ∀ i (x : Fin 3 → U),
      #{q ∈ Q i (x (-(a i + b i))) | (x (a i), x (b i)) ∈ q.1 ×ˢ q.2} =
        if P i x then 1 else 0)
    (w : I → U → ℕ) :
    let k := fun i => univ.sup fun z => (∑ q ∈ Q i z, #q.1) / (w i z + 1)
    ∃ (E : Finset (Fin 3 → U)) (T : ∀ i, U → Fin (k i) → Finset U × Finset U),
      (∀ x ∈ E, ∀ i, P i x) ∧
      #E ≤ ∑ i, ∑ z, w i z * ∑ q ∈ Q i z, #q.2 ∧
      (∀ i z j, (T i z j ∈ Q i z ∧ w i z < #(T i z j).1) ∨ T i z j = (∅, ∅)) ∧
      ∀ {R : Type*} [CommSemiring R]
        (weight : ∀ v : Fin 3, (↑({v}ᶜ : Set (Fin 3)) → U) → R),
        (∑ x : Fin 3 → U with ∀ i, P i x, ∏ v, weight v (fun e => x e)) =
          (∑ x ∈ E, ∏ v, weight v (fun e => x e)) +
          ∑ t : ∀ i, Fin (k i),
            (contextRectangleTriangle a b hab T weight t).contraction := by
  intro k
  have hcover : ∀ p q e : Fin 3, p ≠ q → e = p ∨ e = q ∨ e = -(p + q) := by decide
  have hinj : ∀ i, Set.InjOn
      (fun x : Fin 3 → U => (x (-(a i + b i)), (x (a i), x (b i))))
      {x | x ∈ (univ : Finset (Fin 3 → U)) ∧ ∀ j, P j x} := by
    intro i x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hc, ha, hb⟩ := hxy
    funext e
    rcases hcover (a i) (b i) e (hab i) with rfl | rfl | rfl <;> assumption
  obtain ⟨E, T, hEsub, hEcard, hTmem, hsum⟩ :=
    Cslib.exists_sum_eq_context_rectangles (univ : Finset (Fin 3 → U)) P
      (fun i x => x (-(a i + b i))) (fun i x => (x (a i), x (b i))) Q hinj
      (fun i x _ => hQ i x) w
  refine ⟨E, T, fun x hx => (mem_filter.mp (hEsub hx)).2, hEcard, hTmem, fun {R} _ weight => ?_⟩
  rw [hsum (fun x => ∏ v, weight v (fun e => x e))]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [sum_filter, TensorNetwork.contraction]
  refine sum_congr rfl fun x _ => ?_
  have hiff :
      (∀ i, (x (a i), x (b i)) ∈
        (T i (x (-(a i + b i))) (t i)).1 ×ˢ (T i (x (-(a i + b i))) (t i)).2) ↔
      ∀ v : Fin 3,
        (∀ i, b i = v → x (a i) ∈ (T i (x (-(a i + b i))) (t i)).1) ∧
        (∀ i, a i = v → x (b i) ∈ (T i (x (-(a i + b i))) (t i)).2) := by
    simp only [mem_product, forall_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun _ i _ => h1 i, fun _ i _ => h2 i⟩,
      fun ⟨h1, h2⟩ => ⟨fun i => h1 (b i) i rfl, fun i => h2 (a i) i rfl⟩⟩
  by_cases hx : ∀ i, (x (a i), x (b i)) ∈
      (T i (x (-(a i + b i))) (t i)).1 ×ˢ (T i (x (-(a i + b i))) (t i)).2
  · rw [ite_eq_left hx]
    symm
    exact prod_congr rfl fun v _ => ite_eq_left (hiff.mp hx v)
  · rw [ite_eq_right hx]
    obtain ⟨v, hv⟩ := not_forall.mp (mt hiff.mpr hx)
    exact (prod_eq_zero (mem_univ v) (ite_eq_right hv)).symm

end Cslib.Complexity
