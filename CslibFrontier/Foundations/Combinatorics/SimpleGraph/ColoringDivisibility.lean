/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Divisibility of proper vertex colorings by an edge

`SimpleGraph.Coloring` is a proper vertex coloring. If `G` has an edge, those colorings are
equidistributed among the ordered pairs of distinct colors on that edge: a permutation of the
color set carrying one ordered pair to another is a bijection of fibers. Consequently
`Fintype.card α * (Fintype.card α - 1)` divides `Fintype.card (G.Coloring α)`. When fewer than
two colors are available an edge admits no proper coloring, the count is `0`, and every natural
number divides `0`.

This counting statement is original. It is the divisibility form of the fiber decomposition a
reader of `SimpleGraph.Coloring` would use to count proper vertex colorings of a graph with an
edge; it is not an edge-coloring theorem.

## Main results

* `SimpleGraph.mul_sub_dvd_card_coloring`: for a finite color set `α`,
  `Fintype.card α * (Fintype.card α - 1)` divides the number of proper vertex colorings
  `G.Coloring α` whenever `G` has an edge.
* `SimpleGraph.mul_sub_dvd_card_coloring_fin`: the same divisibility for `α = Fin k`,
  with the factor written `k * (k - 1)`.
-/

public section

namespace SimpleGraph

variable {V α : Type*} {G : SimpleGraph V}

private def recolor (σ : α ≃ α) (C : G.Coloring α) : G.Coloring α :=
  Coloring.mk (fun x => σ (C x)) fun {_ _} h => σ.injective.ne (C.valid h)

private lemma recolor_apply (σ : α ≃ α) (C : G.Coloring α) (x : V) :
    recolor σ C x = σ (C x) := rfl

private lemma recolor_symm (σ : α ≃ α) (C : G.Coloring α) :
    recolor σ.symm (recolor σ C) = C := by
  ext x
  simp [recolor_apply]

/-- Swap colors so that the ordered pair `(a, b)` is sent to `(c, d)`. -/
private def colorPerm [DecidableEq α] (a b c d : α) : α ≃ α :=
  (Equiv.swap a c).trans (Equiv.swap ((Equiv.swap a c) b) d)

private lemma colorPerm_right [DecidableEq α] (a b c d : α) : colorPerm a b c d b = d := by
  simp [colorPerm, Equiv.trans_apply, Equiv.swap_apply_left]

private lemma swap_ne_right [DecidableEq α] {a b c : α} (hab : a ≠ b) :
    Equiv.swap a c b ≠ c := by
  simpa [Equiv.swap_apply_left] using (Equiv.swap a c).injective.ne hab.symm

private lemma colorPerm_left [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    colorPerm a b c d a = c := by
  have hfix : Equiv.swap ((Equiv.swap a c) b) d c = c :=
    Equiv.swap_apply_of_ne_of_ne (swap_ne_right hab).symm hcd
  simpa [colorPerm, Equiv.trans_apply, Equiv.swap_apply_left] using hfix

private def pairFiber (u v : V) (p q : α) :=
  {C : G.Coloring α // C u = p ∧ C v = q}

private def pairFiberEquiv [DecidableEq α] {u v : V} {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    pairFiber (G := G) u v a b ≃ pairFiber (G := G) u v c d :=
  let σ := colorPerm a b c d
  { toFun := fun C => ⟨recolor σ C.val, by
      refine ⟨?_, ?_⟩
      · rw [recolor_apply, C.property.left, colorPerm_left hab hcd]
      · rw [recolor_apply, C.property.right, colorPerm_right]⟩
    invFun := fun C => ⟨recolor σ.symm C.val, by
      refine ⟨?_, ?_⟩
      · rw [recolor_apply, C.property.left, ← colorPerm_left hab hcd, Equiv.symm_apply_apply]
      · rw [recolor_apply, C.property.right, ← colorPerm_right a b c d, Equiv.symm_apply_apply]⟩
    left_inv := fun C => Subtype.ext (recolor_symm σ C.val)
    right_inv := fun C => Subtype.ext (recolor_symm σ.symm C.val) }

/-- The off-diagonal of a finite color set, counted by `Finset.offDiag_card`. -/
private lemma card_offDiag [Fintype α] [DecidableEq α] :
    Fintype.card {p : α × α // p.1 ≠ p.2} =
      Fintype.card α * (Fintype.card α - 1) := by
  classical
  let e : {p : α × α // p.1 ≠ p.2} ≃ {p // p ∈ (Finset.univ : Finset α).offDiag} :=
    { toFun := fun p => ⟨p.val, by simp [Finset.mem_offDiag, p.property]⟩
      invFun := fun p => ⟨p.val, by
        have := p.property
        simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at this
        exact this⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ]
  exact (Nat.mul_sub_one _ _).symm

private def fiberToPair {u v : V}
    {φ : G.Coloring α → {p : α × α // p.1 ≠ p.2}}
    (hφ : ∀ C, (φ C).val = (C u, C v))
    (p : {p : α × α // p.1 ≠ p.2}) :
    {C : G.Coloring α // φ C = p} ≃ pairFiber (G := G) u v p.val.1 p.val.2 where
  toFun C := ⟨C.val, by
    have hval : (C.val u, C.val v) = p.val := by
      rw [← hφ C.val, congrArg Subtype.val C.property]
    exact Prod.ext_iff.mp hval⟩
  invFun C := ⟨C.val, by
    apply Subtype.ext
    rw [hφ C.val]
    exact Prod.ext C.property.1 C.property.2⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext rfl

/-- If `G` has an edge, then `Fintype.card α * (Fintype.card α - 1)` divides the number of
proper vertex colorings `G.Coloring α`.

The fibers of `C ↦ (C u, C v)` over the off-diagonal color pairs are in bijection by permuting
colors, so they have equal size. With fewer than two colors an edge admits no proper coloring,
the count is `0`, and the product divides `0`. -/
theorem mul_sub_dvd_card_coloring {u v : V} [Fintype V] [Fintype α] (huv : G.Adj u v) :
    Fintype.card α * (Fintype.card α - 1) ∣ Fintype.card (G.Coloring α) := by
  classical
  rcases Nat.lt_or_ge (Fintype.card α) 2 with hlt | hge
  · have hsub : Subsingleton α :=
      Fintype.card_le_one_iff_subsingleton.mp (Nat.lt_succ_iff.mp hlt)
    have h0 : Fintype.card (G.Coloring α) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun C => (C.valid huv) (Subsingleton.elim (C u) (C v))⟩
    rw [h0]
    exact dvd_zero _
  · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hge
    let P := {p : α × α // p.1 ≠ p.2}
    let φ : G.Coloring α → P := fun C => ⟨(C u, C v), C.valid huv⟩
    have hφ : ∀ C, (φ C).val = (C u, C v) := fun _ => rfl
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv φ), Fintype.card_sigma]
    let p0 : P := ⟨(a, b), hab⟩
    have hfiber : ∀ p : P, Fintype.card {C // φ C = p} = Fintype.card {C // φ C = p0} := by
      intro p
      exact Fintype.card_congr
        (((fiberToPair hφ p).trans (pairFiberEquiv p.property p0.property)).trans
          (fiberToPair hφ p0).symm)
    rw [Finset.sum_congr rfl fun p _ => hfiber p, Finset.sum_const, Finset.card_univ,
      card_offDiag]
    exact dvd_mul_right _ _

/-- If `G` has an edge, then `k * (k - 1)` divides the number of proper vertex colorings by
`Fin k`. This is `mul_sub_dvd_card_coloring` for `α = Fin k`. -/
theorem mul_sub_dvd_card_coloring_fin {u v : V} [Fintype V] (huv : G.Adj u v) (k : ℕ) :
    k * (k - 1) ∣ Fintype.card (G.Coloring (Fin k)) := by
  simpa [Fintype.card_fin] using mul_sub_dvd_card_coloring (α := Fin k) huv

end SimpleGraph
