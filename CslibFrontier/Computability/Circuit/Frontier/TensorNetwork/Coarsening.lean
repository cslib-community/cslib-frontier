/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Grouping vertices of an open bit network

Grouping takes the product of the old tables in each group. Coarsening also sums over the
bits on wires internal to each group, leaving a loopless network with exactly the crossing
wires. The exterior tensor is preserved over every commutative semiring. This implements the
partition operation used in the formal release of [OpenAI][OpenAI2026MatrixExponentNineFourths],
module `OAI.LinearAlgebra.MatrixExponent.Diagram.Replacement`, lines 386–409. The released
port cost counts two incidences per internal wire. Here `volume` counts each internal wire once.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

section Group

variable {R I V W E : Type*} [Finite I] [Fintype V] [Finite W] [Finite E] [CommSemiring R]
  (N : OpenBitNetwork R I V E) (g : V → W)

open scoped Classical in
/-- Multiply the old vertex tables in each fiber of `g`, keeping the old internal wires. Wires
whose endpoints now belong to the same group become loops. -/
@[expose] noncomputable def group : OpenBitNetwork R I W E where
  src := g ∘ N.src
  tgt := g ∘ N.tgt
  site := g ∘ N.site
  tensor w α x := ∏ v : {v // g v = w}, N.tensor v.val α x
  tensor_congr w α β h := by
    funext x
    refine Finset.prod_congr rfl fun v _ => congrFun (N.tensor_congr v.val _ _ ?_) x
    exact fun e he => h e (he.imp (fun hs => (congrArg g hs).trans v.prop)
      (fun ht => (congrArg g ht).trans v.prop))
  exterior_congr w α x y h := Finset.prod_congr rfl fun v _ => N.exterior_congr v.val _ _ _
    fun i hi => h i ((congrArg g hi).trans v.prop)

/-- Grouping old vertices preserves the contraction. -/
theorem contraction_group [Fintype W] [Fintype E] [DecidableEq E] (x : I → Bool) :
    (N.group g).contraction x = N.contraction x := by
  classical
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, group]
  exact Finset.sum_congr rfl fun α _ => Fintype.prod_fiberwise g (fun v => N.tensor v α x)

end Group

section Internal

variable {R I V E : Type*} [Finite I] [Finite V] [Fintype E] [CommSemiring R]
  (N : OpenBitNetwork R I V E)

open scoped Classical in
/-- Move each loop to an exterior bit at its unique incident vertex. -/
private noncomputable def exposeLoops :
    OpenBitNetwork R (I ⊕ {e : E // N.src e = N.tgt e}) V {e : E // N.src e ≠ N.tgt e} where
  src e := N.src e
  tgt e := N.tgt e
  site := Sum.elim N.site (fun e => N.src e)
  tensor v α x := N.tensor v
    (fun e => if h : N.src e = N.tgt e then x (.inr ⟨e, h⟩) else α ⟨e, h⟩) (x ∘ Sum.inl)
  tensor_congr v α β h := by
    funext x
    apply congrFun (N.tensor_congr v _ _ ?_)
    intro e he
    by_cases hl : N.src e = N.tgt e
    · simp [hl]
    · simpa only [dite_eq_right hl] using h ⟨e, hl⟩ he
  exterior_congr v α x y h := by
    apply Eq.trans (congrFun (N.tensor_congr v _ _ ?_) (x ∘ Sum.inl))
      (N.exterior_congr v _ _ _ fun i hi => h (.inl i) hi)
    intro e he
    by_cases hl : N.src e = N.tgt e
    · simp only [dite_eq_left hl]
      exact h (.inr ⟨e, hl⟩) (he.elim id (hl.trans ·))
    · simp [hl]

open scoped Classical in
/-- Sum the bit on each self-loop in its incident table. All other wires and exterior sites
stay in place. -/
noncomputable def eraseLoops : OpenBitNetwork R I V {e : E // N.src e ≠ N.tgt e} :=
  (exposeLoops N).cap (Equiv.refl _) (fun _ _ => 1)

@[simp] theorem src_eraseLoops (e : {e : E // N.src e ≠ N.tgt e}) :
    N.eraseLoops.src e = N.src e.val := by
  simp only [eraseLoops, toMultigraph_cap, exposeLoops]

@[simp] theorem tgt_eraseLoops (e : {e : E // N.src e ≠ N.tgt e}) :
    N.eraseLoops.tgt e = N.tgt e.val := by
  simp only [eraseLoops, toMultigraph_cap, exposeLoops]

@[simp] theorem site_eraseLoops (i : I) : N.eraseLoops.site i = N.site i := by
  simp only [eraseLoops, site_cap, exposeLoops, Equiv.refl_apply, Sum.elim_inl]

theorem loopless_eraseLoops : N.eraseLoops.Loopless := by
  intro e
  simpa only [src_eraseLoops, tgt_eraseLoops] using e.property

theorem Trivalent.eraseLoops (hN : N.Trivalent) : N.eraseLoops.Trivalent := by
  intro v
  apply le_trans _ (hN v)
  simp only [src_eraseLoops, tgt_eraseLoops, site_eraseLoops]
  apply Nat.add_le_add_right
  exact Nat.add_le_add
    (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn)
    (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn)

theorem volume_eraseLoops_le : N.eraseLoops.volume ≤ N.volume :=
  Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) _) _

open scoped Classical in
/-- Summing self-loops locally preserves the full exterior tensor. -/
theorem contraction_eraseLoops [Fintype V] [DecidableEq V] [DecidableEq E] (x : I → Bool) :
    N.eraseLoops.contraction x = N.contraction x := by
  classical
  rw [eraseLoops, contraction_cap]
  simp only [Finset.prod_const_one, one_mul, TensorNetwork.contraction, Finset.sum_apply,
    Finset.prod_apply]
  rw [← (Equiv.piEquivPiSubtypeProd (fun e => N.src e = N.tgt e) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr (by ext; simp) fun z _ => ?_
  refine Finset.sum_congr (by ext; simp) fun α _ => ?_
  apply Finset.prod_congr rfl
  intro v _
  dsimp only [exposeLoops, Equiv.refl_symm, Equiv.refl_apply, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  apply congrArg (fun f => N.tensor v f x)
  funext e
  by_cases h : N.src e = N.tgt e <;> simp [Equiv.piEquivPiSubtypeProd_symm_apply, h]

end Internal

section Coarsen

variable {R I V W E : Type*} [Finite I] [Fintype V] [Finite W] [Fintype E] [CommSemiring R]
  (N : OpenBitNetwork R I V E) (g : V → W)

/-- Contract the subnetwork on each fiber of `g` to one table. The surviving wires are exactly
the old edges that cross between two groups. Empty groups contribute the scalar one. -/
@[expose] noncomputable def coarsen : OpenBitNetwork R I W {e : E // g (N.src e) ≠ g (N.tgt e)} :=
  (N.group g).eraseLoops

theorem loopless_coarsen : (N.coarsen g).Loopless :=
  (N.group g).loopless_eraseLoops

open scoped Classical in
/-- Contracting internal wires within each group leaves the exterior tensor unchanged. -/
theorem contraction_coarsen [Fintype W] [DecidableEq W] [DecidableEq E] (x : I → Bool) :
    (N.coarsen g).contraction x = N.contraction x :=
  ((N.group g).contraction_eraseLoops x).trans (N.contraction_group g x)

end Coarsen

end Cslib.Circuits.Frontier.OpenBitNetwork
