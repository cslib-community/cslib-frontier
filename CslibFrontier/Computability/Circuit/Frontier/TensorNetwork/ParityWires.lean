/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# A direct product lower bound on internal wires of parity tensors

An open network can have signed entries and arbitrarily many assignments
contributing to a contraction. Across a closed set of vertices the product
of two contractions is preserved by swapping the exterior bits on that set.
Consequently all the bits of each parity check lie in the same component.
Counting ports within each component gives a bound even when many checks
share a component and other components have no exterior wires.

## Main results

* `contraction_mul_swap` is the exchange identity over a commutative semiring.
* `parity_product_wires` charges a whole number of wires for each block, even
  before rounding the total. At arity three the charge is the block length
  minus three.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Finset Function

variable {R I V E J : Type*}

section Swap

variable [Finite I]

section

variable [Finite V] [Finite E] (N : OpenBitNetwork R I V E) (S : Set V)
  [DecidablePred (· ∈ S)]

private theorem tensor_swap (hS : N.edgeCut S = ∅)
    (a b : E → Bool) (x y : I → Bool) (v : V) :
    N.tensor v (fun e => if N.src e ∈ S then a e else b e)
      (fun i => if N.site i ∈ S then x i else y i) =
      if v ∈ S then N.tensor v a x else N.tensor v b y := by
  have he (e) (h : N.src e = v ∨ N.tgt e = v) : N.src e ∈ S ↔ v ∈ S := by
    rcases h with rfl | rfl
    · exact Iff.rfl
    exact N.edgeCut_eq_empty_iff.mp hS e
  split
  · rename_i hv
    rw [N.tensor_congr v _ a (fun e h => ite_eq_left ((he e h).mpr hv))]
    exact N.exterior_congr v a _ _ fun i h => ite_eq_left (h.symm ▸ hv)
  rename_i hv
  rw [N.tensor_congr v _ b (fun e h => ite_eq_right (mt (he e h).mp hv))]
  exact N.exterior_congr v b _ _ fun i h => ite_eq_right (h.symm ▸ hv)

end

variable [CommSemiring R] [Fintype V] [Fintype E] [DecidableEq E]
  (N : OpenBitNetwork R I V E) (S : Set V) [DecidablePred (· ∈ S)]

/-- Swapping the bits in a union of components preserves a product of two contractions.
The proof swaps an entire pair of summands, so cancellation is allowed. -/
theorem contraction_mul_swap (hS : N.edgeCut S = ∅) (x y : I → Bool) :
    N.contraction (fun i => if N.site i ∈ S then x i else y i) *
      N.contraction (fun i => if N.site i ∈ S then y i else x i) =
    N.contraction x * N.contraction y := by
  let g (x : I → Bool) (a : E → Bool) := ∏ v, N.tensor v a x
  let mix (x y : I → Bool) (i : I) := if N.site i ∈ S then x i else y i
  let τ (a : (E → Bool) × (E → Bool)) :=
    ((fun e => if N.src e ∈ S then a.1 e else a.2 e),
     (fun e => if N.src e ∈ S then a.2 e else a.1 e))
  have ht : Involutive τ := by
    intro a
    ext e <;> by_cases h : N.src e ∈ S <;> simp [τ, h]
  have h (u w : I → Bool) :
      N.contraction u * N.contraction w =
        ∑ p : (E → Bool) × (E → Bool), g u p.1 * g w p.2 := by
    simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply,
      sum_mul, mul_sum,
      Fintype.sum_prod_type, g]
    rw [sum_comm]
  rw [h, h, ← Equiv.sum_comp (ht.toPerm τ)
    (fun a => g (mix x y) a.1 * g (mix y x) a.2)]
  refine sum_congr rfl fun p _ => ?_
  change g (mix x y) (τ p).1 * g (mix y x) (τ p).2 = _
  unfold g
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  simp only [mix, τ, tensor_swap N S hS]
  split <;> simp [mul_comm]

end Swap

private theorem count_ports {A : Type*} [Finite A] [Finite V] (site : A → V)
    (W : Set V) [Fintype W] :
    ∑ v ∈ W.toFinset, {a | site a = v}.ncard = {a | site a ∈ W}.ncard := by
  classical
  rw [Set.ncard_eq_sum_ncard_fiberwise (f := site) (s := {a | site a ∈ W})
    (t := W.toFinset) (Set.toFinite _) (fun _ ha => Set.mem_toFinset.mpr ha)]
  refine sum_congr rfl fun v hv => ?_
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ha => ⟨ha.symm ▸ Set.mem_toFinset.mp hv, ha⟩, And.right⟩

private theorem component_ports [Finite I] [Finite V] [Finite E]
    (N : OpenBitNetwork R I V E) {k : ℕ}
    (hk : ∀ v, {e | N.src e = v}.ncard + {e | N.tgt e = v}.ncard +
      {i | N.site i = v}.ncard ≤ k + 2) (v : V) :
    {i | N.site i ∈ N.component v}.ncard ≤
      k * {e | N.src e ∈ N.component v}.ncard + (k + 2) := by
  classical
  let W := N.component v
  let := Fintype.ofFinite W
  have hclosed := N.edgeCut_eq_empty_iff.mp (N.edgeCut_component v)
  have ht : {e | N.tgt e ∈ W} = {e | N.src e ∈ W} :=
    Set.ext fun e => (hclosed e).symm
  have hw : N.touching W = {e | N.src e ∈ W} :=
    Set.ext fun e => or_iff_left_of_imp (hclosed e).mpr
  have hs := sum_le_sum (s := W.toFinset) fun z _ => hk z
  rw [sum_add_distrib, sum_add_distrib, count_ports, count_ports, count_ports, ht,
    sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card'] at hs
  have h := N.ncard_component_le_ncard_touching_add_one v
  rw [hw] at h
  have hh := hs.trans (Nat.mul_le_mul_right (k + 2) h)
  change {i | N.site i ∈ W}.ncard ≤ k * {e | N.src e ∈ W}.ncard + (k + 2)
  nlinarith

variable [CommSemiring R] [NoZeroDivisors R] [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype I] [Finite J] (N : OpenBitNetwork R (J × I) V E)

private theorem same_component_of_parity
    (hp : ∀ x : J × I → Bool, N.contraction x ≠ 0 ↔
      ∀ j, parityOn univ (fun i => x (j, i)) = false)
    (j : J) (a b : I) :
    N.site (j, b) ∈ N.component (N.site (j, a)) := by
  classical
  by_contra hb
  let W := N.component (N.site (j, a))
  have ha : N.site (j, a) ∈ W := N.mem_component_self _
  let z : I → Bool := fun _ => false
  let u := update z a (!(z a))
  let w := update u b (!(u b))
  let x (ji : J × I) := if ji.1 = j then w ji.2 else false
  let y : J × I → Bool := fun _ => false
  have hz : parityOn univ z = false := map_zero (parityOnAddMonoidHom univ)
  have hu : parityOn univ u = true := by
    unfold u
    rw [parityOn_update_not (mem_univ a), hz]
    rfl
  have hw : parityOn univ w = false := by
    unfold w
    rw [parityOn_update_not (mem_univ b), hu]
    rfl
  have hx : N.contraction x ≠ 0 := by
    apply (hp x).mpr
    intro l
    by_cases hl : l = j
    · simpa only [x, ite_eq_left hl] using hw
    simpa only [x, ite_eq_right hl] using hz
  have hy : N.contraction y ≠ 0 := (hp y).mpr fun _ => hz
  have hne := mul_ne_zero hx hy
  rw [← N.contraction_mul_swap W (N.edgeCut_component _) x y] at hne
  have ho := (hp _).mp (left_ne_zero_of_mul hne) j
  have he : (fun i => if N.site (j, i) ∈ W then x (j, i) else y (j, i)) = u := by
    funext i
    by_cases hi : N.site (j, i) ∈ W
    · have hne : i ≠ b := fun e => hb (e ▸ hi)
      simp only [ite_eq_left hi, x, ite_true, w, update_of_ne hne]
    have hne : i ≠ a := fun e => hi (e.symm ▸ ha)
    simp only [ite_eq_right hi, y, u, update_of_ne hne, z]
  rw [he, hu] at ho
  contradiction

private theorem component_charge {k d n t m : ℕ} (hn : k * d + (k + 2) < n)
    (h : t * n ≤ k * m + (k + 2)) : t * (d + 1) ≤ m := by
  by_contra! hlt
  have ht : 1 ≤ t := Nat.pos_of_ne_zero (by intro he; simp [he] at hlt)
  have hn' := Nat.mul_le_mul_left t hn
  have hm := Nat.mul_le_mul_left k hlt
  simp only [Nat.succ_eq_add_one] at hn' hm
  linarith

private theorem total_fibers {A B : Type*} [Finite A] [Fintype B] (f : A → B) :
    ∑ b, {a | f a = b}.ncard = Nat.card A := by
  simpa using (Set.ncard_eq_sum_ncard_fiberwise (s := Set.univ) (f := f)
    (t := univ) Set.finite_univ (fun _ _ => mem_univ _)).symm

/-- **Direct product with per-block rounding.** At arity `k + 2`, if a block
has more than `k * d + (k + 2)` bits, realizing the support of independent even
parity checks costs at least `d + 1` internal wires per block. This applies over
any commutative semiring without zero divisors, including the real numbers. -/
theorem parity_product_wires {k d : ℕ}
    (hk : ∀ v, {e | N.src e = v}.ncard + {e | N.tgt e = v}.ncard +
      {i | N.site i = v}.ncard ≤ k + 2)
    (hn : k * d + (k + 2) < Fintype.card I)
    (hp : ∀ x : J × I → Bool, N.contraction x ≠ 0 ↔
      ∀ j, parityOn univ (fun i => x (j, i)) = false) :
    Nat.card J * (d + 1) ≤ Nat.card E := by
  classical
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  let C := N.toSimpleGraph.ConnectedComponent
  let := Fintype.ofFinite C
  let block (j : J) : C := N.toSimpleGraph.connectedComponentMk (N.site (j, a))
  let edge (e : E) : C := N.toSimpleGraph.connectedComponentMk (N.src e)
  rw [← total_fibers block, ← total_fibers edge, sum_mul]
  refine sum_le_sum fun c _ => ?_
  refine SimpleGraph.ConnectedComponent.ind ?_ c
  intro v
  apply component_charge hn
  have he : {i | N.site i ∈ N.component v} =
      {j | block j = N.toSimpleGraph.connectedComponentMk v} ×ˢ (Set.univ : Set I) := by
    ext ⟨j, i⟩
    have hi := N.mem_component.mp (same_component_of_parity N hp j a i)
    simp only [Set.mem_ofPred_eq, N.mem_component, hi, Set.mem_prod, Set.mem_univ,
      and_true, block]
  have hh := component_ports N hk v
  rw [he, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] at hh
  exact hh

end Cslib.Circuits.Frontier.OpenBitNetwork
