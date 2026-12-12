/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TrivalentVolume
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.StateTransfer

/-!
# From partial predictions to a joint product

If two predictions get at least one of two answers right, the product of the two
errors is zero. Hence the product of the answers is the sum of each prediction
times the opposite answer, minus the product of the predictions. Each summand
needs at most one exact answer, even if the predictor never says which one it got right.

For a budget of `d` errors we expand over all sets of at most `d` indices. We route the
indices needing exact answers into `d` slots, padding with an input of value one.

## Main definitions

* `OpenBitNetwork.predictionWeight` assigns to each successor state the signed weight
  derived from the predictions, routing, and padding without querying the target.

## Main results

* `OpenBitNetwork.sum_predictionWeight_mul_prod` proves that the same terminal product
  works for all summands, including those routed to the same state.
* `OpenBitNetwork.exists_tensorPower_of_predictionWeight` chains trivalent realizations
  of the explicit weights and terminal product to build a trivalent realization of the
  joint product with exact volume accounting.
* `OpenBitNetwork.minTrivalentVolume_le_of_predictionWeight` bounds the minimum trivalent
  volume of the joint product from those realizations.

These are original finite identities and volume bounds. The transition cost is the volume
of a realization of the explicit weights. Compiling a Boolean circuit for the predictions
and the routing into such a realization is a separate problem.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Finset

section Weights

variable {R : Type*} [CommRing R] {D K X : Type*} [Fintype D] [Fintype K]

open scoped Classical in
/-- Weight assigned to the next state `z` by predictions `p` on inputs `x`. The mask `s`
selects error terms and `t` selects the negative predictions in their expansion.
Only `s \ t` needs exact answers. Any injection `place` on that set works, with no
order requirement. The weight does not query the target function. -/
@[expose] public noncomputable def predictionWeight (pad : X)
    (place : ∀ a : Finset K, #a ≤ Fintype.card D → (↥a ↪ D))
    (p : K → R) (x : K → X) (z : D → X) : R :=
  ∑ s ∈ univ.powerset with #s ≤ Fintype.card D,
    (∏ i ∈ univ \ s, p i) * ∑ t ∈ s.powerset,
      if h : #(s \ t) ≤ Fintype.card D then
        if z = Function.extend (place (s \ t) h) (fun i => x i.val) (fun _ => pad)
        then (-1) ^ #t * ∏ i ∈ t, p i else 0
      else 0

omit [Fintype K] in
private theorem prod_extend_pad (f : X → R) (pad : X) (hf : f pad = 1)
    (x : K → X) (a : Finset K) (e : ↥a ↪ D) :
    ∏ d, f (Function.extend e (fun i => x i.val) (fun _ => pad) d) =
      ∏ i ∈ a, f (x i) := by
  simp only [Function.apply_extend f, Function.comp_def, hf]
  exact (prod_extend_one_of_injective (fun i : a => f (x i.val)) e.injective
    (fun _ => mem_univ _)).trans (prod_coe_sort a (fun i => f (x i)))

/-- Pointwise agreement kills every term with more errors than available slots. -/
private theorem truncated_prod [DecidableEq R] [DecidableEq K] (f p : K → R) (d : ℕ)
    (hp : hammingDist f p ≤ d) :
    (∑ s ∈ univ.powerset with #s ≤ d,
      (∏ i ∈ s, (f i - p i)) * ∏ i ∈ univ \ s, p i) = ∏ i, f i := by
  have h := prod_add (fun i => f i - p i) p univ
  simp only [sub_add_cancel] at h
  rw [h]
  refine sum_subset (filter_subset _ _) fun s hs hlarge => ?_
  apply mul_eq_zero_of_left
  by_contra hn
  have sub : s ⊆ univ.filter (fun i => f i ≠ p i) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun he => hn (prod_eq_zero hi (sub_eq_zero.mpr he))⟩
  exact hlarge (mem_filter.mpr ⟨hs, (card_le_card sub).trans hp⟩)

/-- A weighted sum of products on `D` slots recovers the full product when at most
`Fintype.card D` predictions disagree. The prediction vector may depend on every input. -/
public theorem sum_predictionWeight_mul_prod [DecidableEq R] [DecidableEq D] [Fintype X]
    (f : X → R) (pad : X) (hf : f pad = 1)
    (place : ∀ a : Finset K, #a ≤ Fintype.card D → (↥a ↪ D))
    (p : K → R) (x : K → X) (hp : hammingDist (f ∘ x) p ≤ Fintype.card D) :
    (∑ z : D → X, predictionWeight pad place p x z * ∏ d, f (z d)) =
      ∏ i, f (x i) := by
  classical
  refine Eq.trans ?_ (truncated_prod (f ∘ x) p _ hp)
  unfold predictionWeight
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [mul_comm (∏ i ∈ s, ((f ∘ x) i - p i))]
  refine congrArg (_ * ·) ?_
  simp only [sum_mul]
  rw [sum_comm, prod_sub]
  refine sum_congr rfl fun t _ => ?_
  have hle : #(s \ t) ≤ Fintype.card D := (card_le_card sdiff_subset).trans (mem_filter.mp hs).2
  simp only [dite_eq_left hle, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    prod_extend_pad f pad hf, Function.comp_apply]
  exact mul_right_comm _ _ _

end Weights

section Network

variable {R : Type*} [CommRing R] [DecidableEq R] {D I J V E W F : Type}
  [Fintype D] [Fintype J] [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- A predictor on `D ⊕ J` blocks with at most `|D|` errors lets one transition
process `|J|` fresh blocks. Given trivalent realizations of its weights and the exact
terminal product, chaining `t` transitions and pinning the initial state to `pad`
builds a trivalent realization of the joint product over `Fin t × J × I` with exact
volume accounting. -/
public theorem exists_tensorPower_of_predictionWeight [Finite I]
    (f : (I → Bool) → R) (pad : I → Bool) (hf : f pad = 1)
    (place : ∀ a : Finset (D ⊕ J), #a ≤ Fintype.card D → (↥a ↪ D))
    (predict : (D ⊕ J → I → Bool) → D ⊕ J → R)
    (hp : ∀ u, hammingDist (f ∘ u) (predict u) ≤ Fintype.card D)
    (A : OpenBitNetwork R (D × I ⊕ D × I ⊕ J × I) V E) (B : OpenBitNetwork R (D × I) W F)
    (hA : A.Trivalent) (hB : B.Trivalent)
    (hstep : ∀ v x y,
      let u := Sum.elim (Function.curry v) (Function.curry x)
      A.contraction (Sum.elim y (Sum.elim v x)) =
        predictionWeight pad place (predict u) u (Function.curry y))
    (hterm : ∀ v, B.contraction v = ∏ d, f (fun i => v (d, i))) (t : ℕ) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (_ : DecidableEq G)
      (N : OpenBitNetwork R (Fin t × J × I) U G), N.Trivalent ∧
        N.volume + (t + 1) * Nat.card (D × I) = t * A.volume + B.volume ∧
        ∀ u, N.contraction u = ∏ j : Fin t, ∏ k : J, f (fun i => u (j, k, i)) := by
  classical
  let := Fintype.ofFinite I
  refine exists_tensorPower_of_state_transfer A B hA hB
    (fun x => ∏ k : J, f (fun i => x (k, i))) ?_ (fun z => pad z.2) ?_ t
  · intro v x
    let u := Sum.elim (Function.curry v) (Function.curry x)
    have h := sum_predictionWeight_mul_prod f pad hf place (predict u) u (hp u)
    rw [Fintype.prod_sum_type] at h
    rw [hterm]
    refine Eq.trans ?_ h
    refine Fintype.sum_equiv (Equiv.curry D I Bool) _ _ fun y => ?_
    exact congrArg₂ (· * ·) (hstep v x y) (hterm y)
  · simp [hterm, hf]

/-- A predictor on `D ⊕ J` blocks with at most `|D|` errors lets one transition
process `|J|` fresh blocks. Given trivalent realizations of its weights and the exact
terminal product, any lower bound on the joint volume on the left charges the transition
on the right, with the terminal volume paid only once. -/
public theorem minTrivalentVolume_le_of_predictionWeight [Fintype I]
    (f : (I → Bool) → R) (pad : I → Bool) (hf : f pad = 1)
    (place : ∀ a : Finset (D ⊕ J), #a ≤ Fintype.card D → (↥a ↪ D))
    (predict : (D ⊕ J → I → Bool) → D ⊕ J → R)
    (hp : ∀ u, hammingDist (f ∘ u) (predict u) ≤ Fintype.card D)
    (A : OpenBitNetwork R (D × I ⊕ D × I ⊕ J × I) V E) (B : OpenBitNetwork R (D × I) W F)
    (hA : A.Trivalent) (hB : B.Trivalent)
    (hstep : ∀ v x y,
      let u := Sum.elim (Function.curry v) (Function.curry x)
      A.contraction (Sum.elim y (Sum.elim v x)) =
        predictionWeight pad place (predict u) u (Function.curry y))
    (hterm : ∀ v, B.contraction v = ∏ d, f (fun i => v (d, i))) (t : ℕ) :
    minTrivalentVolume (fun u : Fin t × J × I → Bool =>
      ∏ j : Fin t, ∏ k : J, f (fun i => u (j, k, i))) + (t + 1) * Nat.card (D × I) ≤
        t * A.volume + B.volume := by
  obtain ⟨_, _, _, _, _, N, hn, hv, hN⟩ :=
    exists_tensorPower_of_predictionWeight f pad hf place predict hp A B hA hB hstep hterm t
  have hmin := minTrivalentVolume_le _ N hn hN
  lia

end Network

end Cslib.Circuits.Frontier.OpenBitNetwork
