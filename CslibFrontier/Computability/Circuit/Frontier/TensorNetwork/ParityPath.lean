/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ParityWires
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi

/-!
# Optimal path networks for products of parity checks

Give each block a path of `m` internal edges. At arity `k + 2` each of the
`m + 1` vertices has `k` slots for exterior bits, and each end of the path
has one more. The edge labels have a prescribed parity at each vertex.
Such labels exist exactly when the total parity is even, and then they
are unique. All local tables take values zero and one.

## Main results

* `exists_parity_product` realizes the indicator tensor with the stated
  per-block capacity, including the zero-edge case.
* `parity_product_budget_iff` gives the exact budget for an arbitrary
  number of copies. The lower bound allows all networks of the given arity
  with the required support.
-/

public section

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Finset Function

universe u

variable {m k : ℕ} {I R : Type*} {J : Type u}

private def boundary (a : BitString m) : BitString (m + 1) :=
  Fin.cons false a + Fin.snoc a false

private theorem boundary_even (a : BitString m) : parityOn univ (boundary a) = false := by
  rw [boundary, parityOn_add, parityOn_eq_sum, parityOn_eq_sum, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
    Bool.add_eq_xor, Bool.false_xor, Bool.xor_false, Bool.xor_self]

private theorem boundary_injective : Injective (boundary (m := m)) := by
  intro a b h
  have he (i : Fin (m + 1)) : (Fin.cons false a : BitString (m + 1)) i =
      (Fin.cons false b : BitString (m + 1)) i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have ht := congrFun h i.castSucc
      simp only [boundary, Pi.add_apply, ih, Fin.snoc_castSucc, Bool.add_eq_xor,
        Bool.xor_right_inj] at ht
      simp only [Fin.cons_succ, ht]
  exact funext fun i => by simpa using he i.succ

private theorem exists_boundary (z : BitString (m + 1)) (hz : parityOn univ z = false) :
    ∃ a, boundary a = z := by
  let S := univ.filter fun w : BitString (m + 1) => parityOn univ w = false
  let f (a : BitString m) : ↥S := ⟨boundary a, mem_filter.mpr ⟨mem_univ _, boundary_even a⟩⟩
  have hf : Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h => boundary_injective (congrArg Subtype.val h), ?_⟩
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, S,
      card_filter_parityOn_eq univ_nonempty, Nat.add_sub_cancel]
  obtain ⟨a, ha⟩ := hf.2 ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  exact ⟨a, congrArg Subtype.val ha⟩

private theorem boundary_congr (i : Fin (m + 1)) (a b : BitString m)
    (h : ∀ e : Fin m, e.castSucc = i ∨ e.succ = i → a e = b e) :
    boundary a i = boundary b i := by
  have hl : (Fin.cons false a : BitString (m + 1)) i =
      (Fin.cons false b : BitString (m + 1)) i := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp only [Fin.cons_succ, h j (Or.inr rfl)]
  have hr : (Fin.snoc a false : BitString (m + 1)) i =
      (Fin.snoc b false : BitString (m + 1)) i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simp only [Fin.snoc_castSucc, h j (Or.inl rfl)]
  simp only [boundary, Pi.add_apply, hl, hr]

section Ports

private def exteriorPort : (Fin (m + 1) × Fin k) ⊕ Bool → Fin (m + 1) × (Fin k ⊕ Bool)
  | .inl (i, t) => (i, .inl t)
  | .inr false => (Fin.last m, .inr false)
  | .inr true => (0, .inr true)

private theorem exteriorPort_injective : Injective (exteriorPort (m := m) (k := k)) := by
  rintro (⟨i, t⟩ | _ | _) (⟨j, s⟩ | _ | _) <;> simp [exteriorPort]

variable (e : I ↪ (Fin (m + 1) × Fin k) ⊕ Bool)

private def ports : Fin m ⊕ Fin m ⊕ I → Fin (m + 1) × (Fin k ⊕ Bool) :=
  Sum.elim (fun i => (i.castSucc, .inr false))
    (Sum.elim (fun i => (i.succ, .inr true)) (fun i => exteriorPort (e i)))

private theorem ports_injective : Injective (ports e) := by
  unfold ports
  rw [Sum.elim_injective, Sum.elim_injective]
  refine ⟨fun i j he => Fin.castSucc_injective _ (congrArg Prod.fst he),
    ⟨fun i j he => Fin.succ_injective _ (congrArg Prod.fst he),
      exteriorPort_injective.comp e.injective, ?_⟩, ?_⟩
  · intro i j
    cases e j with
    | inl p => simp [exteriorPort]
    | inr b => cases b <;> simp [exteriorPort]
  rintro i (j | j)
  · simp
  rw [Sum.elim_inr]
  cases e j with
  | inl p => simp [exteriorPort]
  | inr b => cases b <;> simp [exteriorPort, Fin.castSucc_ne_last]

private theorem port_bound [Finite I] [Finite J] (v : J × Fin (m + 1)) :
    {p : J × Fin m | (p.1, p.2.castSucc) = v}.ncard +
    {p : J × Fin m | (p.1, p.2.succ) = v}.ncard +
    {p : J × I | (p.1, (exteriorPort (e p.2)).1) = v}.ncard ≤ k + 2 := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let X := J × (Fin m ⊕ Fin m ⊕ I)
  let A (p : X) := (p.1, (ports e p.2).1)
  let D (p : X) := (ports e p.2).2
  have hd : Set.InjOn D {p | A p = v} := by
    rintro ⟨a, i⟩ ha ⟨b, j⟩ hb he
    have hv := (show A (a, i) = v from ha).trans (show A (b, j) = v from hb).symm
    have hab : a = b := congrArg Prod.fst hv
    have hp : (ports e i).1 = (ports e j).1 := congrArg Prod.snd hv
    exact Prod.ext hab (ports_injective e (Prod.ext hp he))
  have h : {p : X | A p = v}.ncard ≤ k + 2 := by
    apply (Set.ncard_le_ncard_of_injOn (t := Set.univ) D (fun _ _ => Set.mem_univ _) hd).trans
    simp [Nat.card_eq_fintype_card]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter,
    Fintype.sum_prod_type, Fintype.sum_sum_type, sum_add_distrib, X, A, ports,
    Sum.elim_inl, Sum.elim_inr, add_assoc] at h ⊢
  exact h

end Ports

variable [Fintype I]

private def groupParity (s : I → Fin (m + 1)) (x : I → Bool) (i : Fin (m + 1)) : Bool :=
  parityOn (univ.filter fun a => s a = i) x

private theorem groupParity_total (s : I → Fin (m + 1)) (x : I → Bool) :
    parityOn univ (groupParity s x) = parityOn univ x := by
  simp only [groupParity, parityOn_eq_sum, sum_fiberwise]

private def pathNetwork [Finite J] [Zero R] [One R] (s : I → Fin (m + 1)) :
    OpenBitNetwork R (J × I) (J × Fin (m + 1)) (J × Fin m) where
  src p := (p.1, p.2.castSucc)
  tgt p := (p.1, p.2.succ)
  site p := (p.1, s p.2)
  tensor v a x :=
    if boundary (fun i => a (v.1, i)) v.2 =
      groupParity s (fun i => x (v.1, i)) v.2 then 1 else 0
  tensor_congr v a b h := by
    funext x
    have he := boundary_congr v.2 (fun i => a (v.1, i)) (fun i => b (v.1, i))
      fun e h' => h (v.1, e) (h'.imp (Prod.ext rfl) (Prod.ext rfl))
    rw [he]
  exterior_congr v a x y h := by
    have he : groupParity s (fun i => x (v.1, i)) v.2 =
        groupParity s (fun i => y (v.1, i)) v.2 :=
      parityOn_congr fun i hi => h _ (Prod.ext rfl (mem_filter.mp hi).2)
    rw [he]

variable [Fintype J] [DecidableEq J] [CommSemiring R]

private theorem contraction_pathNetwork (s : I → Fin (m + 1)) (x : J × I → Bool) :
    (pathNetwork s (R := R)).contraction x =
      if ∀ j, parityOn univ (fun i => x (j, i)) = false then 1 else 0 := by
  let z (j : J) := groupParity s (fun i => x (j, i))
  let ok (a : J × Fin m → Bool) :=
    ∀ v : J × Fin (m + 1), boundary (fun i => a (v.1, i)) v.2 = z v.1 v.2
  have he (a) : ok a ↔ ∀ j, boundary (fun i => a (j, i)) = z j := by
    exact ⟨fun h j => funext fun i => h (j, i), fun h v => congrFun (h v.1) v.2⟩
  simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply,
    pathNetwork, Fintype.prod_boole]
  split
  · rename_i hx
    choose a ha using fun j => exists_boundary (z j)
      ((groupParity_total s _).trans (hx j))
    let w (p : J × Fin m) := a p.1 p.2
    rw [sum_eq_single_of_mem w (mem_univ _)]
    · exact ite_eq_left ((he w).mpr ha)
    intro b _ hb
    apply ite_eq_right
    intro h
    have hg := (he b).mp h
    exact hb (funext fun p => congrFun
      (boundary_injective ((hg p.1).trans (ha p.1).symm)) p.2)
  rename_i hx
  apply sum_eq_zero
  intro a _
  apply ite_eq_right
  intro h
  apply hx
  intro j
  rw [← groupParity_total s]
  change parityOn univ (z j) = false
  rw [← (he a).mp h j, boundary_even]

/-- A path of `m` edges per block realizes the parity indicator with arity at
most `k + 2` whenever the block length is at most `k * m + (k + 2)`. The
construction uses a unique edge assignment on every accepted word. -/
theorem exists_parity_product (R : Type*) [CommSemiring R] (I : Type*) [Fintype I]
    (J : Type u) [Fintype J] [DecidableEq J] (h : Fintype.card I ≤ k * m + (k + 2)) :
    ∃ N : OpenBitNetwork R (J × I) (J × Fin (m + 1)) (J × Fin m),
      (∀ v, {a | N.src a = v}.ncard + {a | N.tgt a = v}.ncard +
        {i | N.site i = v}.ncard ≤ k + 2) ∧
      ∀ x : J × I → Bool, N.contraction x =
        if ∀ j, parityOn univ (fun i => x (j, i)) = false then 1 else 0 := by
  obtain ⟨e⟩ : Nonempty (I ↪ (Fin (m + 1) × Fin k) ⊕ Bool) :=
    Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Nat.succ_mul, mul_comm m k, add_assoc] using h)
  let s (i) := (exteriorPort (e i)).1
  exact ⟨pathNetwork s, port_bound e, contraction_pathNetwork s⟩

/-- **Exact parity wire budget.** For arity `k + 2 ≥ 3`, the minimum number
of internal wires is the number of blocks times the rounded per-block cost
`(n - 3) / k` in natural number arithmetic. The visible bits may be assigned
to vertices arbitrarily. Even signed real networks must meet this budget. -/
theorem parity_product_budget_iff (R : Type*) [CommSemiring R] [NoZeroDivisors R]
    [Nontrivial R] (I : Type*) [Fintype I] (J : Type u) [Fintype J] (hk : 0 < k) (B : ℕ) :
    (∃ (V E : Type u) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (J × I) V E),
      Nat.card E ≤ B ∧
      (∀ v, {a | N.src a = v}.ncard + {a | N.tgt a = v}.ncard +
        {i | N.site i = v}.ncard ≤ k + 2) ∧
      ∀ x : J × I → Bool, N.contraction x ≠ 0 ↔
        ∀ j, parityOn univ (fun i => x (j, i)) = false) ↔
      Fintype.card J * ((Fintype.card I - 3) / k) ≤ B := by
  classical
  let n := Fintype.card I
  constructor
  · rintro ⟨V, E, iV, iE, de, N, hB, hv, hp⟩
    cases hd : (Fintype.card I - 3) / k with
    | zero => simp
    | succ d =>
      have hh := Nat.mul_div_le (Fintype.card I - 3) k
      rw [hd, Nat.mul_succ] at hh
      have h := N.parity_product_wires (k := k) (d := d) hv (by omega) hp
      rw [Nat.card_eq_fintype_card (α := J)] at h
      exact h.trans hB
  intro h
  let m := (n - 3) / k
  have hc : Fintype.card I ≤ k * m + (k + 2) := by
    have hdiv := Nat.mod_add_div (n - 3) k
    have hmod := Nat.mod_lt (n - 3) hk
    change n ≤ k * ((n - 3) / k) + (k + 2)
    omega
  obtain ⟨N, hv, hp⟩ := exists_parity_product R I J hc
  refine ⟨J × Fin (m + 1), J × Fin m, inferInstance, inferInstance, inferInstance,
    N, ?_, hv, fun x => ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using h
  rw [hp]
  split
  · exact iff_of_true one_ne_zero ‹_›
  exact iff_of_false (not_not.mpr rfl) ‹_›

end Cslib.Circuits.Frontier.OpenBitNetwork
