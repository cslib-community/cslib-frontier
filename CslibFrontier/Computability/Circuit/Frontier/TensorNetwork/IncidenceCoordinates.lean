/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceContraction
public import CslibFrontier.Computability.GenericRAM.Native.HeavyBranchFold
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Coordinates of the incidence selection

The row descriptors name tests by their local position in a residue group. These positions
recover the original equation indices and distinguish the pairs of a shared block.

## Main definitions

* `Cslib.Circuits.Frontier.IncidenceNetwork.equationSelection` recovers the variable names
  selected by each original equation.
* `Cslib.Circuits.Frontier.IncidenceNetwork.equationWeight` multiplies their parity
  coefficients by the weight of the variables outside the selection.

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.sum_blockChoiceWeight_eq_sum_equationWeight`
  removes the grouping into rows and columns while preserving the degree cap.
* `Cslib.Circuits.Frontier.IncidenceNetwork.sum_equationWeight_eq_incidenceSum` identifies
  this sum with the original finite-coordinate incidence expansion.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity Cslib.BitString Cslib.GenericRAM.HeavyBranchFold Finset
open List (residueIndex residueIndex_mod bijective_residueIndex)

/-- The precise block containing a local incidence. Membership in a block records both its test
position and the variable's residue. -/
theorem mem_pairInc_iff {J : ℕ} (sys : List (List (List ℕ))) (g h : Fin J) (p : ℕ × ℕ) :
    p ∈ pairInc J sys g h ↔ ∃ ht : p.1 < (List.residueClass J sys.length g).length,
      p.2 ∈ equationVars (sys.get (residueIndex ⟨g, ⟨p.1, ht⟩⟩)) ∧ p.2 % J = h.val := by
  constructor
  · intro hp
    obtain ⟨⟨i, t⟩, hit, hh⟩ := List.mem_flatMap.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hh
    obtain ⟨ht, hi⟩ := List.mem_zipIdx' hit
    refine ⟨ht, ?_, of_decide_eq_true (List.mem_filter.mp hv).2⟩
    let j := residueIndex (m := sys.length) ⟨g, ⟨t, ht⟩⟩
    have hv' : v ∈ equationVars (sys.getD i []) := (List.mem_filter.mp hv).1
    change i = j.val at hi
    rw [hi, List.getD_eq_getElem _ _ j.isLt] at hv'
    exact hv'
  · rintro ⟨ht, hv, hh⟩
    let t : Fin (List.residueClass J sys.length g).length := ⟨p.1, ht⟩
    let i := residueIndex ⟨g, t⟩
    refine List.mem_flatMap.mpr ⟨(i.val, p.1), List.mem_zipIdx_iff_getElem?.mpr ?_, ?_⟩
    · simp [i, t, residueIndex, ht]
    · exact List.mem_map.mpr ⟨p.2, List.mem_filter.mpr
        ⟨by simpa [i, t, List.getD_eq_getElem _ _ i.isLt] using hv, decide_eq_true hh⟩, rfl⟩

/-- Read the variables selected for each original equation from its row and local position. -/
noncomputable def equationSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    (S : Fin (J * J) → Finset (ℕ × ℕ)) (i : Fin sys.length) : Finset ℕ :=
  let p := (Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)).symm i
  (rowSelection S p.1).prodFiber p.2.val

theorem equationSelection_residueIndex {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    (S : Fin (J * J) → Finset (ℕ × ℕ))
    (p : (g : Fin J) × Fin (List.residueClass J sys.length g).length) :
    equationSelection hJ sys S (residueIndex p) = (rowSelection S p.1).prodFiber p.2.val := by
  let e := Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)
  change (rowSelection S (e.symm (e p)).1).prodFiber (e.symm (e p)).2.val = _
  rw [Equiv.symm_apply_apply]

private def belongsToEquation {J : ℕ} (sys : List (List (List ℕ)))
    (U : Fin sys.length → Finset ℕ) (g : Fin J) (p : ℕ × ℕ) : Prop :=
  ∃ ht : p.1 < (List.residueClass J sys.length g).length,
    p.2 ∈ U (residueIndex ⟨g, ⟨p.1, ht⟩⟩)

/-- Distribute selected equation variables back to their (row group, column group) blocks. -/
noncomputable def blockSelection {J : ℕ} (sys : List (List (List ℕ)))
    (U : Fin sys.length → Finset ℕ) (b : Fin (J * J)) : Finset (ℕ × ℕ) :=
  open scoped Classical in
  (blockScope J sys b).filter (belongsToEquation sys U (finProdFinEquiv.symm b).1)

theorem mem_blockSelection_pair {J : ℕ} (sys : List (List (List ℕ))) (U : Fin sys.length → Finset ℕ)
    (g h : Fin J) (p : ℕ × ℕ) :
    p ∈ blockSelection sys U (finProdFinEquiv (g, h)) ↔
      ∃ ht : p.1 < (List.residueClass J sys.length g).length,
        p.2 ∈ equationVars (sys.get (residueIndex ⟨g, ⟨p.1, ht⟩⟩)) ∧
        p.2 % J = h.val ∧ p.2 ∈ U (residueIndex ⟨g, ⟨p.1, ht⟩⟩) := by
  simp only [blockSelection, Equiv.symm_apply_apply, mem_filter, blockScope_pair, List.mem_toFinset,
    mem_pairInc_iff]
  exact ⟨fun ⟨⟨ht, hv, hh⟩, _, hu⟩ => ⟨ht, hv, hh, hu⟩,
    fun ⟨ht, hv, hh, hu⟩ => ⟨⟨ht, hv, hh⟩, ht, hu⟩⟩

private theorem equationSelection_subset {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b)
    (i : Fin sys.length) : equationSelection hJ sys S i ⊆ (equationVars (sys.get i)).toFinset := by
  obtain ⟨⟨g, t⟩, rfl⟩ := (bijective_residueIndex hJ sys.length).surjective i
  intro v hv
  rw [equationSelection_residueIndex] at hv
  obtain ⟨h, _, hh⟩ := mem_biUnion.mp (mem_preimage.mp hv)
  have hm := hS _ hh
  rw [blockScope_pair, List.mem_toFinset, mem_pairInc_iff] at hm
  exact List.mem_toFinset.mpr hm.choose_spec.1

theorem equationSelection_blockSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {U : Fin sys.length → Finset ℕ} (hU : ∀ i, U i ⊆ (equationVars (sys.get i)).toFinset) :
    equationSelection hJ sys (blockSelection sys U) = U := by
  funext i
  obtain ⟨⟨g, t⟩, rfl⟩ := (bijective_residueIndex hJ sys.length).surjective i
  rw [equationSelection_residueIndex]
  ext v
  simp only [prodFiber, mem_preimage, rowSelection, mem_biUnion, mem_univ, true_and,
    mem_blockSelection_pair]
  constructor
  · rintro ⟨h, _, _, _, hv⟩
    exact hv
  · intro hv
    exact ⟨⟨v % J, Nat.mod_lt _ hJ⟩, t.isLt, List.mem_toFinset.mp (hU _ hv), rfl, hv⟩

theorem blockSelection_equationSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b) :
    blockSelection sys (equationSelection hJ sys S) = S := by
  funext b
  obtain ⟨⟨g, h⟩, rfl⟩ := finProdFinEquiv.surjective b
  ext p
  rw [mem_blockSelection_pair]
  constructor
  · rintro ⟨ht, _, hmod, hp⟩
    rw [equationSelection_residueIndex] at hp
    obtain ⟨h', _, hh'⟩ := mem_biUnion.mp (mem_preimage.mp hp)
    have hm := hS _ hh'
    rw [blockScope_pair, List.mem_toFinset, mem_pairInc_iff] at hm
    have he : h' = h := Fin.ext (hm.choose_spec.2.symm.trans hmod)
    simpa [he] using hh'
  · intro hp
    have hm := hS _ hp
    rw [blockScope_pair, List.mem_toFinset, mem_pairInc_iff] at hm
    obtain ⟨ht, hvar, hmod⟩ := hm
    refine ⟨ht, hvar, hmod, ?_⟩
    rw [equationSelection_residueIndex]
    exact mem_preimage.mpr (mem_biUnion.mpr ⟨h, mem_univ _, hp⟩)

private theorem card_prodFiber (T : Finset (ℕ × ℕ)) (i : ℕ) :
    #(T.prodFiber i) = #(T.filter (fun p => p.1 = i)) := by
  classical
  rw [prodFiber, card_preimage]
  congr 1
  ext ⟨t, v⟩
  simp [Set.mem_range, eq_comm]

/-- Changing from the block coordinates of the network to the equation coordinates
of the algebraic expansion preserves the total number of incidences. -/
theorem sum_card_equationSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b) :
    ∑ i, #(equationSelection hJ sys S i) = ∑ b, #(S b) := by
  let e := Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)
  rw [← e.sum_comp (fun i => #(equationSelection hJ sys S i)),
    ← finProdFinEquiv.sum_comp (fun b => #(S b)), Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  simp only [e, Equiv.ofBijective_apply, equationSelection_residueIndex, card_prodFiber]
  rw [Fin.sum_univ_eq_sum_range (fun t => #((rowSelection S g).filter (fun p => p.1 = t)))]
  have hmem {h : Fin J} {p : ℕ × ℕ} (hp : p ∈ S (finProdFinEquiv (g, h))) :
      p.1 < (List.residueClass J sys.length g).length ∧ p.2 % J = h.val := by
    have hm := hS _ hp
    rw [blockScope_pair, List.mem_toFinset, mem_pairInc_iff] at hm
    exact ⟨hm.choose, hm.choose_spec.2⟩
  rw [← card_eq_sum_card_fiberwise (f := Prod.fst) (s := rowSelection S g)
    (t := range (List.residueClass J sys.length g).length) (by
      intro p hp
      obtain ⟨h, _, h⟩ := mem_biUnion.mp hp
      exact mem_range.mpr (hmem h).1)]
  apply card_biUnion
  intro h _ h' _ hne
  exact disjoint_left.mpr fun p hp hp' => hne (Fin.ext ((hmem hp).2.symm.trans (hmem hp').2))

private theorem variable_selected_iff {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b)
    (h : Fin J) (v : ℕ) (hv : v % J = h.val) :
    v ∈ (univ.biUnion fun g : Fin J => S (finProdFinEquiv (g, h))).image Prod.snd ↔
      ∃ i, v ∈ equationSelection hJ sys S i := by
  simp only [mem_image, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨t, v'⟩, ⟨g, hp⟩, rfl⟩
    have hm := hS _ hp
    rw [blockScope_pair, List.mem_toFinset, mem_pairInc_iff] at hm
    let p : (g : Fin J) × Fin (List.residueClass J sys.length g).length := ⟨g, ⟨t, hm.choose⟩⟩
    refine ⟨residueIndex p, ?_⟩
    rw [equationSelection_residueIndex]
    exact mem_preimage.mpr (mem_biUnion.mpr ⟨h, mem_univ _, hp⟩)
  · rintro ⟨i, hi⟩
    obtain ⟨⟨g, t⟩, rfl⟩ := (bijective_residueIndex hJ sys.length).surjective i
    rw [equationSelection_residueIndex] at hi
    obtain ⟨h', _, hp⟩ := mem_biUnion.mp (mem_preimage.mp hi)
    have hm := hS _ hp
    rw [blockScope_pair, List.mem_toFinset, mem_pairInc_iff] at hm
    have he : h' = h := Fin.ext (hm.choose_spec.2.symm.trans hv)
    exact ⟨(t.val, v), ⟨g, he ▸ hp⟩, rfl⟩

/-- The ungrouped product of incidence coefficients and the weight for variables not selected
by any original equation. Variable names in the sparse input are natural numbers. -/
noncomputable def equationWeight (P ℓ n : ℕ) (sys : List (List (List ℕ)))
    (U : Fin sys.length → Finset ℕ) : GaloisRingArith.Ring P (truncFl ℓ) :=
  truncRingHom P ℓ (∏ i, parityCoeff ℓ (((sys.get i).map List.toFinset).toFinset) (U i)) *
    ∏ v : Fin n, if ∃ i, v.val ∈ U i then 1 else 2

/-- The grouped and ungrouped incidence weights agree pointwise under the coordinate change. -/
theorem blockChoiceWeight_eq_equationWeight {J : ℕ} (hJ : 0 < J) (P ℓ n : ℕ)
    (sys : List (List (List ℕ))) {S : Fin (J * J) → Finset (ℕ × ℕ)}
    (hS : ∀ b, S b ⊆ blockScope J sys b) :
    blockChoiceWeight P ℓ J n sys S = equationWeight P ℓ n sys (equationSelection hJ sys S) := by
  classical
  rw [blockChoiceWeight, equationWeight]
  congr 1
  · rw [map_prod, ← (Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)).prod_comp,
      Fintype.prod_sigma]
    refine prod_congr rfl fun g _ => ?_
    simp only [Equiv.ofBijective_apply, equationSelection_residueIndex, rowFactor, map_prod,
      prod_range]
    refine prod_congr rfl fun t _ => ?_
    let i := residueIndex (m := sys.length) ⟨g, t⟩
    have he : ((List.residueClass J sys.length g).map (sys.getD · [])).getD t.val [] =
        sys.get i := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
      exact List.getD_eq_get _ _ i
    rw [he]
  · rw [← (Equiv.ofBijective _ (bijective_residueIndex hJ n)).prod_comp, Fintype.prod_sigma]
    refine prod_congr rfl fun h _ => ?_
    let vars := List.residueClass J n h
    have hnd : vars.Nodup := List.nodup_range.filter _
    rw [columnFactor, List.prod_toFinset _ hnd]
    conv_lhs => rw [← List.ofFn_get vars, List.map_ofFn, List.prod_ofFn]
    refine prod_congr rfl fun t _ => ?_
    apply if_congr _ rfl rfl
    exact variable_selected_iff hJ sys hS h (residueIndex ⟨h, t⟩).val (residueIndex_mod ⟨h, t⟩)

/-- Summing over block subsets with a total cap is the same as summing over subsets of
each original equation's scope with the same cap. -/
theorem sum_blockChoiceWeight_eq_sum_equationWeight {J : ℕ} (hJ : 0 < J) (P ℓ n K : ℕ)
    (sys : List (List (List ℕ))) :
    (∑ S ∈ Fintype.piFinset (fun b => (blockScope J sys b).powerset) with ∑ b, #(S b) ≤ K,
      blockChoiceWeight P ℓ J n sys S) =
    ∑ U ∈ Fintype.piFinset (fun i => (equationVars (sys.get i)).toFinset.powerset)
        with ∑ i, #(U i) ≤ K, equationWeight P ℓ n sys U := by
  classical
  let e := equationSelection hJ sys
  let b := blockSelection (J := J) sys
  have hbs (U) (i) : b U i ⊆ blockScope J sys i := filter_subset _ _
  have hSm {S} (h : S ∈ Fintype.piFinset (fun i => (blockScope J sys i).powerset)) :
      ∀ i, S i ⊆ blockScope J sys i := fun i => mem_powerset.mp (Fintype.mem_piFinset.mp h i)
  have hUm {U} (h : U ∈ Fintype.piFinset (fun i => (equationVars (sys.get i)).toFinset.powerset)) :
      ∀ i, U i ⊆ (equationVars (sys.get i)).toFinset :=
    fun i => mem_powerset.mp (Fintype.mem_piFinset.mp h i)
  refine sum_nbij' e b ?_ ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨hs, hk⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr
      (equationSelection_subset hJ sys (hSm hs) i),
      (sum_card_equationSelection hJ sys (hSm hs)).le.trans hk⟩
  · intro U h
    obtain ⟨hu, hk⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (hbs U i), ?_⟩
    rw [← sum_card_equationSelection hJ sys (hbs U),
      equationSelection_blockSelection hJ sys (hUm hu)]
    exact hk
  · exact fun S h => blockSelection_equationSelection hJ sys (hSm (mem_filter.mp h).1)
  · exact fun U h => equationSelection_blockSelection hJ sys (hUm (mem_filter.mp h).1)
  · exact fun S h => blockChoiceWeight_eq_equationWeight hJ P ℓ n sys (hSm (mem_filter.mp h).1)

/-- When every listed variable is in range, forgetting the bounds on the variable names
identifies the ungrouped sum with the finite-coordinate incidence expansion. -/
theorem sum_equationWeight_eq_incidenceSum (P ℓ n K : ℕ) (sys : List (List (List ℕ)))
    (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) :
    (∑ U ∈ Fintype.piFinset (fun i => (equationVars (sys.get i)).toFinset.powerset)
        with ∑ i, #(U i) ≤ K, equationWeight P ℓ n sys U) =
    truncRingHom P ℓ (incidenceSum
      (fun i => equationScope (toFinsetEquation n (sys.get i)))
      (fun i => parityCoeff ℓ (toFinsetEquation n (sys.get i))) K) := by
  classical
  let Q (i : Fin sys.length) := toFinsetEquation n (sys.get i)
  let lift (S : Fin sys.length → Finset (Fin n)) (i : Fin sys.length) := (S i).image Fin.val
  have hv (i : Fin sys.length) := hvars (sys.get i) (List.get_mem sys i)
  have hscope (i) : (equationScope (Q i)).image Fin.val = (equationVars (sys.get i)).toFinset :=
    image_equationScope_toFinsetEquation (hv i)
  have hinj : Function.Injective lift := fun S T h => funext fun i =>
    image_injective Fin.val_injective (congrFun h i)
  simp_rw [← hscope, powerset_image]
  rw [Fintype.piFinset_image, filter_image]
  change (∑ U ∈ ((Fintype.piFinset fun i => (equationScope (Q i)).powerset).filter
    (fun S => ∑ i, #(lift S i) ≤ K)).image lift, _) = _
  rw [sum_image hinj.injOn, incidenceSum, map_sum]
  simp only [lift, card_image_of_injective _ Fin.val_injective]
  symm
  refine sum_congr rfl fun S _ => ?_
  rw [equationWeight, map_mul, map_incidenceWeight]
  congr 1
  · congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← image_toFinsetEquation_val (hv i)]
    exact (parityCoeff_image Fin.val_injective ℓ (Q i) (S i)).symm
  · unfold incidenceWeight
    refine prod_congr rfl fun v _ => ?_
    simp only [mem_image, Fin.val_inj, exists_eq_right]
    split_ifs <;> rfl

end Cslib.Circuits.Frontier.IncidenceNetwork
