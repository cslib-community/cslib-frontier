/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.ThetaGap
import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.SmallCases
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# One-step weighted-twig formula shrinkage (`Γ = 25 / 16`)

Proves the binary-gate composition cases where both children have at least two leaves, the strong
structural induction over leaf count, and the global one-step weighted-twig shrinkage inequality
`pz_one_step_all`:
`8 * muSum1 V E + 25 * muExt E ≤ 16 * V.length * muExt E + 63`
for the clean-room rational two-weight twig potential `μ = 7 * L + 2 * tw`, after
[Paterson and Zwick, Section 2][PatersonZwick1993].

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.pz_one_step_all`: global one-step weighted-twig shrinkage
  inequality for every clean extended formula supported on a duplicate-free variable list `V`.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

/-! ## Binary gates with two non-leaf children and global one-step induction -/

private theorem cleanRestrict1_bin {n : Nat} (op : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n) :
    cleanRestrict1 i val (.core (if op then l.and r else l.or r)) =
      if op then
        fixAnd (clCore (n := n)) (cleanRestrict1 i val (.core l)) (cleanRestrict1 i val (.core r))
      else
        fixOr (clCore (n := n)) (cleanRestrict1 i val (.core l)) (cleanRestrict1 i val (.core r)) :=
  by cases op <;> simp [cleanRestrict1_and, cleanRestrict1_or]

private theorem binTheta_base {n : Nat} (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    let F := if op then l.and r else l.or r
    let El := cleanRestrict1 i val (.core l)
    let Er := cleanRestrict1 i val (.core r)
    8 * muExt (cleanRestrict1 i val (.core F)) + 16 * isLe1 (cleanRestrict1 i val (.core F)) +
      (if isLe1 El = 1 ∨ isLe1 Er = 1 then 16 else 0) ≤
      8 * (muExt El + muExt Er) + 16 * isLe1 El + 16 * isLe1 Er := by
  intro F El Er
  rw [cleanRestrict1_bin]
  cases op
  · exact fixOr_theta_base El Er
  · exact fixAnd_theta_base El Er

private theorem binTheta_le_R {n : Nat} (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    let F := if op then l.and r else l.or r
    8 * muExt (cleanRestrict1 i val (.core F)) + 16 * isLe1 (cleanRestrict1 i val (.core F)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        16 * isLe1 (cleanRestrict1 i val (.core r)) := by
  intro F; dsimp only [F]
  rw [cleanRestrict1_bin]
  cases op
  · exact fixOr_theta_le_R _ _
  · exact fixAnd_theta_le_R _ _

private theorem binTheta_le_L {n : Nat} (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    let F := if op then l.and r else l.or r
    8 * muExt (cleanRestrict1 i val (.core F)) + 16 * isLe1 (cleanRestrict1 i val (.core F)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        16 * isLe1 (cleanRestrict1 i val (.core l)) := by
  intro F; dsimp only [F]
  rw [cleanRestrict1_bin]
  cases op
  · exact fixOr_theta_le_L _ _
  · exact fixAnd_theta_le_L _ _

private theorem binTheta_base_both {n : Nat} (op : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n) :
    let F := if op then l.and r else l.or r
    let El := cleanRestrict1 i val (.core l)
    let Er := cleanRestrict1 i val (.core r)
    8 * muExt (cleanRestrict1 i val (.core F)) + 16 * isLe1 (cleanRestrict1 i val (.core F)) ≤
      8 * (muExt El + muExt Er) + (if isLe1 El = 1 ∧ isLe1 Er = 1 then 16 else 0) := by
  dsimp only
  have hb := binTheta_base op i val l r
  dsimp only at hb
  have hl1 := isLe1_le_one (cleanRestrict1 i val (.core l))
  have hr1 := isLe1_le_one (cleanRestrict1 i val (.core r))
  by_cases ha1 : isLe1 (cleanRestrict1 i val (.core l)) = 1 <;>
    by_cases hb1 : isLe1 (cleanRestrict1 i val (.core r)) = 1
  · simp only [ha1, hb1, true_or, and_self, ↓reduceIte] at hb ⊢; omega
  · have hb0 : isLe1 (cleanRestrict1 i val (.core r)) = 0 := by omega
    simp only [ha1, hb0, true_or, Nat.zero_ne_one, and_false, ↓reduceIte] at hb ⊢; omega
  · have ha0 : isLe1 (cleanRestrict1 i val (.core l)) = 0 := by omega
    simp only [ha0, hb1, or_true, Nat.zero_ne_one, false_and, ↓reduceIte] at hb ⊢; omega
  · have ha0 : isLe1 (cleanRestrict1 i val (.core l)) = 0 := by omega
    have hb0 : isLe1 (cleanRestrict1 i val (.core r)) = 0 := by omega
    simp only [ha0, hb0, Nat.zero_ne_one, or_self, and_self, ↓reduceIte] at hb ⊢; omega

private theorem binTheta_zero_of_isLe1_zero {n : Nat} (op : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n)
    (h0 : isLe1 (cleanRestrict1 i val (.core l)) = 0 ∨
      isLe1 (cleanRestrict1 i val (.core r)) = 0) :
    let F := if op then l.and r else l.or r
    8 * muExt (cleanRestrict1 i val (.core F)) + 16 * isLe1 (cleanRestrict1 i val (.core F)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) := by
  have hb := binTheta_base_both op i val l r
  dsimp only at hb
  rcases h0 with h | h <;>
    simp only [h, Nat.zero_ne_one, false_and, and_false, ↓reduceIte, Nat.add_zero] at hb <;>
    exact hb

private theorem sum_theta_eq {n : Nat} (V : List (Fin n)) (E : ExtFormula n) :
    (V.map fun i =>
      8 * (muExt (cleanRestrict1 i false E) + muExt (cleanRestrict1 i true E)) +
      16 * (isLe1 (cleanRestrict1 i false E) + isLe1 (cleanRestrict1 i true E))).sum =
    8 * muSum1 V E + 16 * kLe1 V E := by
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]; rfl

private theorem sum_mu8_eq {n : Nat} (V : List (Fin n)) (E : ExtFormula n) :
    (V.map fun i =>
      8 * (muExt (cleanRestrict1 i false E) + muExt (cleanRestrict1 i true E))).sum =
    8 * muSum1 V E := by
  rw [List.sum_map_mul_left]; rfl

private theorem binTheta_le_side {n : Nat} (op keepRight : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n) :
    let F := if op then l.and r else l.or r
    8 * muExt (cleanRestrict1 i val (.core F)) + 16 * isLe1 (cleanRestrict1 i val (.core F)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        16 * isLe1 (cleanRestrict1 i val (.core (if keepRight then r else l))) := by
  cases keepRight
  · exact binTheta_le_L op i val l r
  · exact binTheta_le_R op i val l r

private theorem two_ge2_omega_side {n : Nat} (V : List (Fin n)) (op keepRight : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      8 * muSum1 V (.core l) + 8 * muSum1 V (.core r) +
        16 * kLe1 V (.core (if keepRight then r else l)) ∧
    mu (if op then l.and r else l.or r) = mu l + mu r := by
  have hadd := muExt_core_add_of_two_le hl2 hr2
  refine ⟨?_, by cases op <;> exact hadd.2⟩
  have hpt : ∀ i ∈ V,
      8 * (muExt (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
           muExt (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      16 * (isLe1 (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
            isLe1 (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) ≤
      8 * (muExt (cleanRestrict1 i false (.core l)) + muExt (cleanRestrict1 i true (.core l))) +
      8 * (muExt (cleanRestrict1 i false (.core r)) + muExt (cleanRestrict1 i true (.core r))) +
      16 * (isLe1 (cleanRestrict1 i false (.core (if keepRight then r else l))) +
            isLe1 (cleanRestrict1 i true (.core (if keepRight then r else l)))) := fun i _ => by
    have h0 := binTheta_le_side op keepRight i false l r
    have h1 := binTheta_le_side op keepRight i true l r
    dsimp only at h0 h1
    omega
  have hsum := List.sum_le_sum hpt
  rw [sum_theta_eq, List.sum_map_add, List.sum_map_add, sum_mu8_eq, sum_mu8_eq,
    List.sum_map_mul_left] at hsum
  exact hsum

private theorem exists_third_not_occurs {n : Nat} (V : List (Fin n)) (B T : NnfFormula n)
    (hbad : IsBad2Var V B)
    (h3_vars : ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ V ∧ y ∈ V ∧ z ∈ V ∧
      (∃ β, isLe1 (cleanRestrict1 x β (.core T)) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 y β (.core T)) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 z β (.core T)) = 1)) :
    ∃ x ∈ V, ∃ β : Bool, occurs x B = false ∧ isLe1 (cleanRestrict1 x β (.core T)) = 1 := by
  obtain ⟨-, -, -, a, b, -, -, -, hoccB, -, -, -, -⟩ := hbad
  obtain ⟨c1, c2, c3, _, _, _, hc1V, hc2V, hc3V, ⟨β1, hb1⟩, ⟨β2, hb2⟩, ⟨β3, hb3⟩⟩ := h3_vars
  have not_in_ab : ∀ u, u ≠ a → u ≠ b → occurs u B = false := fun u hua hub => by
    cases ho : occurs u B with
    | false => rfl
    | true =>
      exfalso
      rcases (hoccB u).mp ho with rfl | rfl <;> contradiction
  by_cases h1 : c1 ≠ a ∧ c1 ≠ b
  · exact ⟨c1, hc1V, β1, not_in_ab c1 h1.1 h1.2, hb1⟩
  · by_cases h2 : c2 ≠ a ∧ c2 ≠ b
    · exact ⟨c2, hc2V, β2, not_in_ab c2 h2.1 h2.2, hb2⟩
    · have h3 : c3 ≠ a ∧ c3 ≠ b := by
        constructor <;> intro h <;> subst h <;> simp_all [Ne.symm]
      exact ⟨c3, hc3V, β3, not_in_ab c3 h3.1 h3.2, hb3⟩

private theorem bad2Var_threeLeaf_omega {n : Nat} (V : List (Fin n)) (hnd : V.Nodup)
    (op badOnLeft : Bool) (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcB : IsClean (if badOnLeft then l else r))
    (hbad : IsBad2Var V (if badOnLeft then l else r))
    (h3_om : 8 * muSum1 V (.core (if badOnLeft then r else l)) +
        25 * mu (if badOnLeft then r else l) +
        16 * kLe1 V (.core (if badOnLeft then r else l)) ≤
      16 * V.length * mu (if badOnLeft then r else l) + 15)
    (h3_vars : ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ V ∧ y ∈ V ∧ z ∈ V ∧
      (∃ β, isLe1 (cleanRestrict1 x β (.core (if badOnLeft then r else l))) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 y β (.core (if badOnLeft then r else l))) = 1) ∧
      (∃ β, isLe1 (cleanRestrict1 z β (.core (if badOnLeft then r else l))) = 1)) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  let B := if badOnLeft then l else r
  let T := if badOnLeft then r else l
  have hSB : 8 * muSum1 V (.core B) + 25 * mu B ≤ 16 * V.length * mu B := hbad.1
  have hT_om : 8 * muSum1 V (.core T) + 25 * mu T + 16 * kLe1 V (.core T) ≤
      16 * V.length * mu T + 15 := h3_om
  have hB2 : 2 ≤ B.leafCount := by cases badOnLeft <;> assumption
  obtain ⟨x, hxV, β, hxnot, hTx⟩ := exists_third_not_occurs V B T hbad h3_vars
  have hadd := muExt_core_add_of_two_le hl2 hr2
  have hmuF : mu (if op then l.and r else l.or r) = mu l + mu r := by cases op <;> exact hadd.2
  have hmu_eq : mu l + mu r = mu B + mu T := by cases badOnLeft <;> simp [B, T, Nat.add_comm]
  have hsum_eq : muSum1 V (.core l) + muSum1 V (.core r) =
      muSum1 V (.core B) + muSum1 V (.core T) := by
    cases badOnLeft <;> simp [B, T, Nat.add_comm]
  have hpt : ∀ i ∈ V,
      8 * (muExt (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
           muExt (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      16 * (isLe1 (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
            isLe1 (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      (if i = x then 16 else 0) ≤
      8 * (muExt (cleanRestrict1 i false (.core l)) + muExt (cleanRestrict1 i true (.core l))) +
      8 * (muExt (cleanRestrict1 i false (.core r)) + muExt (cleanRestrict1 i true (.core r))) +
      16 * (isLe1 (cleanRestrict1 i false (.core T)) +
            isLe1 (cleanRestrict1 i true (.core T))) := fun i _ => by
    by_cases hix : i = x
    · subst hix
      rw [ite_eq_left rfl]
      have hle0 : isLe1 (cleanRestrict1 i β (.core B)) = 0 := by
        rw [cleanRestrict1_of_not_occurs i β B hcB hxnot]
        exact isLe1_of_two_le hB2
      have h0 := binTheta_base op i β l r
      have h1 : 8 * muExt (cleanRestrict1 i (!β) (.core (if op then l.and r else l.or r))) +
          16 * isLe1 (cleanRestrict1 i (!β) (.core (if op then l.and r else l.or r))) ≤
          8 * (muExt (cleanRestrict1 i (!β) (.core l)) + muExt (cleanRestrict1 i (!β) (.core r))) +
          16 * isLe1 (cleanRestrict1 i (!β) (.core T)) := binTheta_le_side op badOnLeft i (!β) l r
      dsimp only at h0
      have h0' : 8 * muExt (cleanRestrict1 i β (.core (if op then l.and r else l.or r))) +
          16 * isLe1 (cleanRestrict1 i β (.core (if op then l.and r else l.or r))) + 16 ≤
          8 * (muExt (cleanRestrict1 i β (.core l)) + muExt (cleanRestrict1 i β (.core r))) +
          16 * isLe1 (cleanRestrict1 i β (.core T)) := by
        cases badOnLeft
        · simp only [B, T, Bool.false_eq_true, ↓reduceIte] at hle0 hTx ⊢
          rw [hle0, hTx, ite_eq_left (Or.inl rfl)] at h0
          omega
        · simp only [B, T, ↓reduceIte] at hle0 hTx ⊢
          rw [hle0, hTx, ite_eq_left (Or.inr rfl)] at h0
          omega
      cases β <;> simp only [Bool.not_false, Bool.not_true] at h1 <;> omega
    · rw [ite_eq_right hix, Nat.add_zero]
      have h0 : 8 * muExt (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
          16 * isLe1 (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) ≤
          8 * (muExt (cleanRestrict1 i false (.core l)) +
            muExt (cleanRestrict1 i false (.core r))) +
          16 * isLe1 (cleanRestrict1 i false (.core T)) := binTheta_le_side op badOnLeft i false l r
      have h1 : 8 * muExt (cleanRestrict1 i true (.core (if op then l.and r else l.or r))) +
          16 * isLe1 (cleanRestrict1 i true (.core (if op then l.and r else l.or r))) ≤
          8 * (muExt (cleanRestrict1 i true (.core l)) + muExt (cleanRestrict1 i true (.core r))) +
          16 * isLe1 (cleanRestrict1 i true (.core T)) := binTheta_le_side op badOnLeft i true l r
      omega
  have hsum := List.sum_le_sum hpt
  have hsingle : (V.map fun i => if i = x then 16 else 0).sum = 16 := by
    simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', hxV]
  rw [List.sum_map_add, sum_theta_eq, hsingle, List.sum_map_add, List.sum_map_add,
    sum_mu8_eq, sum_mu8_eq, List.sum_map_mul_left] at hsum
  change 8 * muSum1 V (.core _) + 16 * kLe1 V (.core _) + 16 ≤
    8 * muSum1 V (.core l) + 8 * muSum1 V (.core r) + 16 * kLe1 V (.core T) at hsum
  rw [hmuF, hmu_eq, Nat.mul_add (16 * V.length), Nat.mul_add 25]
  omega

private theorem bad2Var_disjoint_omega {n : Nat} (V : List (Fin n)) (op : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r)
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hdisj : ∀ i ∈ V, occurs i l = false ∨ occurs i r = false) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  have hadd := muExt_core_add_of_two_le hl2 hr2
  have hmuF : mu (if op then l.and r else l.or r) = mu l + mu r := by cases op <;> exact hadd.2
  have hpt : ∀ i ∈ V,
      8 * (muExt (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
           muExt (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      16 * (isLe1 (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
            isLe1 (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) ≤
      8 * (muExt (cleanRestrict1 i false (.core l)) + muExt (cleanRestrict1 i true (.core l))) +
      8 * (muExt (cleanRestrict1 i false (.core r)) +
        muExt (cleanRestrict1 i true (.core r))) := fun i hi => by
    have hstep : ∀ val : Bool,
        8 * muExt (cleanRestrict1 i val (.core (if op then l.and r else l.or r))) +
          16 * isLe1 (cleanRestrict1 i val (.core (if op then l.and r else l.or r))) ≤
        8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) :=
      fun val => binTheta_zero_of_isLe1_zero op i val l r <| (hdisj i hi).imp
        (fun hnl => by rw [cleanRestrict1_of_not_occurs i val l hcl hnl]; exact isLe1_of_two_le hl2)
        (fun hnr => by rw [cleanRestrict1_of_not_occurs i val r hcr hnr]; exact isLe1_of_two_le hr2)
    have h0 := hstep false; have h1 := hstep true; omega
  have hsum := List.sum_le_sum hpt
  rw [sum_theta_eq, List.sum_map_add, sum_mu8_eq, sum_mu8_eq] at hsum
  rw [hmuF, Nat.mul_add (16 * V.length), Nat.mul_add 25]
  omega

private theorem share1_unique_var_pt {n : Nat} (op litOnLeft : Bool) (l r : NnfFormula n)
    (x i : Fin n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r)
    (hocc_x : occurs x (if litOnLeft then r else l) = true)
    (hnot_i : occurs i (if litOnLeft then r else l) = false)
    (hw : ∃ val lit, cleanRestrict1 i val (.core (if litOnLeft then l else r)) = .core lit ∧
      leafVar? lit = some x) :
    8 * (muExt (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
         muExt (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
    16 * (isLe1 (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
          isLe1 (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) + 56 ≤
    8 * (muExt (cleanRestrict1 i false (.core l)) + muExt (cleanRestrict1 i true (.core l))) +
    8 * (muExt (cleanRestrict1 i false (.core r)) + muExt (cleanRestrict1 i true (.core r))) := by
  obtain ⟨val, lit, hlit, hvlit⟩ := hw
  have hleaf : isLeaf lit = true := by
    rw [isLeaf_iff_leafVar?, hvlit]
    rfl
  cases litOnLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hocc_x hnot_i hlit
    have hll_eq : ∀ b, cleanRestrict1 i b (.core l) = .core l :=
      fun b => cleanRestrict1_of_not_occurs i b l hcl hnot_i
    have hθ : 8 * muExt (cleanRestrict1 i val (.core (if op then l.and r else l.or r))) +
        16 * isLe1 (cleanRestrict1 i val (.core (if op then l.and r else l.or r))) + 56 ≤
        8 * (muExt (cleanRestrict1 i val (.core l)) +
          muExt (cleanRestrict1 i val (.core r))) := by
      rw [cleanRestrict1_bin, hll_eq val, hlit]
      cases op
      · have h := fixOr_theta_litR_occurs l lit x hl2 hvlit hocc_x
        dsimp only at h
        rw [isLe1_of_two_le hl2, isLe1_of_leaf hleaf] at h
        simp only [muExt, Bool.false_eq_true, ↓reduceIte] at h ⊢
        omega
      · have h := fixAnd_theta_litR_occurs l lit x hl2 hvlit hocc_x
        dsimp only at h
        rw [isLe1_of_two_le hl2, isLe1_of_leaf hleaf] at h
        simp only [muExt, ↓reduceIte] at h ⊢
        omega
    have hoth := binTheta_zero_of_isLe1_zero op i (!val) l r <| Or.inl <| by
      rw [hll_eq (!val)]
      exact isLe1_of_two_le hl2
    cases val <;> simp only [Bool.not_false, Bool.not_true] at hoth <;> omega
  · simp only [↓reduceIte] at hocc_x hnot_i hlit
    have hrl_eq : ∀ b, cleanRestrict1 i b (.core r) = .core r :=
      fun b => cleanRestrict1_of_not_occurs i b r hcr hnot_i
    have hθ : 8 * muExt (cleanRestrict1 i val (.core (if op then l.and r else l.or r))) +
        16 * isLe1 (cleanRestrict1 i val (.core (if op then l.and r else l.or r))) + 56 ≤
        8 * (muExt (cleanRestrict1 i val (.core l)) +
          muExt (cleanRestrict1 i val (.core r))) := by
      rw [cleanRestrict1_bin, hlit, hrl_eq val]
      cases op
      · have h := fixOr_theta_litL_occurs lit r x hvlit hr2 hocc_x
        dsimp only at h
        rw [isLe1_of_leaf hleaf, isLe1_of_two_le hr2] at h
        simp only [muExt, Bool.false_eq_true, ↓reduceIte] at h ⊢
        omega
      · have h := fixAnd_theta_litL_occurs lit r x hvlit hr2 hocc_x
        dsimp only at h
        rw [isLe1_of_leaf hleaf, isLe1_of_two_le hr2] at h
        simp only [muExt, ↓reduceIte] at h ⊢
        omega
    have hoth := binTheta_zero_of_isLe1_zero op i (!val) l r <| Or.inr <| by
      rw [hrl_eq (!val)]
      exact isLe1_of_two_le hr2
    cases val <;> simp only [Bool.not_false, Bool.not_true] at hoth <;> omega

private theorem bad2Var_share1_aux {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (x y z : Fin n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxV : x ∈ V) (hyV : y ∈ V) (hzV : z ∈ V)
    (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount) (hcl : IsClean l) (hcr : IsClean r)
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hoccl : ∀ u, occurs u l = true ↔ u = x ∨ u = y)
    (hoccr : ∀ u, occurs u r = true ↔ u = x ∨ u = z)
    (hwl : ∃ val ll, cleanRestrict1 y val (.core l) = .core ll ∧ leafVar? ll = some x)
    (hwr : ∃ val lr, cleanRestrict1 z val (.core r) = .core lr ∧ leafVar? lr = some x) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  have hadd := muExt_core_add_of_two_le hl2 hr2
  have hmuF : mu (if op then l.and r else l.or r) = mu l + mu r := by cases op <;> exact hadd.2
  have hoxr : occurs x r = true := (hoccr x).mpr (Or.inl rfl)
  have hoxl : occurs x l = true := (hoccl x).mpr (Or.inl rfl)
  have hoyr : occurs y r = false := by
    cases ho : occurs y r with
    | false => rfl
    | true =>
      exfalso
      rcases (hoccr y).mp ho with e | e
      · exact hxy e.symm
      · exact hyz e
  have hozl : occurs z l = false := by
    cases ho : occurs z l with
    | false => rfl
    | true =>
      exfalso
      rcases (hoccl z).mp ho with e | e
      · exact hxz e.symm
      · exact hyz e.symm
  have hpt : ∀ i ∈ V,
      8 * (muExt (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
           muExt (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      16 * (isLe1 (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
            isLe1 (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      (if i = y then 56 else 0) + (if i = z then 56 else 0) ≤
      8 * (muExt (cleanRestrict1 i false (.core l)) + muExt (cleanRestrict1 i true (.core l))) +
      8 * (muExt (cleanRestrict1 i false (.core r)) + muExt (cleanRestrict1 i true (.core r))) +
      (if i = x then 32 else 0) := fun i _ => by
    by_cases hiy : i = y
    · subst hiy
      rw [ite_eq_left rfl, ite_eq_right hyz, ite_eq_right hxy.symm, Nat.add_zero, Nat.add_zero]
      exact share1_unique_var_pt op true l r x i hl2 hr2 hcl hcr hoxr hoyr hwl
    · by_cases hiz : i = z
      · subst hiz
        rw [ite_eq_right hiy, ite_eq_left rfl, ite_eq_right hxz.symm, Nat.add_zero, Nat.add_zero]
        exact share1_unique_var_pt op false l r x i hl2 hr2 hcl hcr hoxl hozl hwr
      · rw [ite_eq_right hiy, ite_eq_right hiz, Nat.add_zero]
        by_cases hix : i = x
        · subst hix
          rw [ite_eq_left rfl]
          have h0 := binTheta_base_both op i false l r
          have h1 := binTheta_base_both op i true l r
          dsimp only at h0 h1
          have hc0 : (if isLe1 (cleanRestrict1 i false (.core l)) = 1 ∧
              isLe1 (cleanRestrict1 i false (.core r)) = 1 then 16 else 0) ≤ 16 := by
            split <;> omega
          have hc1 : (if isLe1 (cleanRestrict1 i true (.core l)) = 1 ∧
              isLe1 (cleanRestrict1 i true (.core r)) = 1 then 16 else 0) ≤ 16 := by
            split <;> omega
          omega
        · rw [ite_eq_right hix, Nat.add_zero]
          have hnil : occurs i l = false := by
            cases ho : occurs i l with
            | false => rfl
            | true =>
              exfalso
              rcases (hoccl i).mp ho with rfl | rfl <;> contradiction
          have h0 := binTheta_zero_of_isLe1_zero op i false l r <| Or.inl <| by
            rw [cleanRestrict1_of_not_occurs i false l hcl hnil]
            exact isLe1_of_two_le hl2
          have h1 := binTheta_zero_of_isLe1_zero op i true l r <| Or.inl <| by
            rw [cleanRestrict1_of_not_occurs i true l hcl hnil]
            exact isLe1_of_two_le hl2
          omega
  have hsum := List.sum_le_sum hpt
  have sy : (V.map fun i => if i = y then 56 else 0).sum = 56 := by
    simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', hyV]
  have sz : (V.map fun i => if i = z then 56 else 0).sum = 56 := by
    simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', hzV]
  have sx : (V.map fun i => if i = x then 32 else 0).sum = 32 := by
    simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', hxV]
  rw [List.sum_map_add, List.sum_map_add, sum_theta_eq, sy, sz,
      List.sum_map_add, List.sum_map_add, sum_mu8_eq, sum_mu8_eq, sx] at hsum
  rw [hmuF, Nat.mul_add (16 * V.length), Nat.mul_add 25]
  omega

private theorem same2_match_pt {n : Nat} (op : Bool) (l r : NnfFormula n) (u w : Fin n)
    (h1l : ∀ val, isLe1 (cleanRestrict1 u val (.core l)) = 1)
    (h1r : ∀ val, isLe1 (cleanRestrict1 u val (.core r)) = 1)
    (hm : ∃ val ll lr, cleanRestrict1 u val (.core l) = .core ll ∧ leafVar? ll = some w ∧
      cleanRestrict1 u val (.core r) = .core lr ∧ leafVar? lr = some w) :
    8 * (muExt (cleanRestrict1 u false (.core (if op then l.and r else l.or r))) +
         muExt (cleanRestrict1 u true (.core (if op then l.and r else l.or r)))) +
    16 * (isLe1 (cleanRestrict1 u false (.core (if op then l.and r else l.or r))) +
          isLe1 (cleanRestrict1 u true (.core (if op then l.and r else l.or r)))) + 24 ≤
    8 * (muExt (cleanRestrict1 u false (.core l)) + muExt (cleanRestrict1 u true (.core l))) +
    8 * (muExt (cleanRestrict1 u false (.core r)) + muExt (cleanRestrict1 u true (.core r))) := by
  obtain ⟨val, ll, lr, hll, hvll, hlr, hvlr⟩ := hm
  have hsame : 8 * muExt (cleanRestrict1 u val (.core (if op then l.and r else l.or r))) +
      16 * isLe1 (cleanRestrict1 u val (.core (if op then l.and r else l.or r))) + 40 ≤
      8 * (muExt (cleanRestrict1 u val (.core l)) + muExt (cleanRestrict1 u val (.core r))) := by
    have h1 : isLeaf ll = true := by
      rw [isLeaf_iff_leafVar?, hvll]
      rfl
    have h2 : isLeaf lr = true := by
      rw [isLeaf_iff_leafVar?, hvlr]
      rfl
    rw [cleanRestrict1_bin, hll, hlr]
    cases op
    · have hs := fixOr_theta_same_litVar ll lr w hvll hvlr
      dsimp only at hs
      rw [isLe1_of_leaf h1, isLe1_of_leaf h2] at hs
      simp only [muExt, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      omega
    · have hs := fixAnd_theta_same_litVar ll lr w hvll hvlr
      dsimp only at hs
      rw [isLe1_of_leaf h1, isLe1_of_leaf h2] at hs
      simp only [muExt, ↓reduceIte] at hs ⊢
      omega
  have hoth := binTheta_base_both op u (!val) l r
  dsimp only at hoth
  simp only [h1l (!val), h1r (!val), and_self, ↓reduceIte] at hoth
  cases val <;> simp only [Bool.not_false, Bool.not_true] at hoth <;> omega

private theorem same2_match_bad2Var {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (a b : Fin n) (hab : a ≠ b) (haV : a ∈ V) (hbV : b ∈ V)
    (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount) (hcl : IsClean l)
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hoccl : ∀ u, occurs u l = true ↔ u = a ∨ u = b)
    (hle1l_a : ∀ val, isLe1 (cleanRestrict1 a val (.core l)) = 1)
    (hle1l_b : ∀ val, isLe1 (cleanRestrict1 b val (.core l)) = 1)
    (hle1r_a : ∀ val, isLe1 (cleanRestrict1 a val (.core r)) = 1)
    (hle1r_b : ∀ val, isLe1 (cleanRestrict1 b val (.core r)) = 1)
    (hma : ∃ val ll lr, cleanRestrict1 a val (.core l) = .core ll ∧ leafVar? ll = some b ∧
      cleanRestrict1 a val (.core r) = .core lr ∧ leafVar? lr = some b)
    (hmb : ∃ val ll lr, cleanRestrict1 b val (.core l) = .core ll ∧ leafVar? ll = some a ∧
      cleanRestrict1 b val (.core r) = .core lr ∧ leafVar? lr = some a) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  have hadd := muExt_core_add_of_two_le hl2 hr2
  have hmuF : mu (if op then l.and r else l.or r) = mu l + mu r := by cases op <;> exact hadd.2
  have hpt : ∀ i ∈ V,
      8 * (muExt (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
           muExt (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      16 * (isLe1 (cleanRestrict1 i false (.core (if op then l.and r else l.or r))) +
            isLe1 (cleanRestrict1 i true (.core (if op then l.and r else l.or r)))) +
      (if i = a then 24 else 0) + (if i = b then 24 else 0) ≤
      8 * (muExt (cleanRestrict1 i false (.core l)) + muExt (cleanRestrict1 i true (.core l))) +
      8 * (muExt (cleanRestrict1 i false (.core r)) +
        muExt (cleanRestrict1 i true (.core r))) := fun i _ => by
    by_cases hia : i = a
    · subst hia
      rw [ite_eq_left rfl, ite_eq_right hab, Nat.add_zero]
      exact same2_match_pt op l r i b hle1l_a hle1r_a hma
    · by_cases hib : i = b
      · subst hib
        rw [ite_eq_right hia, ite_eq_left rfl, Nat.add_zero]
        exact same2_match_pt op l r i a hle1l_b hle1r_b hmb
      · rw [ite_eq_right hia, ite_eq_right hib, Nat.add_zero]
        have hnil : occurs i l = false := by
          cases ho : occurs i l with
          | false => rfl
          | true =>
            exfalso
            rcases (hoccl i).mp ho with rfl | rfl <;> contradiction
        have h0 := binTheta_zero_of_isLe1_zero op i false l r <| Or.inl <| by
          rw [cleanRestrict1_of_not_occurs i false l hcl hnil]
          exact isLe1_of_two_le hl2
        have h1 := binTheta_zero_of_isLe1_zero op i true l r <| Or.inl <| by
          rw [cleanRestrict1_of_not_occurs i true l hcl hnil]
          exact isLe1_of_two_le hl2
        omega
  have hsum := List.sum_le_sum hpt
  have sa : (V.map fun i => if i = a then 24 else 0).sum = 24 := by
    simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', haV]
  have sb : (V.map fun i => if i = b then 24 else 0).sum = 24 := by
    simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', hbV]
  rw [List.sum_map_add, List.sum_map_add, sum_theta_eq, sa, sb,
      List.sum_map_add, sum_mu8_eq, sum_mu8_eq] at hsum
  rw [hmuF, Nat.mul_add (16 * V.length), Nat.mul_add 25]
  omega

private theorem twig_restrict_ordered {n : Nat} (t : NnfFormula n) (a b : Fin n) (hab : a ≠ b)
    (ht : t.leafCount = 2) (hocc : ∀ u, occurs u t = true ↔ u = a ∨ u = b) (hc : IsClean t) :
    ∃ (opt va vb : Bool) (ta tb : NnfFormula n),
      (∃ x y : NnfFormula n, t = (if opt then .and x y else .or x y) ∧
        ((x = ta ∧ y = tb) ∨ (x = tb ∧ y = ta))) ∧
      leafSat? ta = some (a, va) ∧ leafSat? tb = some (b, vb) ∧
      (∀ val, cleanRestrict1 a val (.core t) =
        if val = va then (if opt then .core tb else .const true)
        else (if opt then .const false else .core tb)) ∧
      (∀ val, cleanRestrict1 b val (.core t) =
        if val = vb then (if opt then .core ta else .const true)
        else (if opt then .const false else .core ta)) := by
  obtain ⟨opt, x, y, rfl, hx, hy⟩ := exists_twig_decomp ht
  obtain ⟨vx0, vx, hsx⟩ : ∃ vx0 vx, leafSat? x = some (vx0, vx) := by
    cases x <;> simp [isLeaf] at hx <;> first | exact ⟨_, true, rfl⟩ | exact ⟨_, false, rfl⟩
  obtain ⟨vy0, vy, hsy⟩ : ∃ vy0 vy, leafSat? y = some (vy0, vy) := by
    cases y <;> simp [isLeaf] at hy <;> first | exact ⟨_, true, rfl⟩ | exact ⟨_, false, rfl⟩
  have hlvx := leafVar?_of_leafSat? hsx
  have hlvy := leafVar?_of_leafSat? hsy
  have hxab : vx0 = a ∨ vx0 = b := (hocc vx0).mp (by
    have hxocc : occurs vx0 x = true := by rw [leafVar?_occurs hlvx vx0]; exact decide_eq_true rfl
    cases opt <;> simp [occurs, hxocc])
  have hyab : vy0 = a ∨ vy0 = b := (hocc vy0).mp (by
    have hyocc : occurs vy0 y = true := by rw [leafVar?_occurs hlvy vy0]; exact decide_eq_true rfl
    cases opt <;> simp [occurs, hyocc])
  have hvxy : vx0 ≠ vy0 := by
    intro e; subst e
    have hsib : SibOK x y := by cases opt <;> exact hc.2.2
    have hny := hsib.1 vx0 hlvx
    rw [leafVar?_occurs hlvy vx0] at hny; simp at hny
  have hres_pair : ∀ (u v : Fin n) (vu vv : Bool),
      leafSat? x = some (u, vu) → leafSat? y = some (v, vv) → u ≠ v →
      (∀ val, cleanRestrict1 u val (.core (if opt then x.and y else x.or y)) =
        if val = vu then (if opt then .core y else .const true)
        else (if opt then .const false else .core y)) ∧
      (∀ val, cleanRestrict1 v val (.core (if opt then x.and y else x.or y)) =
        if val = vv then (if opt then .core x else .const true)
        else (if opt then .const false else .core x)) := fun u v vu vv hsu hsv huv => by
    cases opt
    · obtain ⟨ru, rv⟩ := cleanRestrict1_twig_or hsu hsv huv
      exact ⟨fun val => by simpa only [Bool.false_eq_true, ↓reduceIte] using ru val,
        fun val => by simpa only [Bool.false_eq_true, ↓reduceIte] using rv val⟩
    · obtain ⟨ru, rv⟩ := cleanRestrict1_twig_and hsu hsv huv
      exact ⟨fun val => by simpa only [↓reduceIte] using ru val,
        fun val => by simpa only [↓reduceIte] using rv val⟩
  rcases hxab with hxa | hxb <;> rcases hyab with hya | hyb
  · exact absurd (hxa.trans hya.symm) hvxy
  · subst hxa; subst hyb
    obtain ⟨ra, rb⟩ := hres_pair vx0 vy0 vx vy hsx hsy hab
    exact ⟨opt, vx, vy, x, y, ⟨x, y, rfl, Or.inl ⟨rfl, rfl⟩⟩, hsx, hsy, ra, rb⟩
  · subst hxb; subst hya
    obtain ⟨rb, ra⟩ := hres_pair vx0 vy0 vx vy hsx hsy hab.symm
    exact ⟨opt, vy, vx, y, x, ⟨x, y, rfl, Or.inr ⟨rfl, rfl⟩⟩, hsy, hsx, ra, rb⟩
  · exact absurd (hxb.trans hyb.symm) hvxy

private theorem twig_branch_le_72 {n : Nat} (opF : Bool) (x : Fin n) (El Er : ExtFormula n)
    (hl : (∃ c, El = .const c) ∨ (∃ l, El = .core l ∧ leafVar? l = some x))
    (hr : (∃ c, Er = .const c) ∨ (∃ r, Er = .core r ∧ leafVar? r = some x)) :
    let Ef := if opF then fixAnd (clCore (n := n)) El Er else fixOr (clCore (n := n)) El Er
    8 * muExt Ef + 16 * isLe1 Ef ≤ 72 := by
  intro Ef
  rcases hl with ⟨cl, rfl⟩ | ⟨l, rfl, hvl⟩ <;> rcases hr with ⟨cr, rfl⟩ | ⟨r, rfl, hvr⟩
  · cases opF <;> cases cl <;> cases cr <;>
      simp [Ef, fixOr, fixAnd, mkOr, mkAnd, muExt, isLe1_const]
  · have hrf : isLeaf r = true := by
      rw [isLeaf_iff_leafVar?, hvr]
      rfl
    cases opF <;> cases cl <;>
      simp [Ef, fixOr, fixAnd, mkOr, mkAnd, muExt, isLe1_const, mu_leaf hrf, isLe1_of_leaf hrf]
  · have hlf : isLeaf l = true := by
      rw [isLeaf_iff_leafVar?, hvl]
      rfl
    cases opF <;> cases cr <;>
      simp [Ef, fixOr, fixAnd, mkOr, mkAnd, muExt, isLe1_const, mu_leaf hlf, isLe1_of_leaf hlf]
  · have hlf : isLeaf l = true := by
      rw [isLeaf_iff_leafVar?, hvl]
      rfl
    have hrf : isLeaf r = true := by
      rw [isLeaf_iff_leafVar?, hvr]
      rfl
    cases opF
    · have h := fixOr_theta_same_litVar l r x hvl hvr
      dsimp only at h
      rw [isLe1_of_leaf hlf, isLe1_of_leaf hrf, mu_leaf hlf, mu_leaf hrf] at h
      dsimp only [Ef]
      rw [ite_eq_right Bool.false_ne_true]
      omega
    · have h := fixAnd_theta_same_litVar l r x hvl hvr
      dsimp only at h
      rw [isLe1_of_leaf hlf, isLe1_of_leaf hrf, mu_leaf hlf, mu_leaf hrf] at h
      dsimp only [Ef]
      rw [ite_eq_left rfl]
      omega

private theorem fixGate_litOpp_const {n : Nat} (opF : Bool) (u v : NnfFormula n)
    (h : litOpp u v = true) :
    (if opF then fixAnd (clCore (n := n)) (.core u) (.core v)
     else fixOr (clCore (n := n)) (.core u) (.core v)) = .const (!opF) := by
  rcases litOpp_some h with ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> cases opF <;>
    simp [fixAnd, fixAndCore, fixOr, fixOrCore, leafSat?, occurs, extApply_clCore,
      restrict1_var_self, restrict1_nvar_self, cleanExt, mkAnd, mkOr]

private theorem isComplementaryTwigPair_symm {n : Nat} (a b c d : NnfFormula n) :
    (isComplementaryTwigPair a b c d = isComplementaryTwigPair a b d c) ∧
    (isComplementaryTwigPair a b c d = isComplementaryTwigPair b a c d) := by
  constructor
  · simp only [isComplementaryTwigPair]; exact Bool.or_comm _ _
  · simp only [isComplementaryTwigPair]; rw [Bool.or_comm]; simp only [Bool.and_comm]

private theorem fixAnd_const_false_L {n : Nat} (E : ExtFormula n) :
    fixAnd (clCore (n := n)) (.const false) E = .const false := rfl

private theorem fixAnd_const_false_R {n : Nat} (E : ExtFormula n) :
    fixAnd (clCore (n := n)) E (.const false) = .const false := by
  cases E with | const b => cases b <;> rfl | core _ => rfl

private theorem fixOr_const_true_L {n : Nat} (E : ExtFormula n) :
    fixOr (clCore (n := n)) (.const true) E = .const true := rfl

private theorem fixOr_const_true_R {n : Nat} (E : ExtFormula n) :
    fixOr (clCore (n := n)) E (.const true) = .const true := by
  cases E with | const b => cases b <;> rfl | core _ => rfl

private theorem fixAnd_consts_eq {n : Nat} (a b : Bool) :
    ∃ c : Bool, fixAnd (clCore (n := n)) (.const a) (.const b) = .const c := by
  cases a <;> cases b <;> exact ⟨_, rfl⟩

private theorem fixOr_consts_eq {n : Nat} (a b : Bool) :
    ∃ c : Bool, fixOr (clCore (n := n)) (.const a) (.const b) = .const c := by
  cases a <;> cases b <;> exact ⟨_, rfl⟩

private theorem ite_not_eq_bool {α : Type} (b : Bool) (x y : α) :
    (if (!b) = b then x else y) = y :=
  ite_eq_right (by cases b <;> decide)

private theorem ite_self_bool {α : Type} (b : Bool) (x y : α) :
    (if b = b then x else y) = x :=
  ite_eq_left rfl

private theorem twig_same2_same_lit_const {n : Nat} (F : NnfFormula n) (opF opL opR : Bool)
    (hopL : opL = !opF) (hopR : opR = !opF) (l r : NnfFormula n)
    (hgate : ∀ x val, cleanRestrict1 x val (.core F) =
      if opF then fixAnd (clCore (n := n))
        (cleanRestrict1 x val (.core l)) (cleanRestrict1 x val (.core r))
      else fixOr (clCore (n := n))
        (cleanRestrict1 x val (.core l)) (cleanRestrict1 x val (.core r)))
    (u : Fin n) (lu ru lw rw : NnfFormula n) (vlu vru : Bool)
    (hslu : leafSat? lu = some (u, vlu)) (hsru : leafSat? ru = some (u, vru))
    (hLru : ∀ val, cleanRestrict1 u val (.core l) =
      if val = vlu then (if opL then .core lw else .const true)
      else (if opL then .const false else .core lw))
    (hRru : ∀ val, cleanRestrict1 u val (.core r) =
      if val = vru then (if opR then .core rw else .const true)
      else (if opR then .const false else .core rw))
    (ho_u : litOpp lu ru = false) :
    (∃ c, cleanRestrict1 u (if opF then vlu else !vlu) (.core F) = .const c) ∧
    (litOpp lw rw = true →
      cleanRestrict1 u (!(if opF then vlu else !vlu)) (.core F) = .const (!opF)) := by
  have hvlu := leafVar?_of_leafSat? hslu
  have hvru := leafVar?_of_leafSat? hsru
  have hlu_eq : lu = ru := litOpp_false_eq hvlu hvru ho_u
  have hvru_eq : vru = vlu := by
    rw [← hlu_eq, hslu] at hsru; cases hsru; rfl
  constructor
  · cases opF
    · rw [hopL, Bool.not_false] at hLru; rw [hopR, Bool.not_false] at hRru
      rw [ite_eq_right Bool.false_ne_true]
      rw [hgate, ite_eq_right Bool.false_ne_true, hLru (!vlu), hRru (!vlu), hvru_eq]
      rw [ite_not_eq_bool, ite_not_eq_bool, ite_eq_left rfl, ite_eq_left rfl]
      exact fixOr_consts_eq false false
    · rw [hopL, Bool.not_true] at hLru; rw [hopR, Bool.not_true] at hRru
      rw [ite_eq_left rfl]
      rw [hgate, ite_eq_left rfl, hLru vlu, hRru vlu, hvru_eq]
      rw [ite_self_bool, ite_self_bool, ite_eq_right Bool.false_ne_true,
        ite_eq_right Bool.false_ne_true]
      exact fixAnd_consts_eq true true
  · intro ho_w
    cases opF
    · rw [hopL, Bool.not_false] at hLru; rw [hopR, Bool.not_false] at hRru
      rw [ite_eq_right Bool.false_ne_true, Bool.not_not]
      rw [hgate, ite_eq_right Bool.false_ne_true, hLru vlu, hRru vlu, hvru_eq]
      rw [ite_self_bool, ite_self_bool, ite_eq_left rfl, ite_eq_left rfl]
      exact fixGate_litOpp_const false lw rw ho_w
    · rw [hopL, Bool.not_true] at hLru; rw [hopR, Bool.not_true] at hRru
      rw [ite_eq_left rfl]
      rw [hgate, ite_eq_left rfl, hLru (!vlu), hRru (!vlu), hvru_eq]
      rw [ite_not_eq_bool, ite_not_eq_bool, ite_eq_right Bool.false_ne_true,
        ite_eq_right Bool.false_ne_true]
      exact fixGate_litOpp_const true lw rw ho_w

private theorem twig_same2_opp_false_le_224 {n : Nat} (F : NnfFormula n) (opF opL opR : Bool)
    (hopL : opL = !opF) (hopR : opR = !opF) (l r : NnfFormula n)
    (sc : Fin n → Bool → Nat)
    (hgate : ∀ x val, cleanRestrict1 x val (.core F) =
      if opF then fixAnd (clCore (n := n))
        (cleanRestrict1 x val (.core l)) (cleanRestrict1 x val (.core r))
      else fixOr (clCore (n := n))
        (cleanRestrict1 x val (.core l)) (cleanRestrict1 x val (.core r)))
    (hsc_const : ∀ x val cb, cleanRestrict1 x val (.core F) = .const cb → sc x val = 16)
    (u w : Fin n) (lu ru lw rw : NnfFormula n) (vlu vru vlw vrw : Bool)
    (hslu : leafSat? lu = some (u, vlu)) (hsru : leafSat? ru = some (u, vru))
    (hslw : leafSat? lw = some (w, vlw)) (hsrw : leafSat? rw = some (w, vrw))
    (hLru : ∀ val, cleanRestrict1 u val (.core l) =
      if val = vlu then (if opL then .core lw else .const true)
      else (if opL then .const false else .core lw))
    (hRru : ∀ val, cleanRestrict1 u val (.core r) =
      if val = vru then (if opR then .core rw else .const true)
      else (if opR then .const false else .core rw))
    (hLrw : ∀ val, cleanRestrict1 w val (.core l) =
      if val = vlw then (if opL then .core lu else .const true)
      else (if opL then .const false else .core lu))
    (hRrw : ∀ val, cleanRestrict1 w val (.core r) =
      if val = vrw then (if opR then .core ru else .const true)
      else (if opR then .const false else .core ru))
    (ho_u : litOpp lu ru = false)
    (hsc_u : ∀ val, sc u val ≤ 72) (hsc_w : ∀ val, sc w val ≤ 72) :
    sc u false + sc u true + (sc w false + sc w true) ≤ 224 := by
  have h88 : ∀ (x : Fin n) (vx : Bool),
      (∀ val, sc x val ≤ 72) → sc x vx = 16 → sc x false + sc x true ≤ 88 := by
    intro x vx h72 h16
    have := h72 false; have := h72 true
    cases vx <;> omega
  obtain ⟨⟨cu, hcu⟩, hnotu⟩ := twig_same2_same_lit_const F opF opL opR hopL hopR l r hgate
    u lu ru lw rw vlu vru hslu hsru hLru hRru ho_u
  have hsku : sc u (if opF then vlu else !vlu) = 16 := hsc_const u _ cu hcu
  by_cases ho_w : litOpp lw rw = true
  · have hsku2 : sc u (!(if opF then vlu else !vlu)) = 16 :=
      hsc_const u _ (!opF) (hnotu ho_w)
    have hu32 : sc u false + sc u true = 32 := by
      generalize hk : (if opF then vlu else !vlu) = k at hsku hsku2
      cases k <;> simp only [Bool.not_false, Bool.not_true] at hsku2 <;> omega
    have hw0 := hsc_w false; have hw1 := hsc_w true
    omega
  · have ho_wf : litOpp lw rw = false := by
      cases ho : litOpp lw rw
      · rfl
      · exact absurd ho ho_w
    obtain ⟨⟨cw, hcw⟩, _⟩ := twig_same2_same_lit_const F opF opL opR hopL hopR l r hgate
      w lw rw lu ru vlw vrw hslw hsrw hLrw hRrw ho_wf
    have hskw : sc w (if opF then vlw else !vlw) = 16 := hsc_const w _ cw hcw
    have hu88 := h88 u (if opF then vlu else !vlu) hsc_u hsku
    have hw88 := h88 w (if opF then vlw else !vlw) hsc_w hskw
    omega

private theorem twig_same2_ab_sum_le_224 {n : Nat}
    (F : NnfFormula n) (opF opL opR : Bool) (l r : NnfFormula n)
    (sc : Fin n → Bool → Nat)
    (hgate : ∀ x val, cleanRestrict1 x val (.core F) =
      if opF then fixAnd (clCore (n := n)) (cleanRestrict1 x val (.core l))
        (cleanRestrict1 x val (.core r))
      else fixOr (clCore (n := n)) (cleanRestrict1 x val (.core l))
        (cleanRestrict1 x val (.core r)))
    (hsc_const : ∀ x val cb, cleanRestrict1 x val (.core F) = .const cb → sc x val = 16)
    (a b : Fin n) (hab : a ≠ b)
    (vla vlb vra vrb : Bool) (la lb ra rb lx ly rx ry : NnfFormula n)
    (hLeq : l = if opL then lx.and ly else lx.or ly)
    (hReq : r = if opR then rx.and ry else rx.or ry)
    (hLxy : (lx = la ∧ ly = lb) ∨ (lx = lb ∧ ly = la))
    (hRxy : (rx = ra ∧ ry = rb) ∨ (rx = rb ∧ ry = ra))
    (hsla : leafSat? la = some (a, vla)) (hslb : leafSat? lb = some (b, vlb))
    (hsra : leafSat? ra = some (a, vra)) (hsrb : leafSat? rb = some (b, vrb))
    (hLra : ∀ val, cleanRestrict1 a val (.core l) =
      if val = vla then (if opL then .core lb else .const true)
      else (if opL then .const false else .core lb))
    (hLrb : ∀ val, cleanRestrict1 b val (.core l) =
      if val = vlb then (if opL then .core la else .const true)
      else (if opL then .const false else .core la))
    (hRra : ∀ val, cleanRestrict1 a val (.core r) =
      if val = vra then (if opR then .core rb else .const true)
      else (if opR then .const false else .core rb))
    (hRrb : ∀ val, cleanRestrict1 b val (.core r) =
      if val = vrb then (if opR then .core ra else .const true)
      else (if opR then .const false else .core ra))
    (hnx : isXnor2Bool (if opF then l.and r else l.or r) = false)
    (hsc_a : ∀ val, sc a val ≤ 72) (hsc_b : ∀ val, sc b val ≤ 72) :
    sc a false + sc a true + (sc b false + sc b true) ≤ 224 := by
  have hvla := leafVar?_of_leafSat? hsla
  have hvlb := leafVar?_of_leafSat? hslb
  have hof16 : (∃ va, sc a va = 16) → (∃ vb, sc b vb = 16) →
      sc a false + sc a true + (sc b false + sc b true) ≤ 224 := by
    rintro ⟨va, hva⟩ ⟨vb, hvb⟩
    have haF := hsc_a false
    have haT := hsc_a true
    have hbF := hsc_b false
    have hbT := hsc_b true
    cases va <;> cases vb <;> omega
  have hsame_op_16 : ∀ (opSide : Bool) (u : Fin n) (vu : Bool) (other : NnfFormula n)
      (isLeft : Bool),
      opSide = opF →
      (∀ val, cleanRestrict1 u val (.core (if isLeft then l else r)) =
        if val = vu then (if opSide then .core other else .const true)
        else (if opSide then .const false else .core other)) →
      ∃ v, sc u v = 16 := by
    intro opSide u vu other isLeft hEq hSide
    subst hEq
    cases opSide
    · refine ⟨vu, hsc_const u vu true ?_⟩
      rw [hgate, ite_eq_right Bool.false_ne_true]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hSide
        simp only [hSide vu, ↓reduceIte, fixOr_const_true_R]
      · simp only [↓reduceIte] at hSide
        simp only [hSide vu, ↓reduceIte, Bool.false_eq_true, fixOr_const_true_L]
    · refine ⟨!vu, hsc_const u (!vu) false ?_⟩
      have hne : (!vu) ≠ vu := by cases vu <;> decide
      rw [hgate, ite_eq_left rfl]
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hSide
        simp only [hSide (!vu), hne, ↓reduceIte, fixAnd_const_false_R]
      · simp only [↓reduceIte] at hSide
        simp only [hSide (!vu), hne, ↓reduceIte, fixAnd_const_false_L]
  by_cases hLF : opL = opF
  · exact hof16 (hsame_op_16 opL a vla lb true hLF hLra) (hsame_op_16 opL b vlb la true hLF hLrb)
  · by_cases hRF : opR = opF
    · exact hof16 (hsame_op_16 opR a vra rb false hRF hRra)
        (hsame_op_16 opR b vrb ra false hRF hRrb)
    · have hopL : opL = !opF := by cases opL <;> cases opF <;> simp_all
      have hopR : opR = !opF := by cases opR <;> cases opF <;> simp_all
      have hpair_false : isComplementaryTwigPair la lb ra rb = false := by
        have hxy_f : isComplementaryTwigPair lx ly rx ry = false := by
          cases opF <;>
            simp only [Bool.false_eq_true, ↓reduceIte, hopL, hopR, Bool.not_false,
              Bool.not_true] at hnx hLeq hReq <;>
            rw [hLeq, hReq] at hnx <;>
            rcases hLxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simpa only [isXnor2Bool, hvla, hvlb, decide_eq_true hab, decide_eq_true hab.symm,
              Bool.true_and] using hnx
        rcases hLxy with ⟨hlx, hly⟩ | ⟨hlx, hly⟩ <;> rcases hRxy with ⟨hrx, hry⟩ | ⟨hrx, hry⟩
        · rw [hlx, hly, hrx, hry] at hxy_f; exact hxy_f
        · rw [hlx, hly, hrx, hry] at hxy_f
          rw [(isComplementaryTwigPair_symm la lb ra rb).1]; exact hxy_f
        · rw [hlx, hly, hrx, hry] at hxy_f
          rw [(isComplementaryTwigPair_symm la lb ra rb).2]; exact hxy_f
        · rw [hlx, hly, hrx, hry] at hxy_f
          rw [(isComplementaryTwigPair_symm la lb ra rb).1,
            (isComplementaryTwigPair_symm la lb rb ra).2]
          exact hxy_f
      have hopp_or : litOpp la ra = false ∨ litOpp lb rb = false := by
        simp only [isComplementaryTwigPair, Bool.or_eq_false_iff,
          Bool.and_eq_false_iff] at hpair_false
        exact hpair_false.1
      rcases hopp_or with ho_a | ho_b
      · exact twig_same2_opp_false_le_224 F opF opL opR hopL hopR l r sc hgate hsc_const
          a b la ra lb rb vla vra vlb vrb hsla hsra hslb hsrb hLra hRra hLrb hRrb ho_a hsc_a hsc_b
      · have hb224 := twig_same2_opp_false_le_224 F opF opL opR hopL hopR l r sc hgate hsc_const
          b a lb rb la ra vlb vrb vla vra hslb hsrb hsla hsra hLrb hRrb hLra hRra ho_b hsc_b hsc_a
        omega

private theorem mu_of_leafCount_two {n : Nat} {G : NnfFormula n} (hG : G.leafCount = 2) :
    mu G = 16 := by
  have := two_mul_tw_le_leafCount G
  have := tw_pos_of_two_le_leafCount G (by omega)
  unfold mu
  omega

private theorem twig_same2_sc_le_72 {n : Nat} (F : NnfFormula n) (opF opL opR : Bool)
    (l r : NnfFormula n) (u w : Fin n) (vuL vuR : Bool) (lw rw : NnfFormula n)
    (hgate : ∀ x val, cleanRestrict1 x val (.core F) =
      if opF then fixAnd (clCore (n := n)) (cleanRestrict1 x val (.core l))
        (cleanRestrict1 x val (.core r))
      else fixOr (clCore (n := n)) (cleanRestrict1 x val (.core l))
        (cleanRestrict1 x val (.core r)))
    (hlw : leafVar? lw = some w) (hrw : leafVar? rw = some w)
    (hLu : ∀ val, cleanRestrict1 u val (.core l) =
      if val = vuL then (if opL then .core lw else .const true)
      else (if opL then .const false else .core lw))
    (hRu : ∀ val, cleanRestrict1 u val (.core r) =
      if val = vuR then (if opR then .core rw else .const true)
      else (if opR then .const false else .core rw)) (val : Bool) :
    8 * muExt (cleanRestrict1 u val (.core F)) + 16 * isLe1 (cleanRestrict1 u val (.core F)) ≤
      72 := by
  rw [hgate u val]
  apply twig_branch_le_72 opF w
  · rw [hLu val]
    split <;> cases opL <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨lw, rfl, hlw⟩
  · rw [hRu val]
    split <;> cases opR <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨rw, rfl, hrw⟩

private theorem sum_two_var_theta {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (a b : Fin n) (hab : a ≠ b) (haV : a ∈ V) (hbV : b ∈ V) (c : Nat)
    (hother : ∀ i ∈ V, i ≠ a → i ≠ b →
      (8 * muExt (cleanRestrict1 i false (.core F)) +
          16 * isLe1 (cleanRestrict1 i false (.core F))) +
        (8 * muExt (cleanRestrict1 i true (.core F)) +
          16 * isLe1 (cleanRestrict1 i true (.core F))) = c) :
    let sc : Fin n → Bool → Nat := fun x val =>
      8 * muExt (cleanRestrict1 x val (.core F)) + 16 * isLe1 (cleanRestrict1 x val (.core F))
    8 * muSum1 V (.core F) + 16 * kLe1 V (.core F) + c + c =
      V.length * c + (sc a false + sc a true) + (sc b false + sc b true) := by
  intro sc
  have hpt : ∀ i ∈ V,
      (sc i false + sc i true) + (if i = a then c else 0) + (if i = b then c else 0) =
      c + (if i = a then sc a false + sc a true else 0) +
        (if i = b then sc b false + sc b true else 0) := by
    intro i hi
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, hab, Nat.add_zero]
      omega
    · by_cases hib : i = b
      · subst hib
        simp only [hia, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [hia, hib, ↓reduceIte, Nat.add_zero]
        exact hother i hi hia hib
  have hsum := congrArg List.sum (List.map_congr_left hpt)
  have hite : ∀ (x : Fin n) (k : Nat), x ∈ V → (V.map fun i => if i = x then k else 0).sum = k :=
    fun x k hx => by simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', hx]
  rw [List.sum_map_add (g := fun i => if i = b then c else 0),
    List.sum_map_add (g := fun i => if i = a then c else 0),
    List.sum_map_add (g := fun i => if i = b then sc b false + sc b true else 0),
    List.sum_map_add (g := fun i => if i = a then sc a false + sc a true else 0),
    List.map_const', List.sum_replicate, smul_eq_mul,
    hite a c haV, hite b c hbV,
    hite a (sc a false + sc a true) haV, hite b (sc b false + sc b true) hbV] at hsum
  have hLHS : (V.map fun i => sc i false + sc i true).sum =
      8 * muSum1 V (.core F) + 16 * kLe1 V (.core F) := by
    have hpt' : ∀ i ∈ V, sc i false + sc i true =
        8 * (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
        16 * (isLe1 (cleanRestrict1 i false (.core F)) + isLe1 (cleanRestrict1 i true (.core F))) :=
      fun i _ => by
        dsimp only [sc]
        omega
    rw [List.map_congr_left hpt', List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
    rfl
  rw [hLHS] at hsum
  exact hsum

private theorem twig_mul_twig_same2_omega {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (opF : Bool)
    (l r : NnfFormula n) (a b : Fin n) (hab : a ≠ b) (haV : a ∈ V) (hbV : b ∈ V)
    (hl : l.leafCount = 2) (hr : r.leafCount = 2) (hcl : IsClean l) (hcr : IsClean r)
    (hcleanF : IsClean (if opF then l.and r else l.or r))
    (hoccl : ∀ u, occurs u l = true ↔ u = a ∨ u = b)
    (hoccr : ∀ u, occurs u r = true ↔ u = a ∨ u = b)
    (hnx : isXnor2Bool (if opF then l.and r else l.or r) = false) :
    8 * muSum1 V (.core (if opF then l.and r else l.or r)) +
      25 * mu (if opF then l.and r else l.or r) +
      16 * kLe1 V (.core (if opF then l.and r else l.or r)) ≤
      16 * V.length * mu (if opF then l.and r else l.or r) := by
  let F := if opF then NnfFormula.and l r else NnfFormula.or l r
  change 8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤ 16 * V.length * mu F
  have hmul : mu l = 16 := mu_of_leafCount_two hl
  have hmur : mu r = 16 := mu_of_leafCount_two hr
  have hadd := @muExt_core_add_of_two_le n l r (by omega) (by omega)
  have hmuF : mu F = 32 := by
    cases opF <;> simp only [F, Bool.false_eq_true, ↓reduceIte] <;> omega
  obtain ⟨opL, vla, vlb, la, lb, ⟨lx, ly, hLeq, hLxy⟩, hsla, hslb, hLra, hLrb⟩ :=
    twig_restrict_ordered l a b hab hl hoccl hcl
  obtain ⟨opR, vra, vrb, ra, rb, ⟨rx, ry, hReq, hRxy⟩, hsra, hsrb, hRra, hRrb⟩ :=
    twig_restrict_ordered r a b hab hr hoccr hcr
  let sc : Fin n → Bool → Nat := fun x val =>
    8 * muExt (cleanRestrict1 x val (.core F)) + 16 * isLe1 (cleanRestrict1 x val (.core F))
  have hgate : ∀ x val, cleanRestrict1 x val (.core F) =
      if opF then fixAnd (clCore (n := n)) (cleanRestrict1 x val (.core l))
        (cleanRestrict1 x val (.core r))
      else fixOr (clCore (n := n)) (cleanRestrict1 x val (.core l))
        (cleanRestrict1 x val (.core r)) := fun x val => by
    cases opF
    · exact cleanRestrict1_or x val l r
    · exact cleanRestrict1_and x val l r
  have hsc_a : ∀ val, sc a val ≤ 72 := twig_same2_sc_le_72 F opF opL opR l r a b vla vra lb rb
    hgate (leafVar?_of_leafSat? hslb) (leafVar?_of_leafSat? hsrb) hLra hRra
  have hsc_b : ∀ val, sc b val ≤ 72 := twig_same2_sc_le_72 F opF opL opR l r b a vlb vrb la ra
    hgate (leafVar?_of_leafSat? hsla) (leafVar?_of_leafSat? hsra) hLrb hRrb
  have hsc_const : ∀ x val cb, cleanRestrict1 x val (.core F) = .const cb → sc x val = 16 := by
    intro x val cb h
    dsimp only [sc]
    rw [h, muExt, isLe1_const]
  have hAL := twig_same2_ab_sum_le_224 F opF opL opR l r sc hgate hsc_const a b hab
    vla vlb vra vrb la lb ra rb lx ly rx ry hLeq hReq hLxy hRxy
    hsla hslb hsra hsrb hLra hLrb hRra hRrb hnx hsc_a hsc_b
  have hother : ∀ i ∈ V, i ≠ a → i ≠ b → sc i false + sc i true = 512 := fun i _ hia hib => by
    have hne : occurs i F = false := by
      have hnl : occurs i l = false := by
        cases ho : occurs i l with
        | false => rfl
        | true =>
          exfalso
          rcases (hoccl i).mp ho with rfl | rfl <;> contradiction
      have hnr : occurs i r = false := by
        cases ho : occurs i r with
        | false => rfl
        | true =>
          exfalso
          rcases (hoccr i).mp ho with rfl | rfl <;> contradiction
      cases opF <;> simp [F, occurs, hnl, hnr]
    dsimp only [sc]
    rw [cleanRestrict1_of_not_occurs i false F hcleanF hne,
        cleanRestrict1_of_not_occurs i true F hcleanF hne]
    have hL4 : F.leafCount = 4 := by
      cases opF <;> simp [F, NnfFormula.leafCount, hl, hr]
    rw [isLe1_of_two_le (by omega), muExt, hmuF]
  have hsum_A := sum_two_var_theta V hnd F a b hab haV hbV 512 hother
  change 8 * muSum1 V (.core F) + 16 * kLe1 V (.core F) + 512 + 512 =
    V.length * 512 + (sc a false + sc a true) + (sc b false + sc b true) at hsum_A
  have hdist : 16 * V.length * 32 = V.length * 512 := by ac_rfl
  rw [hmuF, hdist]
  omega

private theorem bad2Var_same2_omega {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (a b : Fin n) (hab : a ≠ b) (haV : a ∈ V) (hbV : b ∈ V)
    (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r) (hcleanF : IsClean (if op then l.and r else l.or r))
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hoccl : ∀ u, occurs u l = true ↔ u = a ∨ u = b)
    (hoccr : ∀ u, occurs u r = true ↔ u = a ∨ u = b)
    (hl_t : l.leafCount = 2 ∨ isXnor2Bool l = true)
    (hr_t : r.leafCount = 2 ∨ isXnor2Bool r = true)
    (hle1l_a : ∀ val, isLe1 (cleanRestrict1 a val (.core l)) = 1)
    (hle1l_b : ∀ val, isLe1 (cleanRestrict1 b val (.core l)) = 1)
    (hle1r_a : ∀ val, isLe1 (cleanRestrict1 a val (.core r)) = 1)
    (hle1r_b : ∀ val, isLe1 (cleanRestrict1 b val (.core r)) = 1)
    (hwl_a : ∃ val ll, cleanRestrict1 a val (.core l) = .core ll ∧ leafVar? ll = some b)
    (hwl_b : ∃ val ll, cleanRestrict1 b val (.core l) = .core ll ∧ leafVar? ll = some a)
    (hwr_a : ∃ val lr, cleanRestrict1 a val (.core r) = .core lr ∧ leafVar? lr = some b)
    (hwr_b : ∃ val lr, cleanRestrict1 b val (.core r) = .core lr ∧ leafVar? lr = some a)
    (hsuppL : SupportedOn V (.core l)) (hsuppR : SupportedOn V (.core r))
    (hnx : isXnor2Bool (if op then l.and r else l.or r) = false) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  have hmatch_of_xnor : ∀ (X : NnfFormula n),
      IsClean X → SupportedOn V (.core X) → isXnor2Bool X = true →
      (∀ u, occurs u X = true ↔ u = a ∨ u = b) →
      (∀ val, ∃ w, cleanRestrict1 a val (.core X) = .core w ∧ leafVar? w = some b) ∧
      (∀ val, ∃ w, cleanRestrict1 b val (.core X) = .core w ∧ leafVar? w = some a) := by
    intro X hcX hsuppX hxX hoccX0
    obtain ⟨-, x, y, hxy_ne, -, -, hoccX, hxa, hxb⟩ := xnor2_stats V hnd X hcX hsuppX hxX
    have hx_ab := (hoccX0 x).mp ((hoccX x).mpr (Or.inl rfl))
    have hy_ab := (hoccX0 y).mp ((hoccX y).mpr (Or.inr rfl))
    rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl
    · exact absurd rfl hxy_ne
    · exact ⟨hxa, hxb⟩
    · exact ⟨hxb, hxa⟩
    · exact absurd rfl hxy_ne
  by_cases hxl : isXnor2Bool l = true
  · obtain ⟨hla, hlb⟩ := hmatch_of_xnor l hcl hsuppL hxl hoccl
    have hma : ∃ val ll lr, cleanRestrict1 a val (.core l) = .core ll ∧ leafVar? ll = some b ∧
        cleanRestrict1 a val (.core r) = .core lr ∧ leafVar? lr = some b := by
      obtain ⟨val, lr, hlr, hvlr⟩ := hwr_a
      obtain ⟨ll, hll, hvll⟩ := hla val
      exact ⟨val, ll, lr, hll, hvll, hlr, hvlr⟩
    have hmb : ∃ val ll lr, cleanRestrict1 b val (.core l) = .core ll ∧ leafVar? ll = some a ∧
        cleanRestrict1 b val (.core r) = .core lr ∧ leafVar? lr = some a := by
      obtain ⟨val, lr, hlr, hvlr⟩ := hwr_b
      obtain ⟨ll, hll, hvll⟩ := hlb val
      exact ⟨val, ll, lr, hll, hvll, hlr, hvlr⟩
    exact same2_match_bad2Var V hnd op l r a b hab haV hbV hl2 hr2 hcl hSl hSr hoccl
      hle1l_a hle1l_b hle1r_a hle1r_b hma hmb
  · by_cases hxr : isXnor2Bool r = true
    · obtain ⟨hra, hrb⟩ := hmatch_of_xnor r hcr hsuppR hxr hoccr
      have hma : ∃ val ll lr, cleanRestrict1 a val (.core l) = .core ll ∧ leafVar? ll = some b ∧
          cleanRestrict1 a val (.core r) = .core lr ∧ leafVar? lr = some b := by
        obtain ⟨val, ll, hll, hvll⟩ := hwl_a
        obtain ⟨lr, hlr, hvlr⟩ := hra val
        exact ⟨val, ll, lr, hll, hvll, hlr, hvlr⟩
      have hmb : ∃ val ll lr, cleanRestrict1 b val (.core l) = .core ll ∧ leafVar? ll = some a ∧
          cleanRestrict1 b val (.core r) = .core lr ∧ leafVar? lr = some a := by
        obtain ⟨val, ll, hll, hvll⟩ := hwl_b
        obtain ⟨lr, hlr, hvlr⟩ := hrb val
        exact ⟨val, ll, lr, hll, hvll, hlr, hvlr⟩
      exact same2_match_bad2Var V hnd op l r a b hab haV hbV hl2 hr2 hcl hSl hSr hoccl
        hle1l_a hle1l_b hle1r_a hle1r_b hma hmb
    · have hl_two : l.leafCount = 2 := by
        rcases hl_t with h2 | hx
        · exact h2
        · exact absurd hx hxl
      have hr_two : r.leafCount = 2 := by
        rcases hr_t with h2 | hx
        · exact h2
        · exact absurd hx hxr
      exact twig_mul_twig_same2_omega V hnd op l r a b hab haV hbV hl_two hr_two hcl hcr hcleanF
        hoccl hoccr hnx

private theorem bad2Var_mul_bad2Var {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r) (hcleanF : IsClean (if op then l.and r else l.or r))
    (hsuppL : SupportedOn V (.core l)) (hsuppR : SupportedOn V (.core r))
    (hbl : IsBad2Var V l) (hbr : IsBad2Var V r)
    (hnx : isXnor2Bool (if op then l.and r else l.or r) = false) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  obtain ⟨hSl, -, hl_t, a, b, hab, haV, hbV, hoccl, hle1l_a, hle1l_b, hwl_a, hwl_b⟩ := hbl
  obtain ⟨hSr, -, hr_t, c, d, hcd, hcV, hdV, hoccr, hle1r_c, hle1r_d, hwr_c, hwr_d⟩ := hbr
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      exact bad2Var_same2_omega V hnd op l r a b hab haV hbV hl2 hr2 hcl hcr hcleanF
        hSl hSr hoccl hoccr hl_t hr_t hle1l_a hle1l_b hle1r_c hle1r_d hwl_a hwl_b hwr_c hwr_d
        hsuppL hsuppR hnx
    · exact bad2Var_share1_aux V hnd op l r a b d hab hcd hbd haV hbV hdV hl2 hr2 hcl hcr
        hSl hSr hoccl hoccr hwl_b hwr_d
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        exact bad2Var_same2_omega V hnd op l r a b hab haV hbV hl2 hr2 hcl hcr hcleanF
          hSl hSr hoccl (fun u => by rw [hoccr u, Or.comm]) hl_t hr_t
          hle1l_a hle1l_b hle1r_d hle1r_c hwl_a hwl_b hwr_d hwr_c hsuppL hsuppR hnx
      · exact bad2Var_share1_aux V hnd op l r a b c hab hcd.symm hbc haV hbV hcV hl2 hr2 hcl hcr
          hSl hSr hoccl (fun u => by rw [hoccr u, Or.comm]) hwl_b hwr_c
    · by_cases hbc : b = c
      · subst hbc
        exact bad2Var_share1_aux V hnd op l r b a d hab.symm hcd had hbV haV hdV hl2 hr2 hcl hcr
          hSl hSr (fun u => by rw [hoccl u, Or.comm]) hoccr hwl_a hwr_d
      · by_cases hbd : b = d
        · subst hbd
          exact bad2Var_share1_aux V hnd op l r b a c hab.symm hcd.symm hac hbV haV hcV hl2 hr2 hcl
            hcr
            hSl hSr (fun u => by rw [hoccl u, Or.comm]) (fun u => by rw [hoccr u, Or.comm]) hwl_a
              hwr_c
        · apply bad2Var_disjoint_omega V op l r hl2 hr2 hcl hcr hSl hSr
          intro i _
          by_cases hia : i = a
          · subst hia; right
            cases ho : occurs i r with
            | false => rfl
            | true => exfalso; rcases (hoccr i).mp ho with rfl | rfl <;> contradiction
          · by_cases hib : i = b
            · subst hib; right
              cases ho : occurs i r with
              | false => rfl
              | true => exfalso; rcases (hoccr i).mp ho with rfl | rfl <;> contradiction
            · left
              cases ho : occurs i l with
              | false => rfl
              | true => exfalso; rcases (hoccl i).mp ho with rfl | rfl <;> contradiction

private def PzInv {n : Nat} (V : List (Fin n)) (F : NnfFormula n) : Prop :=
  (8 * muSum1 V (.core F) + 25 * mu F ≤ 16 * V.length * mu F) ∧
  (isXnor2Bool F = false → 4 ≤ F.leafCount →
    8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤ 16 * V.length * mu F) ∧
  (F.leafCount = 3 →
    8 * muSum1 V (.core F) + 25 * mu F + 33 ≤ 16 * V.length * mu F ∧
    8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤ 16 * V.length * mu F + 15) ∧
  ((F.leafCount = 2 ∨ isXnor2Bool F = true) → IsBad2Var V F)

private theorem pz_omega_one_leaf {n : Nat} (V : List (Fin n)) (hnd : V.Nodup)
    (op litOnLeft : Bool) (l r : NnfFormula n)
    (hcl : IsClean l) (hcr : IsClean r) (hsib : SibOK l r)
    (hsuppl : SupportedOn V (.core l)) (hsuppr : SupportedOn V (.core r))
    (hlit1 : (if litOnLeft then l else r).leafCount = 1)
    (hsib3 : 3 ≤ (if litOnLeft then r else l).leafCount)
    (ihs : PzInv V (if litOnLeft then r else l)) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  let lit := if litOnLeft then l else r
  let sib := if litOnLeft then r else l
  have hsib3' : 3 ≤ sib.leafCount := hsib3
  have ihs' : PzInv V sib := ihs
  have hll : isLeaf lit = true := (leafCount_eq_one_iff_isLeaf lit).mp hlit1
  obtain ⟨a, ha⟩ : ∃ a, leafVar? lit = some a := by
    rw [isLeaf_iff_leafVar?] at hll
    exact Option.isSome_iff_exists.mp hll
  have ha_occ : occurs a lit = true := by
    rw [leafVar?_occurs ha a]
    exact decide_eq_true rfl
  have haV : a ∈ V := by
    cases litOnLeft
    · simp only [lit, Bool.false_eq_true, ↓reduceIte] at ha_occ
      exact hsuppr a ha_occ
    · simp only [lit, ↓reduceIte] at ha_occ
      exact hsuppl a ha_occ
  have hstep_fn : ∀ neg_s,
      (8 * muSum1 V (.core sib) + 25 * mu sib + 16 * kLe1 V (.core sib) ≤
        16 * V.length * mu sib + neg_s) →
      8 * muSum1 V (.core (if op then l.and r else l.or r)) +
        25 * mu (if op then l.and r else l.or r) +
        16 * kLe1 V (.core (if op then l.and r else l.or r)) + 8 * mu sib ≤
        16 * V.length * mu (if op then l.and r else l.or r) + neg_s + 79 := by
    intro neg_s hOms
    cases litOnLeft
    · simp only [lit, sib, Bool.false_eq_true, ↓reduceIte] at ha hsib3' hOms ⊢
      have hstep := one_leaf_step_R V hnd l r a (by omega) ha hcl (hsib.2 a ha) haV neg_s hOms
      cases op
      · exact hstep.2
      · exact hstep.1
    · simp only [lit, sib, ↓reduceIte] at ha hsib3' hOms ⊢
      have hstep := one_leaf_step_L V hnd l r a ha (by omega) hcr (hsib.1 a ha) haV neg_s hOms
      cases op
      · exact hstep.2
      · exact hstep.1
  by_cases hsx : isXnor2Bool sib = true
  · have hstep := hstep_fn 64 (ihs'.2.2.2 (Or.inr hsx)).2.1
    rw [mu_of_isXnor2Bool hsx] at hstep
    omega
  · have hsx_f : isXnor2Bool sib = false := by cases h : isXnor2Bool sib <;> simp_all
    have hmus16 : 16 ≤ mu sib := mu_ge_16_of_two_le (by omega)
    by_cases hs3eq : sib.leafCount = 3
    · have hstep := hstep_fn 15 (ihs'.2.2.1 hs3eq).2
      omega
    · have hstep := hstep_fn 0 (ihs'.2.1 hsx_f (by omega))
      omega

private theorem pz_omega_two_ge2 {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r) (hc : IsClean (if op then l.and r else l.or r))
    (hsuppl : SupportedOn V (.core l)) (hsuppr : SupportedOn V (.core r))
    (hxf : isXnor2Bool (if op then l.and r else l.or r) = false)
    (ihl : PzInv V l) (ihr : PzInv V r) :
    8 * muSum1 V (.core (if op then l.and r else l.or r)) +
      25 * mu (if op then l.and r else l.or r) +
      16 * kLe1 V (.core (if op then l.and r else l.or r)) ≤
      16 * V.length * mu (if op then l.and r else l.or r) := by
  have hlr := two_ge2_omega_side V op true l r hl2 hr2
  have hrl := two_ge2_omega_side V op false l r hl2 hr2
  simp only [↓reduceIte, Bool.false_eq_true] at hlr hrl
  by_cases hr4 : 4 ≤ r.leafCount ∧ isXnor2Bool r = false
  · have hOmr := ihr.2.1 hr4.2 hr4.1
    have hSl := ihl.1
    rw [hlr.2, Nat.mul_add (16 * V.length), Nat.mul_add 25]
    omega
  · by_cases hl4 : 4 ≤ l.leafCount ∧ isXnor2Bool l = false
    · have hOml := ihl.2.1 hl4.2 hl4.1
      have hSr := ihr.1
      rw [hrl.2, Nat.mul_add (16 * V.length), Nat.mul_add 25]
      omega
    · have hsmall : ∀ (G : NnfFormula n), 2 ≤ G.leafCount →
          ¬ (4 ≤ G.leafCount ∧ isXnor2Bool G = false) →
          G.leafCount = 3 ∨ (G.leafCount = 2 ∨ isXnor2Bool G = true) := by
        intro G hG2 hnot
        by_cases h3 : G.leafCount = 3
        · exact Or.inl h3
        · right
          by_cases h2 : G.leafCount = 2
          · exact Or.inl h2
          · right
            cases h : isXnor2Bool G with
            | true => rfl
            | false => exact absurd ⟨by omega, h⟩ hnot
      rcases hsmall l hl2 hl4 with hl3 | hlb <;> rcases hsmall r hr2 hr4 with hr3 | hrb
      · have hSl := (ihl.2.2.1 hl3).1
        have hOmr := (ihr.2.2.1 hr3).2
        rw [hlr.2, Nat.mul_add (16 * V.length), Nat.mul_add 25]
        omega
      · have h3 := three_leaf_stats V hnd l hcl hsuppl hl3
        exact bad2Var_threeLeaf_omega V hnd op false l r hl2 hr2 hcr (ihr.2.2.2 hrb)
          h3.2.1 h3.2.2
      · have h3 := three_leaf_stats V hnd r hcr hsuppr hr3
        exact bad2Var_threeLeaf_omega V hnd op true l r hl2 hr2 hcl (ihl.2.2.2 hlb)
          h3.2.1 h3.2.2
      · exact bad2Var_mul_bad2Var V hnd op l r hl2 hr2 hcl hcr hc hsuppl hsuppr
          (ihl.2.2.2 hlb) (ihr.2.2.2 hrb) hxf

/-- Strong-induction shrinkage and `kLe1`-slack invariant across clean formulas with `2 ≤ L`:
nonnegative slack-adjusted shrinkage on formulas of at least `4` leaves outside `isXnor2Bool`,
nonnegative unadjusted shrinkage on all `2 ≤ L`, and exact defect bounds on `2`-leaf twigs,
`3`-leaf formulas, and `2`-variable `4`-leaf XOR/XNOR formulas. -/
private theorem pz_omega_nonneg {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) :
    ∀ k : Nat, ∀ F : NnfFormula n,
      F.leafCount ≤ k → IsClean F → SupportedOn V (.core F) → 2 ≤ F.leafCount → PzInv V F := by
  intro k
  induction k with
  | zero =>
    intro F hFk _ _ hL2
    omega
  | succ k ih =>
    intro F hFk hc hsupp hL2
    by_cases hL2eq : F.leafCount = 2
    · have hbad := twig_stats V hnd F hc hsupp hL2eq
      exact ⟨hbad.1, fun _ h4 => by omega, fun h3 => by omega, fun _ => hbad⟩
    · by_cases hL3eq : F.leafCount = 3
      · obtain ⟨hS, hOm, _⟩ := three_leaf_stats V hnd F hc hsupp hL3eq
        refine ⟨by omega, fun _ h4 => by omega, fun _ => ⟨hS, hOm⟩, fun hbad => ?_⟩
        rcases hbad with h2 | hx
        · omega
        · have := leafCount_of_isXnor2Bool hx
          omega
      · have hL4 : 4 ≤ F.leafCount := by omega
        by_cases hx : isXnor2Bool F = true
        · have hbad := (xnor2_stats V hnd F hc hsupp hx).1
          refine ⟨hbad.1, fun hxf _ => ?_, fun h3 => by omega, fun _ => hbad⟩
          rw [hx] at hxf
          exact Bool.noConfusion hxf
        · have hxf : isXnor2Bool F = false := by cases h : isXnor2Bool F <;> simp_all
          have hOm : 8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤
              16 * V.length * mu F := by
            have hdecomp : ∃ op : Bool, ∃ l r : NnfFormula n,
                (if op then NnfFormula.and l r else NnfFormula.or l r) = F := by
              cases F with
              | var _ | nvar _ => simp [NnfFormula.leafCount] at hL4
              | and l r => exact ⟨true, l, r, rfl⟩
              | or l r => exact ⟨false, l, r, rfl⟩
            obtain ⟨op, l, r, rfl⟩ := hdecomp
            have hlpos := nnfFormula_leafCount_pos l
            have hrpos := nnfFormula_leafCount_pos r
            have hFleaf : (if op then l.and r else l.or r).leafCount = l.leafCount + r.leafCount :=
              by cases op <;> rfl
            have hcl : IsClean l := by cases op <;> exact hc.1
            have hcr : IsClean r := by cases op <;> exact hc.2.1
            have hsib : SibOK l r := by cases op <;> exact hc.2.2
            have hsuppl : SupportedOn V (.core l) := fun u hu => by
              dsimp only [extOccurs] at hu
              apply hsupp u
              cases op <;> simp [extOccurs, occurs, hu]
            have hsuppr : SupportedOn V (.core r) := fun u hu => by
              dsimp only [extOccurs] at hu
              apply hsupp u
              cases op <;> simp [extOccurs, occurs, hu]
            by_cases hl1 : l.leafCount = 1
            · exact pz_omega_one_leaf V hnd op true l r hcl hcr hsib hsuppl hsuppr hl1
                (by simp; omega) (ih r (by omega) hcr hsuppr (by omega))
            · by_cases hr1 : r.leafCount = 1
              · exact pz_omega_one_leaf V hnd op false l r hcl hcr hsib hsuppl hsuppr hr1
                  (by simp; omega) (ih l (by omega) hcl hsuppl (by omega))
              · exact pz_omega_two_ge2 V hnd op l r (by omega) (by omega) hcl hcr hc hsuppl hsuppr
                  hxf (ih l (by omega) hcl hsuppl (by omega))
                  (ih r (by omega) hcr hsuppr (by omega))
          refine ⟨by omega, fun _ _ => hOm, fun h3 => by omega, fun hbad => ?_⟩
          rcases hbad with h2 | hx'
          · omega
          · rw [hx'] at hxf
            exact Bool.noConfusion hxf

/-- **One-step weighted-twig shrinkage (`Γ = 25 / 16`)**: for every clean extended formula `E`
supported on a duplicate-free variable list `V`, summing `μ_ext(cleanRestrict1 i b E)` over
`(i, b) ∈ V × Bool` satisfies
`8 * muSum1 V E + 25 * muExt E ≤ 16 * V.length * muExt E + 63` (clean-room rational two-weight
bound, after [Paterson and Zwick, Section 2][PatersonZwick1993]). -/
theorem pz_one_step_all {n : Nat} (V : List (Fin n)) (hnd : V.Nodup) (E : ExtFormula n)
    (hc : IsCleanExt E) (hsupp : SupportedOn V E) :
    8 * muSum1 V E + 25 * muExt E ≤ 16 * V.length * muExt E + 63 := by
  cases E with
  | const cb =>
    have h0 : muSum1 V (.const cb) = 0 := by
      unfold muSum1
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        rfl
    rw [h0, muExt]; omega
  | core F =>
    by_cases h1 : F.leafCount = 1
    · have hlf : isLeaf F = true := (leafCount_eq_one_iff_isLeaf F).mp h1
      obtain ⟨a, ha⟩ : ∃ a, leafVar? F = some a := by
        cases F <;> simp [isLeaf] at hlf <;> exact ⟨_, rfl⟩
      have hocc_a : occurs a F = true := by rw [leafVar?_occurs ha a]; exact decide_eq_true rfl
      have haV : a ∈ V := hsupp a hocc_a
      have ha_zero : muExt (cleanRestrict1 a false (.core F)) +
          muExt (cleanRestrict1 a true (.core F)) = 0 := by
        rcases leafVar?_some ha with rfl | rfl <;>
          simp [cleanRestrict1, restrictExt, restrict1_var_self, restrict1_nvar_self, cleanExt,
            muExt]
      have hoth : ∀ i ∈ V, i ≠ a →
          muExt (cleanRestrict1 i false (.core F)) +
            muExt (cleanRestrict1 i true (.core F)) = 14 := fun i _ hia => by
        have hne : occurs i F = false := by
          rw [leafVar?_occurs ha i]; simp only [decide_eq_false_iff_not]; exact fun h => hia h.symm
        rw [cleanRestrict1_of_not_occurs i false F hc hne,
            cleanRestrict1_of_not_occurs i true F hc hne]
        simp [muExt, mu_leaf hlf]
      have hpt : ∀ i ∈ V,
          (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
            (if i = a then 14 else 0) = 14 := fun i hi => by
        by_cases hia : i = a
        · subst hia; rw [ite_eq_left rfl, ha_zero, Nat.zero_add]
        · rw [ite_eq_right hia, hoth i hi hia]
      have hsum := congrArg List.sum (List.map_congr_left hpt)
      have hsingle : (V.map fun i => if i = a then 14 else 0).sum = 14 := by
        simp [← List.sum_toFinset _ hnd, Finset.sum_ite_eq', haV]
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, hsingle] at hsum
      change muSum1 V (.core F) + 14 = V.length * 14 at hsum
      have hvlen : 1 ≤ V.length := List.length_pos_of_mem haV
      have hdist : 16 * V.length * 7 = V.length * 14 * 8 := by ac_rfl
      rw [muExt, mu_leaf hlf, hdist]; omega
    · have hpos := nnfFormula_leafCount_pos F
      have h2 : 2 ≤ F.leafCount := by omega
      have h := (pz_omega_nonneg V hnd F.leafCount F (Nat.le_refl _) hc hsupp h2).1
      simp only [muExt]; omega

end Cslib.Circuits.Boolean.PatersonZwick
