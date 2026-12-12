/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededCut

/-!
# Binomial witness tails after fixing visible seed bits

A circuit cut and its crossing states are chosen before the last visible inputs are fixed.
On every fixed suffix, feasible crossing states still define rectangles on the remaining data
coordinates. This lets the average witness-tail estimate be applied slice by slice without
specializing or rebuilding the circuit.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

variable {V E : Type*} [Finite E]

/-- Charge the degree-`d` binomial tail on one visible-seed slice of a fixed network cut.
The cut, crossing-state type and data partition are independent of the fixed suffix. -/
theorem Network.abs_correlation_fixedSuffix_le_of_binomialTail {n k : ℕ}
    (N : Network Bool (Fin (n + k)) V E) (L : Set V) (z : Fin k → Bool)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) {d : ℕ} (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (((N.feasibleCutStates L (Fin.append x z)).ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hgap : (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank (Fin.castAdd k ⁻¹' N.readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | Fin.append x z ∈ N.accepted}| ≤ 2 * δ + r := by
  classical
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let D : Set (Fin n) := Fin.castAdd k ⁻¹' N.readIn L
  let A := fun x : Fin n → Bool => (N.feasibleCutStates L (Fin.append x z)).toFinset
  have ha (x) : (A x).card = (N.feasibleCutStates L (Fin.append x z)).ncard := by
    rw [ncard_eq_toFinset_card']
  have he (x) : Fin.append x z ∈ N.accepted ↔ (A x).card ≠ 0 := by
    rw [ha, ← Nat.pos_iff_ne_zero, Set.ncard_pos]
    exact ⟨fun ⟨α, hα⟩ => ⟨_, α, hα, rfl⟩, fun ⟨_, α, hα, _⟩ => ⟨α, hα⟩⟩
  have hrect (s : N.edgeCut L → Bool) :
      ∃ (U : Set (D → Bool)) (W : Set (↥Dᶜ → Bool)),
        {x | s ∈ A x} = rectangle D U W := by
    let R := {x : Fin n → Bool | s ∈ N.feasibleCutStates L (Fin.append x z)}
    refine ⟨D.domRestrict '' R, Dᶜ.domRestrict '' R, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, A, Set.mem_toFinset]
    constructor
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, x, hx, rfl⟩
    rintro ⟨⟨a, haR, hax⟩, b, hbR, hbx⟩
    rw [N.mem_feasibleCutStates_iff L s]
    refine ⟨⟨Fin.append a z, domRestrict_eq_domRestrict_iff.mpr ?_, haR⟩,
      ⟨Fin.append b z, domRestrict_eq_domRestrict_iff.mpr ?_, hbR⟩⟩
    · apply eqOn_append_right_of_eqOn_preimage z
      exact domRestrict_eq_domRestrict_iff.mp hax
    · apply eqOn_append_right_of_eqOn_preimage z
      intro i hi
      apply domRestrict_eq_domRestrict_iff.mp hbx
      simpa only [D, Set.mem_compl_iff, Set.mem_preimage] using hi
  have H := abs_correlation_quadForm_le_of_binomialTail Q D
    {x | Fin.append x z ∈ N.accepted} A he hrect hd
  simp only [ha, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Set.fintypeCard_eq_ncard, Nat.cast_pow, Nat.cast_ofNat] at H
  dsimp only [D] at H ⊢
  refine binomialTail_of_gap (abs_correlation_le_one _ _) (by positivity) (by positivity)
    hr ?_ (by positivity) ht (by positivity) hgap H
  exact_mod_cast binomial_choose_sum_width (N.edgeCut L).ncard d

end Cslib.Circuits.Frontier
