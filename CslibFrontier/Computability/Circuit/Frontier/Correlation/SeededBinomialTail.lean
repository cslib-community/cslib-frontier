/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BoundedWitnesses
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededCut

/-!
# Binomial witness tails after fixing visible seed bits

A circuit cut and its crossing states are chosen before the last visible inputs are fixed.
On every fixed suffix, feasible crossing states still define rectangles on the remaining data
coordinates. This lets the average witness-tail estimate be applied slice by slice without
specializing or rebuilding the circuit.

## Main results

* `Network.abs_correlation_fixedSuffix_le_of_binomialTail` bounds a fixed visible-seed slice
  from the feasible-state tail of one network cut.
* `abs_correlation_quadForm_fixedSuffix_le_of_witnessTail` pays instead with the accepting-witness
  tail of a circuit whose genuinely hidden input length remains arbitrary.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

variable {V E : Type*} [Finite E]

private theorem binomial_choose_sum_width_fixedSuffix (w d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), (2 ^ w : ℕ).choose j) ≤ 2 ^ ((w + 1) * d) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (d + 1), (2 ^ w : ℕ) ^ d := by
      refine Finset.sum_le_sum fun j hj => (Nat.choose_le_pow _ _).trans ?_
      exact Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_range, pow_mul, pow_succ, mul_pow,
        mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := d))

private theorem binomialTail_of_gap_fixedSuffix {a N K B r δ T : ℝ} {d w : ℕ}
    (ha : |a| ≤ 1) (hn : 0 < N) (hk : 0 < K) (hr : 0 ≤ r)
    (hb : B ≤ 2 ^ ((w + 1) * d)) (hB : 0 ≤ B)
    (hT : T ≤ δ * N) (ht : 0 ≤ T)
    (hgap : 2 ^ ((w + 1) * d + d + 3) ≤ r ^ 2 * K)
    (hc : |a| * N ≤ 2 * T +
      2 * √(B * (N * 2 ^ d + (2 ^ (d + 1) - 1) * T) * N / K)) :
    |a| ≤ 2 * δ + r := by
  by_cases hδ : 1 ≤ 2 * δ
  · exact ha.trans (hδ.trans (le_add_of_nonneg_right hr))
  let M := N * 2 ^ d + (2 ^ (d + 1) - 1) * T
  have hm : M ≤ 2 ^ (d + 1) * N := by
    have h2 : 2 * T ≤ N := by
      linarith only [hT, mul_lt_mul_of_pos_right (lt_of_not_ge hδ) hn]
    unfold M
    rw [pow_succ]
    linarith only [ht, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ d)]
  have hs : 2 * √(B * M * N / K) ≤ r * N := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ hk).mpr ?_⟩
    calc
      B * M * N ≤ (2 ^ ((w + 1) * d) * (2 ^ (d + 1) * N)) * N := by
        apply mul_le_mul_of_nonneg_right _ hn.le
        exact (mul_le_mul_of_nonneg_left hm hB).trans
          (mul_le_mul_of_nonneg_right hb (by positivity))
      _ = 2 ^ ((w + 1) * d + d + 3) * (N ^ 2 / 4) := by
        rw [pow_add _ _ 3, pow_add, pow_succ]
        ring
      _ ≤ r ^ 2 * K * (N ^ 2 / 4) := mul_le_mul_of_nonneg_right hgap (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul, mul_assoc]
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num)) hs)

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
  refine binomialTail_of_gap_fixedSuffix
    (B := ∑ j ∈ Finset.range (d + 1),
      ((2 ^ (N.edgeCut L).ncard).choose j : ℝ))
    (T := ∑ x : Fin n → Bool,
      (((N.feasibleCutStates L (Fin.append x z)).ncard - 1).choose d : ℝ))
    (r := r) (δ := δ) (abs_correlation_le_one _ _) (by positivity) (by positivity)
    hr ?_ (by positivity) ht (by positivity) hgap (H.trans ?_)
  · exact_mod_cast binomial_choose_sum_width_fixedSuffix (N.edgeCut L).ncard d
  · have hcoef : (2 : ℝ) ^ d - 1 ≤ 2 ^ (d + 1) - 1 := by
      rw [pow_succ]
      linarith [show (0 : ℝ) ≤ 2 ^ d by positivity]
    gcongr

/-- Charge the accepting-witness tail on one fixed visible-seed slice of a circuit. The cut is
chosen in the network that hides only the final `t` witness inputs, so neither the cut nor its
crossing-state space depends on the seed `z`. -/
theorem abs_correlation_quadForm_fixedSuffix_le_of_witnessTail {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c)) (z : Fin k → Bool)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin t → Bool |
        c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hgap : (2 : ℝ) ^
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin t → Bool,
        c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc}| ≤ 2 * δ + r := by
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hacc : {x : Fin n → Bool | Fin.append x z ∈ N.accepted} =
      {x | ∃ y : Fin t → Bool,
        c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc} := by
    ext x
    simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one, Set.mem_ofPred_eq]
  rw [← hacc]
  refine N.abs_correlation_fixedSuffix_le_of_binomialTail L z Q hd hr ?_ hgap
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) ht
  exact_mod_cast Nat.choose_le_choose d (Nat.sub_le_sub_right
    (ncard_feasibleCutStates_le_witnesses c I Acc L (Fin.append x z)) 1)

/-- Average a raw accepting-witness tail over all visible seeds. The circuit cut and its data
partition are fixed before the seed; only the quadratic form and its rank may depend on the seed.
Seeds in `B` are charged by their density. -/
theorem abs_correlation_seededQuadForms_le_of_witnessTail {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    (B : Set (Fin k → Bool)) (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (n + k))
    (hgap : ∀ z ∉ B, (2 : ℝ) ^
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q z + (Q z)ᵀ).cutRank
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation S
      {u | ∃ y : Fin t → Bool, c.eval I (Fin.append u y) 0 ∈ Acc}| ≤
        2 * δ + r + B.ncard / (2 : ℝ) ^ k := by
  classical
  let a := fun z : Fin k → Bool => ∑ x : Fin n → Bool,
    (({y : Fin t → Bool |
      c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)
  let δz := fun z => a z / (2 : ℝ) ^ n
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have ha (z) : 0 ≤ a z := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have htail : (∑ z, a z) = ∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ) := by
    rw [← Equiv.sum_comp ((Equiv.prodComm _ _).trans (Fin.appendEquiv (α := Bool) n k)),
      Fintype.sum_prod_type]
    rfl
  apply abs_correlation_le_of_append_of_average S _ B (fun z => 2 * δz z)
  · intro z
    exact mul_nonneg (by norm_num) (div_nonneg (ha z) hpow.le)
  · exact hr
  · have heq : (∑ z, 2 * δz z) = 2 * (∑ z, a z) / 2 ^ n := by
      dsimp only [δz]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      ring
    rw [heq, div_le_iff₀ hpow, htail]
    have ht' := ht
    rw [pow_add] at ht'
    have hk0 : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hn0 : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith only [ht', hk0, hn0]
  · intro z hz
    have hs : {x | Fin.append x z ∈ S} = {x | BitString.quadForm (Q z) x} :=
      Set.ext fun x => hS x z
    rw [hs]
    have htz : a z ≤ δz z * 2 ^ n := by
      change a z ≤ (a z / 2 ^ n) * 2 ^ n
      rw [div_mul_cancel₀ _ hpow.ne']
    exact abs_correlation_quadForm_fixedSuffix_le_of_witnessTail c I Acc L z (Q z) hd hr htz
      (hgap z hz)

end Cslib.Circuits.Frontier
