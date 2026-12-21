/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Rectangle
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic correlation from state separators

A state at layer `t` costs `2 ^ (-ρ(t))`, where `ρ(t)` is the cut rank of the polar matrix
on the coordinates read by then. Pick any finite set of layer-state pairs intercepting every
accepting path outside an exceptional set. Paths may meet several selected states. Deleting one
state at a time partitions the intercepted inputs into rectangles, each for its own cut.

For a Boolean circuit, use a separate layout and separator for each output value. If the total
cost is `K` and the exceptional fraction is `δ`, absolute correlation with the quadratic form
is at most `δ + √((1 - δ) K)`. A layer with at most `W` states per output and rank `r` recovers
the bound `√(2 W / 2^r)` at `δ = 0`. The separator can instead select small subsets of many
layers even when every high-rank layer has large width.

## Main results

* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_stateSeparators` gives the bound
  for two unambiguous read-once programs recognizing complementary sets.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_frontierSeparators` uses tests on
  the actual wire values of a circuit.

These are original finite bounds for the frontier model.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

variable {ι M : Type*} [Fintype ι]

/-- Linearize the rectangle estimate at a common parameter `a` before adding disjoint pieces. -/
private theorem charge_rectangle (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (A : Set (X → Bool)) (B : Set (↥Xᶜ → Bool)) (a : ℝ) :
    2 * a * |signedCount {x | BitString.quadForm Q x} (rectangle X A B)| ≤
      a ^ 2 * (rectangle X A B).ncard +
        2 ^ Fintype.card ι * ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)⁻¹ := by
  rw [mul_assoc]
  apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
  rw [mul_pow, sq_abs, mul_assoc (a ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact_mod_cast sq_signedCount_quadForm_rectangle_mul_le Q X A B

/-- Each path outside `D` hits a selected layer-state pair. Unambiguity lets us charge only
the inputs still present when that state is removed. -/
private theorem charge_separator (Q : Matrix ι ι (ZMod 2)) (D : Set (ι → Bool))
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (P : ReadOnceNBP ι Bool M) (hP : P.Unambiguous)
    (V : Finset (ℕ × M)) (hV : ∀ x ∉ D, ∀ γ, P.IsAcceptingPath x γ →
      ∃ v ∈ V, v.1 ≤ P.length ∧ γ v.1 = v.2) :
    2 * a * |signedCount {x | BitString.quadForm Q x} P.accepted| ≤
      a ^ 2 * P.accepted.ncard + (2 * a - a ^ 2) * (D ∩ P.accepted).ncard +
        2 ^ Fintype.card ι * ∑ v ∈ V, ((2 : ℝ) ^ (Q + Qᵀ).cutRank (P.revealed v.1))⁻¹ := by
  classical
  set S := {x | BitString.quadForm Q x}
  have ha' := ha.1
  have hcoef : 0 ≤ 2 * a - a ^ 2 := by nlinarith [ha.2]
  induction P using
      (_root_.measure fun P : ReadOnceNBP ι Bool M => P.accepted.ncard).wf.induction
      generalizing V with
  | h P ih =>
    by_cases hD : P.accepted ⊆ D
    · rw [inter_eq_self_of_subset_right hD]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      nlinarith only [mul_le_mul_of_nonneg_left (abs_signedCount_le S P.accepted) ha']
    obtain ⟨x, hx, hxD⟩ := not_subset.mp hD
    obtain ⟨⟨t, m⟩, hv, ht, hm⟩ := hV x hxD _ (P.isAcceptingPath_path hx)
    change t ≤ P.length at ht
    change P.path x t = m at hm
    subst m
    let R := P.sweep.peers t x
    have hR : R ⊆ P.accepted := fun _ hy => hy.1
    have hrect := charge_rectangle Q (P.revealed t) (P.sweep.pastSide t x)
      (P.sweep.futureSide t x) a
    rw [← hP.peers_eq_rectangle ht x] at hrect
    have hrest : 2 * a * |signedCount S (P.accepted \ R)| ≤
        a ^ 2 * (P.accepted \ R).ncard + (2 * a - a ^ 2) * (D ∩ P.accepted).ncard +
        2 ^ Fintype.card ι * ∑ v ∈ V.erase (t, P.path x t),
          ((2 : ℝ) ^ (Q + Qᵀ).cutRank (P.revealed v.1))⁻¹ := by
      by_cases hL : 0 < P.length
      · have hacc := hP.accepted_eraseNode_path hL ht x
        have hlt := ncard_lt_ncard (hP.accepted_eraseNode_path_ssubset hL ht hx)
        have hnext := ih _ hlt (hP.eraseNode t (P.path x t)) (V.erase (t, P.path x t))
          (fun y hy γ hγ => by
            obtain ⟨hpath, hmiss⟩ := (P.isAcceptingPath_eraseNode_iff hL ht).mp hγ
            obtain ⟨v, hv', hs, he⟩ := hV y hy γ hpath
            refine ⟨v, Finset.mem_erase.mpr ⟨?_, hv'⟩, hs, he⟩
            rintro rfl
            exact hmiss he)
        rw [hacc] at hnext
        refine hnext.trans (add_le_add_left ?_ _)
        exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
          (ncard_le_ncard (inter_subset_inter_right D sdiff_subset))) hcoef) _
      · have hzero : t = 0 := by omega
        have hempty : P.accepted \ R = ∅ := by
          refine eq_empty_of_forall_notMem fun y hy => hy.2 ⟨hy.1, ?_⟩
          change P.path y t = P.path x t
          rw [hzero, (P.isAcceptingPath_path hy.1).start, (P.isAcceptingPath_path hx).start]
        rw [hempty]
        simp only [signedCount, empty_inter, empty_sdiff, ncard_empty, Nat.cast_zero,
          sub_zero, abs_zero, mul_zero, zero_add]
        positivity
    have hc : ((P.accepted \ R).ncard : ℝ) + R.ncard = P.accepted.ncard := by
      exact_mod_cast ncard_sdiff_add_ncard_of_subset hR
    rw [signedCount_eq_add_sdiff S hR, ← hc, ← Finset.add_sum_erase V _ hv]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    linarith only [hrect, hrest]

/-- Optimize the common linearization parameter. If the exceptions already cover the
correlation there is no division, including when every input is exceptional. -/
private theorem optimize_charge {r δ K : ℝ} (hr : r ≤ 1)
    (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, 2 * a * r ≤ a ^ 2 + (2 * a - a ^ 2) * δ + K) :
    r ≤ δ + Real.sqrt ((1 - δ) * K) := by
  rcases le_or_gt r δ with hle | hlt
  · exact hle.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hd : 0 < 1 - δ := by linarith
  let a := (r - δ) / (1 - δ)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have he : a * (1 - δ) = r - δ := div_mul_cancel₀ _ hd.ne'
  apply sub_le_iff_le_add'.mp
  apply Real.le_sqrt_of_sq_le
  have hk : a * (r - δ) ≤ K := by
    linarith only [h a ha, congrArg (a * ·) he]
  calc
    (r - δ) ^ 2 = (1 - δ) * (a * (r - δ)) := by
      rw [← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk hd.le

/-- **State separators for complementary programs.** Each output has its own read order.
Outside `D`, each accepting path must meet at least one chosen state in the corresponding
program. A state costs the reciprocal of two to the cut rank at its layer, even if the path
visits other chosen states. The exception penalty is linear in the exceptional fraction. -/
theorem abs_correlation_quadForm_le_of_stateSeparators (Q : Matrix ι ι (ZMod 2))
    (f : (ι → Bool) → Bool) (P : Bool → ReadOnceNBP ι Bool M)
    (hP : ∀ b, (P b).Unambiguous) (hf : ∀ b, (P b).accepted = {x | f x = b})
    (D : Set (ι → Bool)) (V : Bool → Finset (ℕ × M))
    (hV : ∀ b, ∀ x ∉ D, ∀ γ, (P b).IsAcceptingPath x γ →
      ∃ v ∈ V b, v.1 ≤ (P b).length ∧ γ v.1 = v.2) :
    let δ := (D.ncard : ℝ) / 2 ^ Fintype.card ι
    |correlation {x | BitString.quadForm Q x} {x | f x}| ≤ δ + Real.sqrt ((1 - δ) *
      ∑ b, ∑ v ∈ V b, ((2 : ℝ) ^ (Q + Qᵀ).cutRank ((P b).revealed v.1))⁻¹) := by
  classical
  set S := {x | BitString.quadForm Q x}
  set T := {x | f x}
  set N : ℝ := 2 ^ Fintype.card ι
  have hN : 0 < N := by positivity
  have hn : (Fintype.card (ι → Bool) : ℝ) = N := by simp [N, Fintype.card_bool]
  have hcorr : correlation S T * N = signedCount S T - signedCount S Tᶜ := by
    rw [← hn, correlation_mul_card_eq_sum, signedCount_eq_sum, signedCount_eq_sum,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ T <;> by_cases k : x ∈ S <;> simp [h, k]
  have ht : (T.ncard : ℝ) + Tᶜ.ncard = N := by
    rw [← Nat.cast_add, ncard_add_ncard_compl, Nat.card_eq_fintype_card, hn]
  have hd : ((D ∩ T).ncard : ℝ) + (D ∩ Tᶜ).ncard = D.ncard := by
    rw [← Nat.cast_add, ← sdiff_eq, ncard_inter_add_ncard_sdiff_eq_ncard]
  apply optimize_charge (abs_correlation_le_one S T)
  intro a ha
  have ha' := ha.1
  have h₁ := charge_separator Q D ha _ (hP true) _ (hV true)
  have h₀ := charge_separator Q D ha _ (hP false) _ (hV false)
  have hfalse : (P false).accepted = Tᶜ := by
    rw [hf]
    ext x
    simp [T]
  rw [hf true] at h₁
  rw [hfalse] at h₀
  have htri : |correlation S T| * N ≤ |signedCount S T| + |signedCount S Tᶜ| := by
    simpa only [← hcorr, abs_mul, abs_of_pos hN] using
      (abs_sub (signedCount S T) (signedCount S Tᶜ))
  apply le_of_mul_le_mul_right _ hN
  rw [mul_assoc (2 * a), Fintype.sum_bool, add_mul, add_mul, mul_assoc (2 * a - a ^ 2),
    div_mul_cancel₀ _ hN.ne']
  refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans ?_
  linarith only [h₁, h₀, congrArg (a ^ 2 * ·) ht, congrArg ((2 * a - a ^ 2) * ·) hd]

/-- **Frontier separators for circuits.** Choose a layout and a set of layer-state pairs
for each output bit. On every input outside `D` the actual circuit trace must match at least
one of the selected frontier assignments for its output. No bound on the number of states at
an entire layer or on gate arities is needed. -/
theorem abs_correlation_quadForm_le_of_frontierSeparators {σ : Signature} {n : ℕ}
    (I : Interpretation σ Bool) (c : Circuit σ n 1) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (π : Bool → Layout (Compiler.Vertex c))
    (V : Bool → Finset (ℕ × (Compiler.Edge c → Option Bool))) (D : Set (Fin n → Bool))
    (hV : ∀ x ∉ D, ∃ v ∈ V (c.eval I x 0), v.1 ≤ Nat.card (Compiler.Vertex c) + 1 ∧
      (Compiler.network c I fun _ => univ).frontierValues (π (c.eval I x 0)) v.1
        (fun e => c.program.trace I x e.signal.val) = v.2) :
    let δ := (D.ncard : ℝ) / 2 ^ n
    |correlation {x | BitString.quadForm Q x} {x | c.eval I x 0}| ≤ δ + Real.sqrt ((1 - δ) *
      ∑ b, ∑ v ∈ V b, ((2 : ℝ) ^ (Q + Qᵀ).cutRank
        ((Compiler.network c I fun _ => univ).revealedBy (π b) v.1))⁻¹) := by
  let N := fun b : Bool => Compiler.network c I fun _ => {b}
  have hf (b : Bool) : ((N b).branchingProgram (π b)).accepted = {x | c.eval I x 0 = b} := by
    rw [Network.accepted_branchingProgram]
    exact accepted_network_eq_eval I {b} c
  have H := abs_correlation_quadForm_le_of_stateSeparators Q (fun x => c.eval I x 0)
    (fun b => (N b).branchingProgram (π b)) (fun b => Compiler.unambiguous_branchingProgram _)
    hf D V (fun b x hx γ hγ => by
      obtain ⟨α, hα, hpath⟩ := (N b).exists_satisfies_of_isAcceptingPath (π b) hγ
      obtain ⟨hb, rfl⟩ := Compiler.satisfies_iff.mp hα
      obtain ⟨v, hv, ht, he⟩ := hV x hx
      have heq : c.eval I x 0 = b := hb 0
      rw [heq] at hv he
      exact ⟨v, hv, ht, (hpath _ ht).trans he⟩)
  simp only [Fintype.card_fin] at H
  exact H

end Cslib.Circuits.Frontier
