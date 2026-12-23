/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Tables
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Halfway
import CslibFrontier.Foundations.CryptoNotes.Probability.Concentration.Jensen
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.KullbackLeibler
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Foundations.CryptoNotes.Probability.Uniform
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Field

/-!
# Removal for tables with uniform decoys

The variable that lies halfway between a table and its true entry reveals the true entry and half of
the decoys, without
telling which is which. The paper's Lemma 3.5 reveals exactly half of the table. Here each decoy is
revealed independently
with probability `1/2`, as in Section 2.5. The bound is the same, and the tables may have any
length.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset Law _root_.Real

namespace Removal

variable {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ]

omit [Fintype J] [Fintype Λ] in
theorem tableWith_eq_pi [Finite J] [Finite Λ] (y : J × Λ) : tableWith y = .pi fun j =>
    if j = y.1 then .pure y.2 else unif Λ := by
  have := Fintype.ofFinite J
  have := Fintype.ofFinite Λ
  rw [← funext (Function.update_apply (fun _ => unif Λ) y.1 (.pure y.2)), pi_update, ← unif_pi]
  rfl

theorem mass_tableWith [DecidableEq Λ] (y : J × Λ) (x : J → Λ) :
    (tableWith y).mass x = (if x y.1 = y.2 then 1 else 0)
        * (1 / Fintype.card Λ : ℝ) ^ (Fintype.card J - 1) := by
  rw [tableWith_eq_pi, mass_pi, ← mul_prod_erase _ _ (mem_univ y.1), ite_eq_left rfl, mass_pure,
    prod_congr rfl (g := fun _ =>
        (1 / Fintype.card Λ : ℝ)) fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj), mass_unif],
    prod_const, card_erase_of_mem (mem_univ _), card_univ]
  simp only [eq_comm]

/-- The entries of `x` at the positions in `S`. -/
def reveal (x : J → Λ) (S : J → Bool) : J → Option Λ := fun j => if S j then some (x j) else none

/-- The halfway variable reveals `x` on a random set that contains the true position. -/
def revealHalf (y : J × Λ) (x : J → Λ) : Law (J → Option Λ) := (tableWith (y.1,
    true)).map (reveal x)

omit [Fintype Λ] [Nonempty Λ] in
theorem mass_revealHalf [DecidableEq Λ] (y : J × Λ) (x : J → Λ) (z : J → Option Λ) :
    (revealHalf y x).mass z =
      if reveal x (fun j =>
          (z j).isSome) = z then (tableWith (y.1, true)).mass fun j => (z j).isSome else 0 := by
  have positions : Function.LeftInverse (fun z j =>
      (z j).isSome) (reveal x) := fun S => funext fun j => by
    cases h : S j <;> simp [reveal, h]
  split_ifs with consistent
  · rw [← mass_map_of_injective _ positions.injective, consistent, revealHalf]
  · exact (tableWith (y.1, true)).pr_eq_zero fun S (same : reveal x S = z) =>
      consistent (same ▸ congrArg (reveal x) (positions S))

variable [Nonempty J]

omit [Fintype J] [Fintype Λ] in
/-- Given the table, the position is uniform. -/
theorem isReverse_tableWith [Finite J] [Finite Λ] : IsReverse (unif (J × Λ)) tableWith fun x =>
    law fun j => (j, x j) := by
  have := Fintype.ofFinite J
  have := Fintype.ofFinite Λ
  have tableFirst (φ : J × Λ → (J → Λ) → ℝ) : ((unif (J × Λ)).ex fun y => (tableWith y).ex (φ y)) =
      (unif (J → Λ)).ex fun x => (unif J).ex fun j => φ (j, x j) x := by
    rw [ex_unif_pair, ex_comm (unif (J → Λ))]
    refine ex_congr _ fun j => ?_
    rw [unif_pi, ex_pi_update _ j, ← unif_pi, ex_comm]
    simp only [Function.update_self, tableWith, ex_law]
  exact Law.ext' fun φ =>
      by simp only [joint, ex_bind, ex_map, ex_law, tableFirst, ex_const, Prod.swap]

/-- For a random set `S` that contains `j`, the mean of `|J| / |S|` is at most 2. -/
theorem ex_card_div_size_le (j : J) :
    ((tableWith (j, true)).ex fun S => Fintype.card J / ∑ i, if S i then (1 : ℝ) else 0) ≤ 2 := by
  -- Let each nonempty set share one unit among its elements. By symmetry all positions receive the
  -- same total.
  let share (i : J) (S : J → Bool) : ℝ := (if S i then 1 else 0) / ∑ i, if S i then 1 else 0
  have symmetric (i : J) : ∑ S, share i S = ∑ S, share j S :=
    Fintype.sum_equiv ((Equiv.swap i j).arrowCongr (.refl Bool)) _ _ fun S => by
      change _ = (if S (Equiv.swap i j j) then 1 else 0) / ∑ k,
          if S (Equiv.swap i j k) then (1 : ℝ) else 0
      rw [Equiv.swap_apply_right, Equiv.sum_comp (Equiv.swap i j) fun k =>
          if S k then (1 : ℝ) else 0]
  have total : Fintype.card J * ∑ S, share j S ≤ 2 ^ (Fintype.card J - 1 + 1) := calc
    _ = ∑ S, ∑ i, share i S := by rw [sum_comm, sum_congr rfl fun i _ => symmetric i]; simp
    _ ≤ ∑ _ : J → Bool, 1 := sum_le_sum fun S _ => (sum_div ..).symm.trans_le (div_self_le_one _)
    _ = _ := by simp [Nat.sub_add_cancel Fintype.card_pos]
  calc _ = (Fintype.card J * ∑ S, share j S) / 2 ^ (Fintype.card J - 1) := by
        rw [ex_eq_sum_mass, mul_sum, sum_div]
        refine sum_congr rfl fun S _ => ?_
        simp only [mass_tableWith, share, Fintype.card_bool, Nat.cast_ofNat, div_pow, one_pow]
        ring
    _ ≤ 2 := by rwa [div_le_iff₀ (by positivity), ← pow_succ']

omit [Fintype J] in
/-- A random set that contains `j` tells at most one bit about `j`. -/
theorem klAtMost_randomSet [Finite J] (j : J) : KLAtMost (tableWith (j,
    true)) ((unif J).bind fun i =>
    tableWith (i, true)) (log 2) := by
  have := Fintype.ofFinite J
  have sub := support_subset_support_bind (fun i => tableWith (i, true)) (mem_support_unif j)
  have ratio (S) (hS : S ∈ (tableWith (j, true)).support) :
      (tableWith (j, true)).mass S / ((unif J).bind fun i => tableWith (i, true)).mass S =
        Fintype.card J / ∑ i, if S i then (1 : ℝ) else 0 := by
    have contains : S j = true := by
      obtain ⟨_, rfl⟩ := mem_support_law.1 hS
      exact Function.update_self ..
    simp only [mass_bind, mass_tableWith, ex_mul_const, contains, ite_true]
    rw [mul_div_mul_right _ _ (by simp), ex_unif, one_div_div]
  have pos (S) (hS : S ∈ (tableWith (j, true)).support) := ratio_pos sub hS
  obtain ⟨S, hS, below⟩ := (tableWith (j, true)).exists_mem_le_ex fun S =>
    (tableWith (j, true)).mass S / ((unif J).bind fun i => tableWith (i, true)).mass S
  refine ⟨sub, (jensen_log _ pos).trans (log_le_log ((pos S hS).trans_le below) ?_)⟩
  exact (ex_congr_support _ ratio).trans_le (ex_card_div_size_le j)

omit [Fintype Λ] in
theorem isHalfway_revealHalf [Finite Λ] : IsHalfway (unif (J × Λ)) tableWith revealHalf 0 (1 / 2)
    (log 2) where
  indep z := by
    have := Fintype.ofFinite Λ
    classical
    -- Given `z`, the true entry is any revealed entry, and the table is any table that agrees with
    -- `z`.
    refine ⟨fun y => (unif (J × Λ)).mass y * (if z y.1 = some y.2 then 1 else 0), fun x =>
      if reveal x (fun j =>
          (z j).isSome) = z then (1 / Fintype.card Λ * (1 / 2) : ℝ) ^ (Fintype.card J - 1) else 0,
      fun y x => ?_⟩
    dsimp only
    rw [mass_revealHalf, mass_tableWith, mass_tableWith, mul_pow]
    by_cases consistent : reveal x (fun j => (z j).isSome) = z
    · have entry : (if (z y.1).isSome then some (x y.1) else none) = z y.1 :=
        congrFun consistent y.1
      rw [ite_eq_left consistent, ite_eq_left consistent]
      cases revealed : z y.1 with
      | none => simp
      | some a =>
        obtain rfl : x y.1 = a := by simpa [revealed] using entry
        simp [mul_assoc]
    · simp only [ite_eq_right consistent, mul_zero]
  given_x := by
    -- Given the table, `z` tells only what its set of positions tells.
    refine ⟨_, isReverse_tableWith, fun x Q _ => ?_⟩
    have bound := ((KLAtMost.refl Q).bind fun y _ => (klAtMost_randomSet y.1).map (reveal x)).2
    rw [bind_const, ex_const] at bound
    rwa [zero_mul]
  given_y y := by
    -- Given the true entry, `z` is the result of erasing each decoy with probability `1/2`.
    have entry (j : J) : Contracts (if j = y.1 then .pure y.2 else unif Λ)
        (fun a =>
            (if j = y.1 then .pure true else unif Bool).map fun keep =>
            if keep then some a else none) (1 / 2) 0 := by
      split_ifs
      · exact contracts_pure _ _ _
      · exact contracts_erase _ some none
    have all := Contracts.pi entry
    simp only [mul_zero, pi_map, ← tableWith_eq_pi y, ← tableWith_eq_pi (y.1, true)] at all
    exact all

end Removal

/-- **Lemma 3.5.** Tables with uniform decoys have the removal property, with constants that depend
neither on the lengths of the
tables nor on their alphabets. -/
theorem hasRemoval_tableWith {V : Type} [Fintype V] (J Λ : V → Type) [∀ u, Finite (J u)] [∀ u,
    DecidableEq (J u)]
    [∀ u, Nonempty (J u)] [∀ u, Finite (Λ u)] [∀ u, Nonempty (Λ u)] :
    HasRemoval (.pi fun u =>
        unif (J u × Λ u)) (fun y =>
        .pi fun u => tableWith (y u)) (√2 ^ Fintype.card V) (1 / 4) := by
  have (u : V) : Fintype (J u) := Fintype.ofFinite (J u)
  have (u : V) : Fintype (Λ u) := Fintype.ofFinite (Λ u)
  have halfway := Removal.IsHalfway.pi fun u => Removal.isHalfway_revealHalf (J := J u) (Λ := Λ u)
  have factor : √2 ^ Fintype.card V = exp (Fintype.card V * log 2 / 2) := by
    rw [mul_div_assoc, exp_natCast_mul, ← log_sqrt zero_le_two, exp_log (sqrt_pos.2 two_pos)]
  rw [factor, show (1 / 4 : ℝ) = (1 - (0 + 1 / 2)) / 2 by norm_num]
  exact halfway.hasRemoval le_rfl (by norm_num) (by norm_num)

end MonotoneMatching

end Cslib.CryptoNotes
