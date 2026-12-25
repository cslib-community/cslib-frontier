/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Padding to exponential length in `EXPSPACE`

Polynomial-space computation on an instance `b` paired with unary padding `2 ^ L b`, for an exponent
`L b` computable in unary in polynomial time, gives a problem in `EXPSPACE`
(`Cslib.Complexity.setOf_mem_EXPSPACE_of_computableInPolySpace_pad`, and
`Cslib.Complexity.setOf_mem_EXPSPACE_of_mem_PSPACE_pad` for a language in `PSPACE`). Writing the
padding and running the polynomial-space procedure takes space `2 ^ O(|b| + L b)`, which is
`2 ^ poly(|b|)` because `L b` is polynomial in `|b|`. This is the `EXPSPACE` counterpart of
`Cslib.Complexity.setOf_mem_EXP_of_computableInPolyTime_pad`.

## Main results

* `Cslib.Complexity.setOf_mem_EXPSPACE_of_computableInPolySpace_pad`: polynomial space on instances
  padded by `2 ^ L b`, for a polynomial-time unary exponent `L`, gives `EXPSPACE`.
* `Cslib.Complexity.setOf_mem_EXPSPACE_of_mem_PSPACE_pad`: a `PSPACE` language on instances paired
  with unary padding `2 ^ L b` places the unpadded set in `EXPSPACE`.
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM

/-- **Padding to exponential length in `EXPSPACE`.** If `Ψ` is computable in polynomial space on
pairs of an instance and a unary number, and the exponent `L` is computable in unary in polynomial
time, then `{b | Ψ (b, 2 ^ L b) = true}` lies in `EXPSPACE`. -/
theorem setOf_mem_EXPSPACE_of_computableInPolySpace_pad {β : Type} {encB : β ↪ List Bool}
    {Ψ : β × ℕ → Bool}
    (hΨ : ComputableInPolySpace Ψ (encProd encB encUnary) encBool)
    {L : β → ℕ} (hL : ComputableInPolyTime L encB encUnary) :
    {b | Ψ (b, 2 ^ L b) = true} ∈ EXPSPACE encB := by
  classical
  obtain ⟨S, hS, hΨS⟩ := hΨ.exists_inSpace
  obtain ⟨cS, dS, hcS⟩ := hS.exists_le
  obtain ⟨cL, dL, hcL⟩ := hL.polyBounded.exists_le
  obtain ⟨C, D, hpadO⟩ :=
    ComputableInPolyTime.exists_computableInO_pad (f := id)
      (ComputableInPolyTime.id' (encIn := encProd encB encUnary)) hL
  obtain ⟨t, c, hc, -⟩ := hΨS.comp (ComputableInSpaceWithOutput.of_inO hpadO)
  set E := max D dS
  set K := c * (C + cS * 4 ^ dS + 1)
  have hbound (b : β) :
      c * (C * 2 ^ (D * L b) * ((encB b).length + 1) ^ D + S (b, 2 ^ L b) + 1) ≤
        K * 2 ^ (E * (cL * ((encB b).length + 1) ^ dL + (encB b).length)) := by
    set n := (encB b).length
    set M := E * (L b + n)
    have hpow_n : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hM_le : E * (L b + n) ≤ E * (cL * (n + 1) ^ dL + n) :=
      Nat.mul_le_mul_left E (Nat.add_le_add_right (hcL b) n)
    have hE_M : 2 ^ M ≤ 2 ^ (E * (cL * (n + 1) ^ dL + n)) :=
      Nat.pow_le_pow_right (by norm_num) hM_le
    have hD_term : 2 ^ (D * L b) * (n + 1) ^ D ≤ 2 ^ M := by
      calc 2 ^ (D * L b) * (n + 1) ^ D
          ≤ 2 ^ (D * L b) * (2 ^ n) ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_n D)
        _ = 2 ^ (D * (L b + n)) := by rw [← pow_mul, ← pow_add, mul_add, mul_comm n D]
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hlen : (encProd encB encUnary (b, 2 ^ L b)).length + 1 ≤ 4 * (2 ^ n * 2 ^ L b) := by
      have h1 : n + 1 ≤ 2 ^ n * 2 ^ L b :=
        hpow_n.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have h2 : 2 ^ L b ≤ 2 ^ n * 2 ^ L b := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      enc_len
    have hS_term : S (b, 2 ^ L b) ≤ cS * 4 ^ dS * 2 ^ M := by
      calc S (b, 2 ^ L b)
          ≤ cS * (4 * (2 ^ n * 2 ^ L b)) ^ dS :=
            (hcS _).trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hlen dS))
        _ = cS * 4 ^ dS * 2 ^ (dS * (L b + n)) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, mul_assoc]
            congr 2
            ring
        _ ≤ cS * 4 ^ dS * 2 ^ M :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
              (Nat.mul_le_mul_right _ (le_max_right _ _)))
    have h1_le : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have hinner :
        C * 2 ^ (D * L b) * (n + 1) ^ D + S (b, 2 ^ L b) + 1 ≤ (C + cS * 4 ^ dS + 1) * 2 ^ M := by
      have hC : C * 2 ^ (D * L b) * (n + 1) ^ D ≤ C * 2 ^ M := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C hD_term
      linarith
    calc c * (C * 2 ^ (D * L b) * (n + 1) ^ D + S (b, 2 ^ L b) + 1)
        ≤ c * ((C + cS * 4 ^ dS + 1) * 2 ^ M) := Nat.mul_le_mul_left c hinner
      _ = K * 2 ^ M := by dsimp only [K]; ring
      _ ≤ K * 2 ^ (E * (cL * (n + 1) ^ dL + n)) := Nat.mul_le_mul_left K hE_M
  have hfx : (fun b => Ψ (b, 2 ^ L b)) = indicator {b | Ψ (b, 2 ^ L b) = true} := by
    funext b
    simp [indicator]
  dsimp only [id_eq] at hc
  rw [hfx] at hc
  exact DSPACE_two_pow_subset_EXPSPACE (h := fun n => E * (cL * (n + 1) ^ dL + n)) (by fun_prop)
    (mem_DSPACE_iff.mpr ⟨K, 0, t, decidableInTimeAndSpace_iff.mpr
      ⟨_, hc.mono (fun _ => le_rfl) fun b => by simpa only [Nat.add_zero] using hbound b,
        fun _ => indicator_eq_true_iff.symm⟩⟩)

/-- **Padding a `PSPACE` language to exponential length in `EXPSPACE`.** If `B` is in `PSPACE` on
pairs `(b, N)` with `N` in unary, and `L` is computable in unary in polynomial time, then
`{b | (b, 2 ^ L b) ∈ B}` lies in `EXPSPACE`. -/
theorem setOf_mem_EXPSPACE_of_mem_PSPACE_pad {β : Type} {encB : β ↪ List Bool}
    {B : Set (β × ℕ)} (hB : B ∈ PSPACE (encProd encB encUnary))
    {L : β → ℕ} (hL : ComputableInPolyTime L encB encUnary) :
    {b | (b, 2 ^ L b) ∈ B} ∈ EXPSPACE encB := by
  obtain ⟨Ψ, hΨ, hmem⟩ := mem_PSPACE.mp hB
  simpa only [hmem] using setOf_mem_EXPSPACE_of_computableInPolySpace_pad hΨ hL

end Cslib.Complexity
