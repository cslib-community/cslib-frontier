/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.ModularLattice
import Mathlib.Data.Finset.Image

/-!
# Two chains in a modular lattice

Given a decreasing family `F` and increasing families `g` and `h` with pointwise comparable
entries, take the supremum of `F a ⊓ g a` for indices below `n`
(`Cslib.Order.stair`). In a modular lattice, the meet of the two staircases is the staircase of
the pointwise meet (`Cslib.Order.stair_inf_stair`). The supremum identity only needs comparability
and holds in any lattice with a bottom element (`Cslib.Order.stair_sup_stair`).

This is the identity behind the pair law of two flags in [OpenAI2026HamiltonianPermanent,
Section 9.3]: for the two filtrations, the sums `U_S` of the intersections `F_a ∩ G_b` over an upper
set `S` of the grid intersect as `U_S ∩ U_T = U_{S ∩ T}`, where the paper uses a common adapted
basis.

## Main definitions

* `Cslib.Order.stair`.

## Main results

* `Cslib.Order.stair_eq_sup`: the recursive staircase is a finite supremum.
* `Cslib.Order.stair_inf_stair`, `Cslib.Order.stair_sup_stair`: pointwise meet and supremum rules.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Order

variable {L : Type*} [Lattice L] [OrderBot L]

/-- The staircase sum `⨆_{a < n} F a ⊓ g a`. -/
@[expose] def stair (F g : ℕ → L) : ℕ → L
  | 0 => ⊥
  | n + 1 => (F 0 ⊓ g 0) ⊔ stair (fun a => F (a + 1)) (fun a => g (a + 1)) n

@[simp] theorem stair_zero (F g : ℕ → L) : stair F g 0 = ⊥ := rfl

/-- Split a staircase sum at its first index. -/
theorem stair_succ (F g : ℕ → L) (n : ℕ) :
    stair F g (n + 1) = (F 0 ⊓ g 0) ⊔ stair (fun a => F (a + 1)) (fun a => g (a + 1)) n := rfl

/-- A staircase sum is the finite supremum of its terms. -/
theorem stair_eq_sup : ∀ (n : ℕ) (F g : ℕ → L),
    stair F g n = (Finset.range n).sup fun a => F a ⊓ g a
  | 0, _, _ => by simp
  | n + 1, F, g => by
    rw [stair_succ, stair_eq_sup n, Finset.range_add_one', Finset.sup_insert, Finset.sup_map]
    rfl

private theorem stair_le (F g : ℕ → L) (hF : Antitone F) : ∀ n, stair F g n ≤ F 0
  | 0 => bot_le
  | n + 1 => sup_le inf_le_left
      ((stair_le (fun a => F (a + 1)) (fun a => g (a + 1)) (fun _ _ h => hF (by omega)) n).trans
        (hF (Nat.zero_le 1)))

/-- Staircase sums add pointwise for pointwise comparable families. -/
theorem stair_sup_stair : ∀ (n : ℕ) (F g h : ℕ → L), (∀ a, g a ≤ h a ∨ h a ≤ g a) →
    stair F g n ⊔ stair F h n = stair F (g ⊔ h) n
  | 0, _, _, _, _ => by simp
  | n + 1, F, g, h, hcomp => by
    rw [stair_succ, stair_succ, stair_succ]
    have ih := stair_sup_stair n (fun a => F (a + 1)) (fun a => g (a + 1)) (fun a => h (a + 1))
      fun a => hcomp (a + 1)
    change _ = _ ⊔ stair (fun a => F (a + 1)) ((fun a => g (a + 1)) ⊔ fun a => h (a + 1)) n
    rw [← ih]
    have h0 : F 0 ⊓ (g ⊔ h) 0 = (F 0 ⊓ g 0) ⊔ (F 0 ⊓ h 0) := by
      rcases hcomp 0 with h0 | h0
      · simp only [Pi.sup_apply, sup_eq_right.mpr h0, sup_eq_right.mpr (inf_le_inf_left _ h0)]
      · simp only [Pi.sup_apply, sup_eq_left.mpr h0, sup_eq_left.mpr (inf_le_inf_left _ h0)]
    rw [h0]
    ac_rfl

variable [IsModularLattice L]

/-- One step of the induction, when the first value of `g` is below that of `h`. -/
private theorem step {F : ℕ → L} (hF : Antitone F) (n : ℕ) {h : ℕ → L}
    (hh : Monotone h) {g0 : L} (hgh : g0 ≤ h 0) (X' : L)
    (hX' : X' ≤ F 1) :
    ((F 0 ⊓ g0) ⊔ X') ⊓ ((F 0 ⊓ h 0) ⊔ stair (fun a => F (a + 1)) (fun a => h (a + 1)) (n + 1)) =
      (F 0 ⊓ g0) ⊔ (X' ⊓ stair (fun a => F (a + 1)) (fun a => h (a + 1)) (n + 1)) := by
  set Y' := stair (fun a => F (a + 1)) (fun a => h (a + 1)) (n + 1)
  have hY' : Y' ≤ F 1 := stair_le _ _ (fun _ _ h => hF (by omega)) (n + 1)
  have hβ : (F 0 ⊓ h 0) ⊓ F 1 ≤ Y' := by
    have : (F 0 ⊓ h 0) ⊓ F 1 = F 1 ⊓ h 0 := by
      rw [inf_right_comm, inf_eq_right.mpr (hF (by omega) : F 1 ≤ F 0)]
    rw [this]
    exact le_sup_of_le_left (inf_le_inf_left _ (hh (Nat.zero_le 1)))
  have h1 : ((F 0 ⊓ h 0) ⊔ Y') ⊓ F 1 = Y' := by
    rw [sup_comm, sup_inf_assoc_of_le _ hY']
    exact sup_eq_left.mpr hβ
  have hα : F 0 ⊓ g0 ≤ (F 0 ⊓ h 0) ⊔ Y' := le_sup_of_le_left (inf_le_inf_left _ hgh)
  rw [sup_inf_assoc_of_le _ hα]
  congr 1
  calc X' ⊓ ((F 0 ⊓ h 0) ⊔ Y') = (X' ⊓ F 1) ⊓ ((F 0 ⊓ h 0) ⊔ Y') := by
        rw [inf_eq_left.mpr hX']
    _ = X' ⊓ (((F 0 ⊓ h 0) ⊔ Y') ⊓ F 1) := by
        rw [inf_assoc, inf_comm (F 1)]
    _ = X' ⊓ Y' := by rw [h1]

/-- In a modular lattice, the staircase sums of pointwise comparable increasing families
intersect pointwise along a decreasing family. -/
theorem stair_inf_stair : ∀ (n : ℕ) (F g h : ℕ → L), Antitone F → Monotone g →
    Monotone h → (∀ a, g a ≤ h a ∨ h a ≤ g a) →
    stair F g n ⊓ stair F h n = stair F (g ⊓ h) n
  | 0, _, _, _, _, _, _, _ => by simp
  | 1, F, g, h, _, _, _, _ => by
    simp only [stair_succ, stair_zero, sup_bot_eq, Pi.inf_apply]
    calc
      _ = (F 0 ⊓ F 0) ⊓ (g 0 ⊓ h 0) := by ac_rfl
      _ = _ := by simp
  | n + 2, F, g, h, hF, hg, hh, hcomp => by
    have ih := stair_inf_stair (n + 1) (fun a => F (a + 1)) (fun a => g (a + 1))
      (fun a => h (a + 1)) (fun _ _ h => hF (by omega))
      (fun _ _ h' => hg (by omega)) (fun _ _ h' => hh (by omega)) (fun a => hcomp (a + 1))
    have hX : stair (fun a => F (a + 1)) (fun a => g (a + 1)) (n + 1) ≤ F 1 :=
      stair_le _ _ (fun _ _ h => hF (by omega)) (n + 1)
    have hY : stair (fun a => F (a + 1)) (fun a => h (a + 1)) (n + 1) ≤ F 1 :=
      stair_le _ _ (fun _ _ h => hF (by omega)) (n + 1)
    rw [stair_succ F g (n + 1), stair_succ F h (n + 1), stair_succ F (g ⊓ h) (n + 1)]
    rcases hcomp 0 with h0 | h0
    · rw [step hF n hh h0 _ hX, ih]
      simp only [Pi.inf_apply, inf_eq_left.mpr h0]
      rfl
    · rw [inf_comm, step hF n hg h0 _ hY, inf_comm (stair _ _ (n + 1)), ih]
      simp only [Pi.inf_apply, inf_eq_right.mpr h0]
      rfl

end Cslib.Order
