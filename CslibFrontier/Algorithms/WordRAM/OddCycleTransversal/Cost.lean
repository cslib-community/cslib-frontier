/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.NetworkProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instruction-level `memoryCost` bounds for `minSepProg`

This module proves explicit polynomial `memoryCost` upper bounds for the split-network subroutines
`readSplitCap`, `readResCap`, `bfsProg`, and `minSepProg`. It builds in parallel with
`CompressProg` and `LeafSubroutines`, and supplies `memoryCost_minSepProg_le` to `MinSep`.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.memoryCost_minSepProg_le`: `O(n ^ 4)`
  memory-cost bound for `minSepProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private theorem memoryCost_read0_iterate_le {δ σ β : Type} (step : δ × σ → Memory.Prog σ)
    (c : ℕ) (d : δ) (hstep : ∀ a t, memoryCost (step (d, a)) t ≤ c) (count : ℕ) (a₀ : σ)
    (f : σ → β) (s : Memory.State) :
    memoryCost (do let _ ← Memory.read 0; let r ← iterate step d count a₀; pure (f r)) s ≤
      1 + c * count :=
  memoryCost_bind_le (memoryCost_read 0 s).le fun _ t₁ =>
    (memoryCost_bind_le (memoryCost_iterate_le_of step c d hstep count a₀ t₁) fun _ t₂ =>
      (memoryCost_pure _ t₂).le).trans_eq (Nat.add_zero _)

private theorem memoryCost_readSplitCap_le (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readSplitCap d) s ≤ 2 := by
  unfold readSplitCap
  refine memoryCost_read_bind_le fun _ t => ?_
  have hleaf (a c1 c2 : ℕ) :
      memoryCost (Memory.read a >>= fun e => if e = c1 then pure c2 else pure 0) t ≤ 1 :=
    memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (Nat.zero_le _) (Nat.zero_le _)
  exact memoryCost_ite_le (memoryCost_ite_le (hleaf _ _ _) (Nat.zero_le _))
    (memoryCost_ite_le (memoryCost_ite_le (hleaf _ _ _) (Nat.zero_le _))
      (memoryCost_ite_le (memoryCost_ite_le (hleaf _ _ _) (Nat.zero_le _))
        (memoryCost_ite_le (memoryCost_ite_le (hleaf _ _ _) (Nat.zero_le _)) (Nat.zero_le _))))

private theorem memoryCost_readResCap_le (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (readResCap d) s ≤ 4 := by
  unfold readResCap
  exact (memoryCost_bind_le (memoryCost_readSplitCap_le d s) fun _ _ =>
    memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ t =>
      memoryCost_ite_le (memoryCost_pure _ t).le (memoryCost_pure 0 t).le).trans (by decide)

private theorem memoryCost_bfsProg_le (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (bfsProg d) s ≤ 80 * (d.1 + 1) ^ 3 := by
  rcases d with ⟨n, m⟩
  dsimp only
  let M := splitCount n
  have hM : M = 2 * (n + 1) := by dsimp only [M, splitCount]; omega
  dsimp only [bfsProg, ResidualBfs.search]
  have hlayer : ∀ l t, memoryCost (bfsLayerStep ((n, m), l)) t ≤ 9 * M * M := fun l t => by
    dsimp only [bfsLayerStep, ResidualBfs.visitLayer]
    have hmid : ∀ u t', memoryCost (bfsMidStep (((n, m), l), u)) t' ≤ 8 * M := fun u t' => by
      dsimp only [bfsMidStep, ResidualBfs.visitVertex]
      have hinn : ∀ v t4, memoryCost (bfsInnerStep ((((n, m), l), u), v)) t4 ≤ 7 := fun v t4 =>
        memoryCost_read_bind_le fun _ t₅ =>
          (memoryCost_bind_le (memoryCost_readResCap_le (((n, m), u), v) t₅) fun _ _ =>
            memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => le_rfl)
              (Nat.zero_le _)).trans (by decide)
      exact (memoryCost_bind_le (memoryCost_read _ t').le fun _ t₃ =>
        memoryCost_ite_le (memoryCost_bind_le
          (memoryCost_iterate_le_of bfsInnerStep 7 (((n, m), l), u) hinn M 0 t₃)
          fun _ t₄ => (memoryCost_pure _ t₄).le) (Nat.zero_le _)).trans (by omega)
    exact (memoryCost_read0_iterate_le bfsMidStep (8 * M) ((n, m), l) hmid M 0 _ t).trans
      (by nlinarith [hM])
  refine (memoryCost_bind_le (memoryCost_fillConstProg_le (distBase n) M M s) fun _ t₁ =>
    memoryCost_bind_le (memoryCost_write _ _ t₁).le fun _ t₂ =>
      memoryCost_bind_le (memoryCost_write _ _ t₂).le fun _ t₃ =>
        memoryCost_bind_le (memoryCost_iterate_le_of bfsLayerStep (9 * M * M) (n, m) hlayer
          (M - 1) 0 t₃) fun _ t₄ => (memoryCost_pure () t₄).le).trans ?_
  have hp1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hmul : 9 * M * M * (M - 1) ≤ 72 * (n + 1) ^ 3 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le M 1)).trans_eq (by rw [hM]; ring)
  omega

/-- Upper bound on the instruction-level memory cost of `minSepProg`. -/
theorem memoryCost_minSepProg_le (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (minSepProg d) s ≤ 180 * (d.1 + 1) ^ 4 := by
  rcases d with ⟨n, m⟩
  dsimp only
  let M := splitCount n
  have hM : M = 2 * (n + 1) := by dsimp only [M, splitCount]; omega
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hp3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hn3 : n * (n + 1) ^ 3 ≤ (n + 1) ^ 4 :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right n 1)).trans_eq (by ring)
  dsimp only [minSepProg]
  have hpush : ∀ cur t3, memoryCost (pushUnitStep (n, cur)) t3 ≤ 5 := fun _ _ =>
    memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
      (memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
        (memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (by decide : 1 ≤ 2)
          (memoryCost_read_bind_le fun _ _ => memoryCost_ite_le le_rfl (Nat.zero_le _)))
        (Nat.zero_le _)) (Nat.zero_le _)
  have haug : ∀ r t, memoryCost (augRoundStep ((n, m), r)) t ≤ 91 * (n + 1) ^ 3 := fun _ t => by
    have hpow : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
    refine (memoryCost_bind_le (memoryCost_bfsProg_le (n, m) t) fun _ t' =>
      memoryCost_bind_le (memoryCost_read _ t').le fun d1 t'' => (?_ : _ ≤ 5 * M)).trans
      (by dsimp only; omega)
    split_ifs with hd1
    · exact (memoryCost_bind_le (memoryCost_iterate_le_of pushUnitStep 5 n hpush d1 1 t'')
        fun _ t₃ => (memoryCost_pure _ t₃).le).trans
        (by have := Nat.mul_le_mul_left 5 hd1.le; omega)
    · exact Nat.zero_le _
  have hext : ∀ vc t4, memoryCost (extractSepStep (n, vc)) t4 ≤ 4 := fun _ _ =>
    memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ => memoryCost_ite_le le_rfl le_rfl
  refine (memoryCost_bind_le (memoryCost_fillConstProg_le (flowBase n) 0 (M * M) s) fun _ t₁ =>
    memoryCost_bind_le (memoryCost_iterate_le_of augRoundStep (91 * (n + 1) ^ 3) (n, m) haug n 0 t₁)
      fun _ t₂ => memoryCost_bind_le (memoryCost_bfsProg_le (n, m) t₂) fun _ t₃ =>
        memoryCost_bind_le (memoryCost_iterate_le_of extractSepStep 4 n hext n (0, 0) t₃)
          fun _ t₄ => (memoryCost_pure _ t₄).le).trans ?_
  dsimp only
  have hMM : M * M = 4 * (n + 1) ^ 2 := by rw [hM]; ring
  have h91 : 91 * (n + 1) ^ 3 * n = 91 * (n * (n + 1) ^ 3) := by ring
  omega

end Cslib.Algorithms.WordRAM.OddCycleTransversal
