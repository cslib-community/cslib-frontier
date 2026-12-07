/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.CompressProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Instruction-level `memoryCost` bounds for `octProg` subroutines

This module proves explicit polynomial / FPT `memoryCost` upper bounds for `readSplitCap`,
`readResCap`, `bfsProg`, `minSepProg`, `leafProg`, and `compressProg`. It builds in parallel with
`Validity`, `MinSep`, and `LeafSubroutines`.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.memoryCost_compressProg_le`: `O(3 ^ L · n ^ 4)`
  memory-cost bound for `compressProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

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
      have hinn : ∀ v t4, memoryCost (bfsInnerStep ((((n, m), l), u), v)) t4 ≤ 7 := fun v t4 => by
        dsimp only [bfsInnerStep, ResidualBfs.visitNeighbor]
        exact memoryCost_read_bind_le fun _ t₅ =>
          (memoryCost_bind_le (memoryCost_readResCap_le (((n, m), u), v) t₅) fun _ _ =>
            memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => (le_refl 1))
              (Nat.zero_le _)).trans (by decide)
      exact (memoryCost_bind_le (memoryCost_read _ t').le fun _ t₃ =>
        memoryCost_ite_le (memoryCost_bind_le
          (memoryCost_iterate_le_of bfsInnerStep 7 (((n, m), l), u) hinn M 0 t₃)
          fun _ t₄ => (memoryCost_pure _ t₄).le) (Nat.zero_le _)).trans (by omega)
    exact (memoryCost_bind_le (memoryCost_read 0 t).le fun _ t' =>
      memoryCost_bind_le (memoryCost_iterate_le_of bfsMidStep (8 * M) ((n, m), l) hmid M 0 t')
        fun _ t'' => (memoryCost_pure _ t'').le).trans (by nlinarith [hM])
  refine (memoryCost_bind_le (memoryCost_fillConstProg_le (distBase n) M M s) fun _ t₁ =>
    memoryCost_bind_le (memoryCost_write _ _ t₁).le fun _ t₂ =>
      memoryCost_bind_le (memoryCost_write _ _ t₂).le fun _ t₃ =>
        memoryCost_bind_le (memoryCost_iterate_le_of bfsLayerStep (9 * M * M) (n, m) hlayer
          (M - 1) 0 t₃) fun _ t₄ => (memoryCost_pure () t₄).le).trans ?_
  have hp1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hmul : 9 * M * M * (M - 1) ≤ 72 * (n + 1) ^ 3 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le M 1)).trans_eq (by rw [hM]; ring)
  omega

private theorem memoryCost_minSepProg_le (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (minSepProg d) s ≤ 180 * (d.1 + 1) ^ 4 := by
  rcases d with ⟨n, m⟩
  dsimp only
  let M := splitCount n
  have hM : M = 2 * (n + 1) := by dsimp only [M, splitCount]; omega
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hp3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hn3 : n * ((n + 1) ^ 3) ≤ (n + 1) ^ 4 :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right n 1)).trans_eq (by ring)
  dsimp only [minSepProg]
  have hpush : ∀ cur t3, memoryCost (pushUnitStep (n, cur)) t3 ≤ 5 := fun _ _ => by
    dsimp only [pushUnitStep]
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (Nat.zero_le _)
    refine memoryCost_read_bind_le fun _ _ => memoryCost_ite_le ?_ (Nat.zero_le _)
    refine memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => Nat.zero_le _) ?_
    exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le le_rfl (Nat.zero_le _)
  have haug : ∀ r t, memoryCost (augRoundStep ((n, m), r)) t ≤ 91 * (n + 1) ^ 3 := fun r t => by
    dsimp only [augRoundStep]
    have hpow : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) _
    refine (memoryCost_bind_le (memoryCost_bfsProg_le (n, m) t) fun _ t' =>
      memoryCost_bind_le (memoryCost_read _ t').le fun d1 t'' => (?_ : _ ≤ 5 * M)).trans
      (by dsimp only; omega)
    split_ifs with hd1
    · refine (memoryCost_bind_le (memoryCost_iterate_le_of pushUnitStep 5 n hpush d1 1 t'')
        fun _ t₃ => (memoryCost_pure _ t₃).le).trans ?_
      have := Nat.mul_le_mul_left 5 hd1.le
      omega
    · exact Nat.zero_le _
  have hext : ∀ vc t4, memoryCost (extractSepStep (n, vc)) t4 ≤ 4 := fun _ _ => by
    unfold extractSepStep
    iterate 3 refine memoryCost_read_bind_le fun _ _ => ?_
    exact memoryCost_ite_le le_rfl le_rfl
  refine (memoryCost_bind_le (memoryCost_fillConstProg_le (flowBase n) 0 (M * M) s) fun _ t₁ =>
    memoryCost_bind_le (memoryCost_iterate_le_of augRoundStep (91 * (n + 1) ^ 3) (n, m) haug n 0 t₁)
      fun _ t₂ => memoryCost_bind_le (memoryCost_bfsProg_le (n, m) t₂) fun _ t₃ =>
        memoryCost_bind_le (memoryCost_iterate_le_of extractSepStep 4 n hext n (0, 0) t₃)
          fun _ t₄ => (memoryCost_pure _ t₄).le).trans ?_
  dsimp only
  have hMM : M * M = 4 * (n + 1) ^ 2 := by rw [hM]; ring
  have h91 : 91 * (n + 1) ^ 3 * n = 91 * (n * (n + 1) ^ 3) := by ring
  omega

private theorem memoryCost_leafProg_le {d : ((ℕ × ℕ) × ℕ) × ℕ} (hL : d.2 ≤ d.1.1.1)
    (s : Memory.State) :
    memoryCost (leafProg d) s ≤ 210 * (d.1.1.1 + 1) ^ 4 := by
  rcases d with ⟨⟨⟨n, k⟩, m⟩, L⟩
  dsimp only at hL ⊢
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hunp (t : Memory.State) : memoryCost (unpackGuessProg (n, L)) t ≤ 4 * (n + 1) := by
    dsimp only [unpackGuessProg]
    have hstep : ∀ j t₂, memoryCost (unpackStep (n, j)) t₂ ≤ 3 := fun _ _ => by
      unfold unpackStep
      iterate 2 refine memoryCost_read_bind_le fun _ _ => ?_
      exact memoryCost_ite_le le_rfl (Nat.zero_le _)
    exact (memoryCost_bind_le (memoryCost_fillConstProg_le (guessBase n) 0 n t) fun _ t₁ =>
      memoryCost_bind_le (memoryCost_iterate_le_of unpackStep 3 n hstep L 0 t₁)
        fun _ t₂ => (memoryCost_pure () t₂).le).trans (by omega)
  have hchk (t : Memory.State) : memoryCost (checkProperProg ((n, m), L)) t ≤ 6 * (n + 1) ^ 2 := by
    unfold checkProperProg
    have hout : ∀ iok t₃, memoryCost (properOuterStep (((n, m), L), iok)) t₃ ≤ 3 * L + 2 :=
      fun iok t₃ => by
        unfold properOuterStep
        have hinn : ∀ (u du : ℕ) jok t₅,
            memoryCost (properInnerStep ((((n, m), u), du), jok)) t₅ ≤ 3 := fun _ _ _ _ => by
          unfold properInnerStep
          iterate 2 refine memoryCost_read_bind_le fun _ _ => ?_
          exact memoryCost_ite_le (memoryCost_read_bind_le fun _ _ =>
            memoryCost_ite_le (Nat.zero_le _) (Nat.zero_le _)) (Nat.zero_le _)
        exact (memoryCost_bind_le (memoryCost_read _ t₃).le fun u t₄ =>
          memoryCost_bind_le (memoryCost_read _ t₄).le fun du t₅ =>
            memoryCost_ite_le (memoryCost_bind_le (memoryCost_iterate_le_of properInnerStep 3
              (((n, m), u), du) (hinn u du) L (0, iok.2) t₅) fun _ t₆ => (memoryCost_pure _ t₆).le)
              (Nat.zero_le _)).trans (by omega)
    exact (memoryCost_bind_le (memoryCost_read 0 t).le fun _ t₂ =>
      memoryCost_bind_le (memoryCost_iterate_le_of properOuterStep (3 * L + 2) ((n, m), L) hout L
        (0, 1) t₂) fun _ t₃ => (memoryCost_pure _ t₃).le).trans (by nlinarith [hL])
  have hterm (t : Memory.State) :
      memoryCost (buildTerminalsProg ((n, m), L)) t ≤ 8 * (n + 1) ^ 2 := by
    dsimp only [buildTerminalsProg]
    have hout : ∀ v t₅, memoryCost (termOuterStep (((n, m), L), v)) t₅ ≤ 4 * L + 2 :=
      fun v t₅ => by
        unfold termOuterStep
        have hinn : ∀ (cv : ℕ) j t₇,
            memoryCost (termInnerStep (((n, m), (v, cv)), j)) t₇ ≤ 4 := fun _ _ _ => by
          unfold termInnerStep
          iterate 2 refine memoryCost_read_bind_le fun _ _ => ?_
          exact memoryCost_ite_le (memoryCost_read_bind_le fun _ _ =>
            memoryCost_ite_le (memoryCost_ite_le le_rfl le_rfl) (Nat.zero_le _)) (Nat.zero_le _)
        exact (memoryCost_bind_le (memoryCost_read _ t₅).le fun _ t₆ =>
          memoryCost_bind_le (memoryCost_read _ t₆).le fun cv t₇ =>
            memoryCost_ite_le (memoryCost_bind_le (memoryCost_iterate_le_of termInnerStep 4
              ((n, m), (v, cv)) (hinn cv) L 0 t₇) fun _ t₈ => (memoryCost_pure _ t₈).le)
              (Nat.zero_le _)).trans (by omega)
    exact (memoryCost_bind_le (memoryCost_fillConstProg_le (keepBase n) 0 n t) fun _ t₁ =>
      memoryCost_bind_le (memoryCost_fillConstProg_le (flipBase n) 0 n t₁) fun _ t₂ =>
        memoryCost_bind_le (memoryCost_iterate_le_of termOuterStep (4 * L + 2) ((n, m), L) hout n 0
          t₂) fun _ t₃ => (memoryCost_pure () t₃).le).trans (by nlinarith [hL])
  have hcdel (t : Memory.State) : memoryCost (countDelProg (n, L)) t ≤ 2 * (n + 1) := by
    unfold countDelProg
    have hstep : ∀ jc t₂, memoryCost (countDelStep (n, jc)) t₂ ≤ 1 := fun _ _ => by
      unfold countDelStep
      exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (Nat.zero_le _) (Nat.zero_le _)
    exact (memoryCost_bind_le (memoryCost_read 0 t).le fun _ t₁ =>
      memoryCost_bind_le (memoryCost_iterate_le_of countDelStep 1 n hstep L (0, 0) t₁)
        fun _ t₂ => (memoryCost_pure _ t₂).le).trans (by omega)
  have hcom (t : Memory.State) : memoryCost (commitLeafProg n) t ≤ 8 * (n + 1) := by
    unfold commitLeafProg
    have hstep : ∀ v t₂, memoryCost (commitStep (n, v)) t₂ ≤ 7 := fun _ _ => by
      unfold commitStep
      iterate 5 refine memoryCost_read_bind_le fun _ _ => ?_
      refine memoryCost_ite_le ?_ ?_ <;>
        exact memoryCost_write_bind_le fun _ _ =>
          memoryCost_ite_le (memoryCost_ite_le le_rfl le_rfl)
            (memoryCost_ite_le (memoryCost_ite_le le_rfl le_rfl)
              (memoryCost_ite_le le_rfl le_rfl))
    exact (memoryCost_bind_le (memoryCost_read 0 t).le fun _ t₁ =>
      memoryCost_bind_le (memoryCost_iterate_le_of commitStep 7 n hstep n 0 t₁)
        fun _ t₂ => (memoryCost_pure () t₂).le).trans (by omega)
  unfold leafProg
  dsimp only
  refine (memoryCost_bind_le (hunp s) fun _ t₁ =>
    memoryCost_bind_le (hchk t₁) fun _ t₂ =>
      memoryCost_ite_le (memoryCost_bind_le (hterm t₂) fun _ t₃ =>
        memoryCost_bind_le (memoryCost_minSepProg_le (n, m) t₃) fun _ t₄ =>
          memoryCost_bind_le (hcdel t₄) fun _ t₅ =>
            memoryCost_ite_le
              (memoryCost_bind_le (hcom t₅) fun _ t₆ => (memoryCost_pure 1 t₆).le)
              (Nat.zero_le _))
        (Nat.zero_le _)).trans ?_
  dsimp only
  omega

/-- Upper bound on the instruction-level memory cost of `compressProg`. -/
theorem memoryCost_compressProg_le {d : ((ℕ × ℕ) × ℕ) × ℕ}
    (hL : d.2 ≤ CompressCfg.n d)
    (s : Memory.State) :
    memoryCost (compressProg d) s ≤ 215 * 3 ^ d.2 * (CompressCfg.n d + 1) ^ 4 := by
  rcases d with ⟨⟨⟨n, k⟩, m⟩, L⟩
  dsimp only [CompressCfg.n] at hL ⊢
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  have hpow : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
  have hodom (t' : Memory.State) : memoryCost (incOdomProg (n, L)) t' ≤ 3 * (n + 1) := by
    unfold incOdomProg
    have hstep : ∀ jc t₂, memoryCost (incOdomStep (n, jc)) t₂ ≤ 2 := fun _ _ => by
      unfold incOdomStep
      exact memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (memoryCost_ite_le le_rfl le_rfl) (Nat.zero_le _)
    exact (memoryCost_bind_le (memoryCost_read 0 t').le fun _ t₁ =>
      memoryCost_bind_le (memoryCost_iterate_le_of incOdomStep 2 n hstep L (0, 1) t₁)
        fun _ t₂ => (memoryCost_pure _ t₂).le).trans (by omega)
  have hguess : ∀ st t, st.1 = 0 →
      memoryCost (guessStep ((((n, k), m), L), st)) t ≤ 214 * (n + 1) ^ 4 := fun st t _ => by
    dsimp only [guessStep]
    refine (memoryCost_bind_le (memoryCost_read 0 t).le fun _ t₂ =>
      memoryCost_ite_le
        (memoryCost_bind_le (memoryCost_leafProg_le (d := (((n, k), m), L)) hL t₂) fun _ t₃ =>
          memoryCost_bind_le (hodom t₃) fun _ t₄ => (memoryCost_pure _ t₄).le)
        ((memoryCost_bind_le (memoryCost_pure st.2 t₂).le fun _ t₃ =>
          memoryCost_bind_le (hodom t₃) fun _ t₄ => (memoryCost_pure _ t₄).le).trans
          (by dsimp only; omega))).trans ?_
    dsimp only
    omega
  unfold compressProg
  dsimp only
  exact (memoryCost_bind_le (memoryCost_fillConstProg_le (digitBase n) 0 L s) fun _ t₁ =>
    memoryCost_bind_le (memoryCost_boundedWhile_le_of (fun _ (st : ℕ × ℕ) => st.1 = 0) guessStep
      (214 * (n + 1) ^ 4) (((n, k), m), L) hguess (3 ^ L) (0, 0) t₁)
      fun _ t₂ => (memoryCost_pure _ t₂).le).trans (by nlinarith [hL])

end Cslib.Algorithms.WordRAM.OddCycleTransversal
