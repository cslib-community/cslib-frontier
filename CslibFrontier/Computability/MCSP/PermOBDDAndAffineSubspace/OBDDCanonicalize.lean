/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDProgram
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp

/-!
# Phase 1 OBDD Subcube Canonicalizer Execution Proof

Verifies `OBDDReg.canonicalizeCode`, the shared bottom-up subcube canonicalizer that visits all
`3 ^ n` subcubes `(U, sub)` in increasing order of free-variable mask `U = 0, …, 2 ^ n - 1` and
assigns canonical subfunction IDs in `idTable[U, sub]` alongside counts `countArr[U]` in
`23 * 3 ^ n + 29 * 2 ^ n + 26` Word-RAM instructions (`OBDDReg.exec_canonicalizeCode`).

## Main results

* `Cslib.MCSP.OBDDReg.exec_canonicalizeCode`: executes `canonicalizeCode` on `encodeMCSPWords x`
  within `23 * 3 ^ x.arity + 29 * 2 ^ x.arity + 26` steps and establishes `CanonUpTo x (2 ^ n)`.

## Implementation notes

Each positive mask `U` clears its lowest set bit `j` to reach `U' = U &&& (U - 1)` and hashes the
child-ID pair `(id[U', sub], id[U', sub + 2^j])` into the `4 ^ n`-entry timestamped table
`(stampTable, valTable)` stamped with `U + 1`. The named helper `canonNextState` models the
submask cursor transition `(sub, done) ↦ st'`, avoiding repeated inline `let` bindings in
specification statements, and `CanonInnerInv` splits processed-submask properties into named
fields (`proc_id_lt`, `proc_stamp_eq`, `proc_val_eq`).
-/

public section

namespace Cslib.MCSP.OBDDReg

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

attribute [local wram_arith] cntBase dpBase idBase stampBase valBase

/-! ### Register preservation and canonicalization invariants -/

private theorem preserves_base_canonHashStore {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    canonHashStoreCode.Preserves i := by
  revert i h1 h2
  decide

private theorem preserves_base_canonOuterSetup {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    canonOuterSetupCode.Preserves i := by
  revert i h1 h2
  decide

private theorem preserves_base_canonSubStep {i : Fin 28} (h1 : 1 ≤ i.val) (h2 : i.val ≤ 13) :
    canonSubStepCode.Preserves i := by
  revert i h1 h2
  decide

/-- Processed submask set during canonicalization at free-variable mask `U`. -/
private def canonProc (n U sub done : ℕ) : Finset ℕ :=
  if done = 1 then (submaskSet (2 ^ n - 1 - U)).filter (sub < ·)
  else submaskSet (2 ^ n - 1 - U)

/-- Next `(sub, done)` cursor state after processing submask `sub` of `2 ^ n - 1 - U`. -/
private def canonNextState (n U sub : ℕ) : ℕ × ℕ :=
  if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ n - 1 - U), 1)

/-- Pair hash key `(id0 <<< n) + id1` for subcube `(U, t)` split along bit `bitJ`. -/
private def canonPairKey (n U' bitJ : ℕ) (mem0 : ℕ → ℕ) (t : ℕ) : ℕ :=
  (mem0 (idBase n + (U' <<< n) + t) <<< n) + mem0 (idBase n + (U' <<< n) + t + bitJ)

/-- Context for the inner subcube canonicalization loop at free-variable mask `U`. -/
private structure CanonInnerInv (x : MCSP.Instance) (U U' bitJ : ℕ) (d0 : Data 28)
    (sub done : ℕ) (d : Data 28) : Prop where
  base : BaseRegs x d
  rU_eq : d.regs rU = U
  rS_eq : d.regs rS = 2 ^ x.arity - 1 - U
  rRowU_eq : d.regs rRowU = idBase x.arity + (U <<< x.arity)
  rRowUp_eq : d.regs rRowUp = idBase x.arity + (U' <<< x.arity)
  rBitJ_eq : d.regs rBitJ = bitJ
  rStamp_eq : d.regs rStamp = U + 1
  rSub_eq : d.regs rSub = sub
  rDone_eq : d.regs rDone = done
  state_ok : done = 0 ∨ (done = 1 ∧ sub ∈ submaskSet (2 ^ x.arity - 1 - U))
  nextId_eq : d.regs rNextId =
    ((canonProc x.arity U sub done).image (subfunAt x.function U)).card
  proc_id_lt : ∀ t ∈ canonProc x.arity U sub done,
    d.mem (idBase x.arity + (U <<< x.arity) + t) < d.regs rNextId
  proc_stamp_eq : ∀ t ∈ canonProc x.arity U sub done,
    d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem t) = U + 1
  proc_val_eq : ∀ t ∈ canonProc x.arity U sub done,
    d.mem (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem t) =
      d.mem (idBase x.arity + (U <<< x.arity) + t)
  stamp_back : ∀ key < 4 ^ x.arity,
    d.mem (stampBase x.arity + key) = U + 1 →
      ∃ t ∈ canonProc x.arity U sub done,
        canonPairKey x.arity U' bitJ d0.mem t = key ∧
        d.mem (valBase x.arity + key) = d.mem (idBase x.arity + (U <<< x.arity) + t)
  proc_iff : ∀ t₁ ∈ canonProc x.arity U sub done,
    ∀ t₂ ∈ canonProc x.arity U sub done,
      d.mem (idBase x.arity + (U <<< x.arity) + t₁) =
        d.mem (idBase x.arity + (U <<< x.arity) + t₂) ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂
  stamp_le : ∀ key < 4 ^ x.arity, d.mem (stampBase x.arity + key) ≤ U + 1
  frame : ∀ a, a < idBase x.arity + (U <<< x.arity) ∨
      (idBase x.arity + (U <<< x.arity) + 2 ^ x.arity ≤ a ∧ a < stampBase x.arity) →
    d.mem a = d0.mem a

/-- Outer loop invariant for `canonicalizeCode` at remaining count `rem` and current mask `U`. -/
private structure CanonOuterInv (x : MCSP.Instance) (rem U : ℕ) (d : Data 28) : Prop where
  sum_eq : U + rem = 2 ^ x.arity
  u_pos : 1 ≤ U
  base : BaseRegs x d
  rU_eq : d.regs rU = U
  canon : CanonUpTo x U d.mem

private theorem canonPairKey_spec (x : MCSP.Instance) {U U' : ℕ} {j : Fin x.arity}
    (hUlt : U < 2 ^ x.arity) (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {mem0 : ℕ → ℕ} (hc : CanonUpTo x U mem0) :
    (∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' (2 ^ j.val) mem0 t < 4 ^ x.arity) ∧
    (∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U), ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' (2 ^ j.val) mem0 t₁ =
        canonPairKey x.arity U' (2 ^ j.val) mem0 t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂) := by
  have hn_pos : 0 < x.arity := Fin.pos j
  have hU_ge : 2 ^ j.val ≤ U := by
    by_contra hlt
    have hf := Nat.testBit_lt_two_pow (by omega : U < 2 ^ j.val)
    simp [maskToFinset, hf] at hjU
  have hU'_lt : U' < U := by
    have := Nat.two_pow_pos j.val
    omega
  have hU'_ltN : U' < 2 ^ x.arity := lt_trans hU'_lt hUlt
  refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  · obtain ⟨ht1, ht2⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht
    have h0lt := hc.id_lt U' hU'_lt t ht1 hn_pos
    have h1lt := hc.id_lt U' hU'_lt (t + 2 ^ j.val) ht2 hn_pos
    rw [← Nat.add_assoc] at h1lt
    dsimp only [canonPairKey]
    rw [Nat.shiftLeft_eq]
    have h4 : 4 ^ x.arity = 2 ^ x.arity * 2 ^ x.arity := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hmul := Nat.mul_le_mul_right (2 ^ x.arity) h0lt
    rw [Nat.succ_mul] at hmul
    omega
  · obtain ⟨ht₁a, ht₁b⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht₁
    obtain ⟨ht₂a, ht₂b⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht₂
    have h0b := hc.id_lt U' hU'_lt (t₁ + 2 ^ j.val) ht₁b hn_pos
    have h1b := hc.id_lt U' hU'_lt (t₂ + 2 ^ j.val) ht₂b hn_pos
    rw [← Nat.add_assoc] at h0b h1b
    simp only [Nat.shiftLeft_eq] at h0b h1b
    rw [subfunAt_eq_iff_split x.function hUlt hjU hU'_mask ht₁ ht₂,
      ← hc.id_iff U' hU'_lt t₁ ht₁a t₂ ht₂a,
      ← hc.id_iff U' hU'_lt (t₁ + 2 ^ j.val) ht₁b (t₂ + 2 ^ j.val) ht₂b,
      ← Nat.add_assoc, ← Nat.add_assoc]
    dsimp only [canonPairKey]
    simp only [Nat.shiftLeft_eq]
    constructor
    · intro heq
      have hmod := congrArg (· % 2 ^ x.arity) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt h0b, Nat.mod_eq_of_lt h1b] at hmod
      have hdiv := congrArg (· / 2 ^ x.arity) heq
      rw [add_comm (mem0 _ * 2 ^ x.arity), add_comm (mem0 _ * 2 ^ x.arity),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt h0b, Nat.div_eq_of_lt h1b, zero_add, zero_add] at hdiv
      exact ⟨hdiv, hmod⟩
    · rintro ⟨hL, hR⟩
      rw [hL, hR]

private theorem canonProc_step {n U sub : ℕ} (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) :
    ((canonNextState n U sub).2 = 0 ∨
      ((canonNextState n U sub).2 = 1 ∧
        (canonNextState n U sub).1 ∈ submaskSet (2 ^ n - 1 - U))) ∧
    canonProc n U (canonNextState n U sub).1 (canonNextState n U sub).2 =
      insert sub (canonProc n U sub 1) := by
  by_cases hsub0 : sub = 0
  · subst hsub0
    refine ⟨Or.inl (by simp [canonNextState]), ?_⟩
    simp only [canonNextState, ↓reduceIte, canonProc, show (0 : ℕ) ≠ 1 by decide]
    exact submask_filter_step_zero hsub
  · have hpos : 0 < sub := Nat.pos_of_ne_zero hsub0
    refine ⟨Or.inr ⟨by simp [canonNextState, hsub0],
      by simp [canonNextState, hsub0, (submask_step_spec hsub hpos).1]⟩, ?_⟩
    simp only [canonNextState, hsub0, ↓reduceIte, canonProc]
    exact submask_filter_step_pos hsub hpos

/-! ### Inner submask step: cache hit and cache miss updates -/

private theorem canonInnerInv_hit (x : MCSP.Instance) {U U' bitJ sub : ℕ}
    (hUlt : U < 2 ^ x.arity) {d0 d d' : Data 28}
    (hInv : CanonInnerInv x U U' bitJ d0 sub 1 d)
    (hsubS : sub ∈ submaskSet (2 ^ x.arity - 1 - U))
    (hpairKey_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' bitJ d0.mem t < 4 ^ x.arity)
    (hpairKey_iff : ∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
      ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
        canonPairKey x.arity U' bitJ d0.mem t₁ = canonPairKey x.arity U' bitJ d0.mem t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂)
    (hcur : d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) = U + 1)
    (hd'm : d'.mem = Function.update d.mem (idBase x.arity + (U <<< x.arity) + sub)
      (d.mem (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub)))
    (hd'b : BaseRegs x d') (hd'U : d'.regs rU = U) (hd'S : d'.regs rS = 2 ^ x.arity - 1 - U)
    (hd'RowU : d'.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hd'RowUp : d'.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hd'BitJ : d'.regs rBitJ = bitJ) (hd'Stamp : d'.regs rStamp = U + 1)
    (hd'Next : d'.regs rNextId = d.regs rNextId)
    (hd'Sub : d'.regs rSub = (canonNextState x.arity U sub).1)
    (hd'Done : d'.regs rDone = (canonNextState x.arity U sub).2) :
    CanonInnerInv x U U' bitJ d0 (canonNextState x.arity U sub).1
      (canonNextState x.arity U sub).2 d' := by
  set st' := canonNextState x.arity U sub
  have hS_lt : 2 ^ x.arity - 1 - U < 2 ^ x.arity := by
    have := Nat.one_le_two_pow (n := x.arity)
    omega
  have hsub_ltN : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  have hrowU_lt_st : idBase x.arity + (U <<< x.arity) + sub < stampBase x.arity :=
    obdd_row_lt_stampBase hUlt hsub_ltN
  have hst_lt_val : stampBase x.arity < valBase x.arity := by
    have : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by decide)
    wram_omega
  obtain ⟨hstate', hproc_step⟩ := canonProc_step (n := x.arity) hsubS
  have hne_sub : ∀ t ∈ canonProc x.arity U sub 1, t ≠ sub := fun t ht h => by
    subst h
    simp [canonProc] at ht
  -- Retrieve the earlier submask `t0` sharing `sub`'s pair key and hence its subfunction.
  obtain ⟨t0, ht0_proc, ht0_key, ht0_val⟩ :=
    hInv.stamp_back _ (hpairKey_lt sub hsubS) hcur
  have ht0_S : t0 ∈ submaskSet (2 ^ x.arity - 1 - U) := by
    simp only [canonProc, ↓reduceIte] at ht0_proc
    exact Finset.filter_subset _ _ ht0_proc
  have hsf_eq : subfunAt x.function U sub = subfunAt x.function U t0 :=
    (hpairKey_iff sub hsubS t0 ht0_S).mp ht0_key.symm
  have himg_eq : ((canonProc x.arity U st'.1 st'.2).image (subfunAt x.function U)) =
      (canonProc x.arity U sub 1).image (subfunAt x.function U) := by
    rw [hproc_step, Finset.image_insert, Finset.insert_eq_of_mem
      (hsf_eq ▸ Finset.mem_image_of_mem _ ht0_proc)]
  refine
    { base := hd'b, rU_eq := hd'U, rS_eq := hd'S, rRowU_eq := hd'RowU, rRowUp_eq := hd'RowUp
      rBitJ_eq := hd'BitJ, rStamp_eq := hd'Stamp, rSub_eq := hd'Sub, rDone_eq := hd'Done
      state_ok := hstate'
      nextId_eq := by rw [hd'Next, hInv.nextId_eq, himg_eq]
      proc_id_lt := fun t ht => ?_
      proc_stamp_eq := fun t ht => ?_
      proc_val_eq := fun t ht => ?_
      stamp_back := fun key hkey hst => ?_
      proc_iff := fun t₁ ht₁ t₂ ht₂ => ?_
      stamp_le := fun key hkey => by
        update_simp [hd'm]
        exact hInv.stamp_le key hkey
      frame := fun a ha => by
        have : a ≠ idBase x.arity + (U <<< x.arity) + sub := by omega
        update_simp [hd'm]
        exact hInv.frame a ha }
  · rw [hd'Next]
    rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · update_simp [hd'm]
      exact ht0_val ▸ hInv.proc_id_lt t0 ht0_proc
    · have hne := hne_sub t ht
      update_simp [hd'm]
      exact hInv.proc_id_lt t ht
  · rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · update_simp [hd'm]
      exact hcur
    · update_simp [hd'm]
      exact hInv.proc_stamp_eq t ht
  · rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · update_simp [hd'm]
    · have hne := hne_sub t ht
      update_simp [hd'm]
      exact hInv.proc_val_eq t ht
  · update_simp [hd'm] at hst
    obtain ⟨t, ht, htk, htv⟩ := hInv.stamp_back key hkey hst
    have hne := hne_sub t ht
    refine ⟨t, hproc_step ▸ Finset.mem_insert_of_mem ht, htk, ?_⟩
    update_simp [hd'm]
    exact htv
  · rcases Finset.mem_insert.mp (hproc_step ▸ ht₁) with rfl | ht₁ <;>
      rcases Finset.mem_insert.mp (hproc_step ▸ ht₂) with rfl | ht₂
    · simp
    · have hne := hne_sub t₂ ht₂
      update_simp [hd'm]
      rw [ht0_val, hsf_eq]
      exact hInv.proc_iff t0 ht0_proc t₂ ht₂
    · have hne := hne_sub t₁ ht₁
      update_simp [hd'm]
      rw [ht0_val, hsf_eq]
      exact hInv.proc_iff t₁ ht₁ t0 ht0_proc
    · have hne1 := hne_sub t₁ ht₁
      have hne2 := hne_sub t₂ ht₂
      update_simp [hd'm]
      exact hInv.proc_iff t₁ ht₁ t₂ ht₂

private theorem canonInnerInv_miss (x : MCSP.Instance) {U U' bitJ sub : ℕ}
    (hUlt : U < 2 ^ x.arity) {d0 d d' : Data 28}
    (hInv : CanonInnerInv x U U' bitJ d0 sub 1 d)
    (hsubS : sub ∈ submaskSet (2 ^ x.arity - 1 - U))
    (hpairKey_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' bitJ d0.mem t < 4 ^ x.arity)
    (hpairKey_iff : ∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
      ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
        canonPairKey x.arity U' bitJ d0.mem t₁ = canonPairKey x.arity U' bitJ d0.mem t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂)
    (hcur_ne : d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) ≠ U + 1)
    (hd'm : d'.mem =
      Function.update
        (Function.update
          (Function.update d.mem
            (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) (U + 1))
          (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) (d.regs rNextId))
        (idBase x.arity + (U <<< x.arity) + sub) (d.regs rNextId))
    (hd'b : BaseRegs x d') (hd'U : d'.regs rU = U) (hd'S : d'.regs rS = 2 ^ x.arity - 1 - U)
    (hd'RowU : d'.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hd'RowUp : d'.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hd'BitJ : d'.regs rBitJ = bitJ) (hd'Stamp : d'.regs rStamp = U + 1)
    (hd'Next : d'.regs rNextId = d.regs rNextId + 1)
    (hd'Sub : d'.regs rSub = (canonNextState x.arity U sub).1)
    (hd'Done : d'.regs rDone = (canonNextState x.arity U sub).2) :
    CanonInnerInv x U U' bitJ d0 (canonNextState x.arity U sub).1
      (canonNextState x.arity U sub).2 d' := by
  set st' := canonNextState x.arity U sub
  set keyS := canonPairKey x.arity U' bitJ d0.mem sub
  have hS_lt : 2 ^ x.arity - 1 - U < 2 ^ x.arity :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
  have hrow_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      idBase x.arity + (U <<< x.arity) + t < stampBase x.arity := fun t ht =>
    obdd_row_lt_stampBase hUlt ((mem_submaskSet_iff_subset hS_lt).mp ht).1
  have hsub_ltN : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  have hrowU_lt_st := hrow_lt sub hsubS
  have hst_lt_val : ∀ k < 4 ^ x.arity, stampBase x.arity + k < valBase x.arity := fun k hk => by
    wram_omega
  have hstS_lt_val := hst_lt_val keyS (hpairKey_lt sub hsubS)
  obtain ⟨hstate', hproc_step⟩ := canonProc_step (n := x.arity) hsubS
  have hproc_sub : ∀ t ∈ canonProc x.arity U sub 1,
      t ∈ submaskSet (2 ^ x.arity - 1 - U) ∧ t ≠ sub := fun t ht => by
    simp only [canonProc, ↓reduceIte, Finset.mem_filter] at ht
    exact ⟨ht.1, ne_of_gt ht.2⟩
  -- Since `stampTable[keyS] ≠ U + 1`, `subfunAt x.function U sub` is genuinely new.
  have hsf_notmem : subfunAt x.function U sub ∉
      (canonProc x.arity U sub 1).image (subfunAt x.function U) := by
    rintro hmem
    obtain ⟨t0, ht0_proc, ht0_eq⟩ := Finset.mem_image.mp hmem
    have hkeq : canonPairKey x.arity U' bitJ d0.mem t0 = keyS :=
      (hpairKey_iff t0 (hproc_sub t0 ht0_proc).1 sub hsubS).mpr ht0_eq
    exact hcur_ne (hkeq ▸ hInv.proc_stamp_eq t0 ht0_proc)
  have hread_proc : ∀ t ∈ canonProc x.arity U sub 1,
      d'.mem (idBase x.arity + (U <<< x.arity) + t) =
        d.mem (idBase x.arity + (U <<< x.arity) + t) := fun t ht => by
    have hlt := hrow_lt t (hproc_sub t ht).1
    have hne := (hproc_sub t ht).2
    update_simp [hd'm]
  refine
    { base := hd'b, rU_eq := hd'U, rS_eq := hd'S, rRowU_eq := hd'RowU, rRowUp_eq := hd'RowUp
      rBitJ_eq := hd'BitJ, rStamp_eq := hd'Stamp, rSub_eq := hd'Sub, rDone_eq := hd'Done
      state_ok := hstate'
      nextId_eq := by
        rw [hd'Next, hproc_step, Finset.image_insert, Finset.card_insert_of_notMem hsf_notmem,
          hInv.nextId_eq]
      proc_id_lt := fun t ht => ?_
      proc_stamp_eq := fun t ht => ?_
      proc_val_eq := fun t ht => ?_
      stamp_back := fun key hkey hst => ?_
      proc_iff := fun t₁ ht₁ t₂ ht₂ => ?_
      stamp_le := fun key hkey => by
        have := hst_lt_val key hkey
        by_cases hkeq : key = keyS
        · subst hkeq
          update_simp [hd'm]
          exact le_rfl
        · update_simp [hd'm]
          exact hInv.stamp_le key hkey
      frame := fun a ha => by
        have ha_lt : a < stampBase x.arity := by rcases ha with h1 | ⟨_, h2⟩ <;> omega
        have ha_ne : a ≠ idBase x.arity + (U <<< x.arity) + sub := by
          rcases ha with h1 | ⟨h1, _⟩ <;> omega
        update_simp [hd'm]
        exact hInv.frame a ha }
  · rw [hd'Next]
    rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · update_simp [hd'm]
      exact Nat.lt_succ_self _
    · rw [hread_proc t ht]
      exact Nat.lt_succ_of_lt (hInv.proc_id_lt t ht)
  · rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · update_simp [hd'm]
    · set keyT := canonPairKey x.arity U' bitJ d0.mem t
      have hkne : keyT ≠ keyS := fun h => hcur_ne (h ▸ hInv.proc_stamp_eq t ht)
      have hst_t := hst_lt_val keyT (hpairKey_lt t (hproc_sub t ht).1)
      update_simp [hd'm]
      exact hInv.proc_stamp_eq t ht
  · rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
    · update_simp [hd'm]
    · set keyT := canonPairKey x.arity U' bitJ d0.mem t
      have hkne : keyT ≠ keyS := fun h => hcur_ne (h ▸ hInv.proc_stamp_eq t ht)
      have hst_t := hst_lt_val keyT (hpairKey_lt t (hproc_sub t ht).1)
      rw [hread_proc t ht]
      update_simp [hd'm]
      exact hInv.proc_val_eq t ht
  · have := hst_lt_val key hkey
    by_cases hkeq : key = keyS
    · subst hkeq
      refine ⟨sub, hproc_step ▸ Finset.mem_insert_self _ _, rfl, ?_⟩
      update_simp [hd'm]
    · update_simp [hd'm] at hst
      obtain ⟨t, ht, htk, htv⟩ := hInv.stamp_back key hkey hst
      refine ⟨t, hproc_step ▸ Finset.mem_insert_of_mem ht, htk, ?_⟩
      rw [hread_proc t ht]
      update_simp [hd'm]
      exact htv
  · rcases Finset.mem_insert.mp (hproc_step ▸ ht₁) with rfl | ht₁ <;>
      rcases Finset.mem_insert.mp (hproc_step ▸ ht₂) with rfl | ht₂
    · simp
    · rw [hread_proc t₂ ht₂]
      update_simp [hd'm]
      exact ⟨fun h => absurd h (ne_of_gt (hInv.proc_id_lt t₂ ht₂)),
        fun h => absurd (h ▸ Finset.mem_image_of_mem _ ht₂) hsf_notmem⟩
    · rw [hread_proc t₁ ht₁]
      update_simp [hd'm]
      exact ⟨fun h => absurd h (ne_of_lt (hInv.proc_id_lt t₁ ht₁)),
        fun h => absurd (h.symm ▸ Finset.mem_image_of_mem _ ht₁) hsf_notmem⟩
    · rw [hread_proc t₁ ht₁, hread_proc t₂ ht₂]
      exact hInv.proc_iff t₁ ht₁ t₂ ht₂

/-! ### Execution of inner and outer canonicalization blocks -/

/-- Standalone specification of `canonHashStoreCode` for a single subcube `(U, sub)`. -/
private theorem exec_canonHashStoreCode (x : MCSP.Instance) {w U U' sub : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {d0 d : Data 28} (hc : CanonUpTo x U d0.mem)
    (hInv : CanonInnerInv x U U' (2 ^ j.val) d0 sub 1 d) :
    ∃ m, ExecWithin w canonHashStoreCode d m 17 ∧
      BaseRegs x m ∧
      m.regs rU = U ∧ m.regs rS = 2 ^ x.arity - 1 - U ∧
      m.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      m.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧
      m.regs rBitJ = 2 ^ j.val ∧ m.regs rStamp = U + 1 ∧
      m.regs rSub = sub ∧ m.regs rDone = 1 ∧
      (∀ (d' : Data 28), d'.mem = m.mem →
        BaseRegs x d' → d'.regs rU = U → d'.regs rS = 2 ^ x.arity - 1 - U →
        d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
        d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) →
        d'.regs rBitJ = 2 ^ j.val → d'.regs rStamp = U + 1 →
        d'.regs rNextId = m.regs rNextId →
        d'.regs rSub = (canonNextState x.arity U sub).1 →
        d'.regs rDone = (canonNextState x.arity U sub).2 →
        CanonInnerInv x U U' (2 ^ j.val) d0 (canonNextState x.arity U sub).1
          (canonNextState x.arity U sub).2 d') := by
  have hn_pos : 0 < x.arity := Fin.pos j
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  set N := 2 ^ x.arity
  set S := N - 1 - U
  let bitJ := 2 ^ j.val
  have hS_lt : S < N := by omega
  have hU'_lt : U' < U := hU'_eq ▸ Nat.sub_lt (by omega) (Nat.two_pow_pos j.val)
  have hU'_ltN : U' < N := lt_trans hU'_lt hUlt
  have hsubS : sub ∈ submaskSet S := (hInv.state_ok.resolve_left fun h => by omega).2
  have hsub_ltN : sub < N := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  obtain ⟨hpairKey_lt, hpairKey_iff⟩ := canonPairKey_spec x hUlt hjU hU'_eq hU'_mask hc
  obtain ⟨hsub1, hsub2⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask hsubS
  have hsub_add_ltN : sub + bitJ < N :=
    ((mem_submaskSet_iff_subset (by omega : N - 1 - U' < N)).mp hsub2).1
  -- Read child IDs from `d0` via the frame condition and check all word-width bounds.
  have hread0 : d.mem (idBase x.arity + (U' <<< x.arity) + sub) =
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub) :=
    hInv.frame _ (Or.inl (obdd_row_lt_of_lt hU'_lt hsub_ltN))
  have hread1 : d.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ) =
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ) :=
    hInv.frame _ (Or.inl (add_assoc (idBase x.arity + (U' <<< x.arity)) sub bitJ ▸
      obdd_row_lt_of_lt hU'_lt hsub_add_ltN))
  dsimp only [bitJ] at hread1
  have hid0_lt := hc.id_lt U' hU'_lt sub hsub1 hn_pos
  set key := d0.mem (idBase x.arity + (U' <<< x.arity) + sub) <<< x.arity +
    d0.mem (idBase x.arity + (U' <<< x.arity) + sub + bitJ)
  have hkey_lt : key < 4 ^ x.arity := hpairKey_lt sub hsubS
  have hnext_lt : d.regs rNextId < N := by
    have hproc_ss : canonProc x.arity U sub 1 ⊂ submaskSet S :=
      (Finset.ssubset_iff_of_subset (by simp [canonProc, S, N])).mpr
        ⟨sub, hsubS, by simp [canonProc]⟩
    have h1 : d.regs rNextId < (submaskSet S).card :=
      hInv.nextId_eq ▸ Finset.card_image_le.trans_lt (Finset.card_lt_card hproc_ss)
    rw [card_submaskSet hS_lt] at h1
    exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity)))
  have hshU := obdd_shift_add_lt_four_pow hUlt hsub_ltN
  have hshU' := obdd_shift_add_lt_four_pow hU'_ltN hsub_ltN
  have hshU'1 := obdd_shift_add_lt_four_pow hU'_ltN hsub_add_ltN
  have hshId0 := obdd_shift_add_lt_four_pow hid0_lt (Nat.two_pow_pos x.arity)
  have hfa0 : Fits w (idBase x.arity + (U' <<< x.arity) + sub) := obdd_addr_fits hw (by wram_omega)
  have hfa1 : Fits w (idBase x.arity + (U' <<< x.arity) + sub + bitJ) :=
    obdd_addr_fits hw (by wram_omega)
  have hfsh0 : Fits w (d0.mem (idBase x.arity + (U' <<< x.arity) + sub) <<< x.arity) :=
    obdd_addr_fits hw (by omega)
  have hfkey : Fits w key := obdd_addr_fits hw (by omega)
  have hfsAddr : Fits w (stampBase x.arity + key) := obdd_addr_fits hw (by wram_omega)
  have hfvAddr : Fits w (valBase x.arity + key) := obdd_addr_fits hw (by wram_omega)
  have hfdst : Fits w (idBase x.arity + (U <<< x.arity) + sub) := obdd_addr_fits hw (by wram_omega)
  have hfnext1 : Fits w (d.regs rNextId + 1) := obdd_addr_fits hw (by omega)
  have hdb := hInv.base
  -- Symbolically execute `canonHashStoreCode` and discharge hit/miss branches.
  refine (WP.mono' (Q := fun m t => t ≤ 17 ∧
      m.regs rU = U ∧ m.regs rS = S ∧ m.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      m.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧ m.regs rBitJ = bitJ ∧
      m.regs rStamp = U + 1 ∧ m.regs rSub = sub ∧ m.regs rDone = 1 ∧
      (∀ (d' : Data 28), d'.mem = m.mem → BaseRegs x d' → d'.regs rU = U → d'.regs rS = S →
        d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
        d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) → d'.regs rBitJ = bitJ →
        d'.regs rStamp = U + 1 → d'.regs rNextId = m.regs rNextId →
        d'.regs rSub = (canonNextState x.arity U sub).1 →
        d'.regs rDone = (canonNextState x.arity U sub).2 →
        CanonInnerInv x U U' bitJ d0 (canonNextState x.arity U sub).1
          (canonNextState x.arity U sub).2 d')) ?_
    (fun m t he ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨ht, hdb.of_preserves he (fun _ => preserves_base_canonHashStore),
        h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)).exists_execWithin
  wram_exec [canonHashStoreCode, hdb.zero, hdb.one, hdb.three, hdb.n, hdb.thr, hdb.twoN,
    hdb.all, hdb.fourN, hdb.cntB, hdb.dpB, hdb.idB, hdb.stampB, hdb.valB,
    hInv.rU_eq, hInv.rS_eq, hInv.rRowU_eq, hInv.rRowUp_eq, hInv.rBitJ_eq, hInv.rStamp_eq,
    hInv.rSub_eq, hInv.rDone_eq, hread0, hread1]
  · exact ⟨by wram_simp [hInv.rU_eq], by wram_simp [hInv.rS_eq, S, N],
      by wram_simp [hInv.rRowU_eq], by wram_simp [hInv.rRowUp_eq],
      by wram_simp [hInv.rBitJ_eq, bitJ], by wram_simp [hInv.rStamp_eq],
      by wram_simp [hInv.rSub_eq], by wram_simp [hInv.rDone_eq],
      fun d' hd'm hd'b hd'U hd'S hd'RowU hd'RowUp hd'BitJ hd'Stamp hd'Next hd'Sub hd'Done =>
        canonInnerInv_hit x hUlt hInv hsubS hpairKey_lt hpairKey_iff ‹_›
          (by simpa only [Data.write_mem, Data.set_mem, canonPairKey] using hd'm) hd'b hd'U hd'S
          hd'RowU hd'RowUp hd'BitJ hd'Stamp (hd'Next.trans (by wram_simp)) hd'Sub hd'Done⟩
  · exact ⟨by wram_simp [hInv.rU_eq], by wram_simp [hInv.rS_eq, S, N],
      by wram_simp [hInv.rRowU_eq], by wram_simp [hInv.rRowUp_eq],
      by wram_simp [hInv.rBitJ_eq, bitJ], by wram_simp [hInv.rStamp_eq],
      by wram_simp [hInv.rSub_eq], by wram_simp [hInv.rDone_eq],
      fun d' hd'm hd'b hd'U hd'S hd'RowU hd'RowUp hd'BitJ hd'Stamp hd'Next hd'Sub hd'Done =>
        canonInnerInv_miss x hUlt hInv hsubS hpairKey_lt hpairKey_iff ‹_›
          (by simpa only [Data.write_mem, Data.set_mem, canonPairKey] using hd'm) hd'b hd'U hd'S
          hd'RowU hd'RowUp hd'BitJ hd'Stamp (hd'Next.trans (by wram_simp)) hd'Sub hd'Done⟩

/-- Standalone specification of `canonSubStepCode` advancing `(sub, 1)` to `canonNextState`. -/
private theorem exec_canonSubStepCode (x : MCSP.Instance) {w U U' sub : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUlt : U < 2 ^ x.arity)
    {d0 m : Data 28} (hmb : BaseRegs x m)
    (hmU : m.regs rU = U) (hmS : m.regs rS = 2 ^ x.arity - 1 - U)
    (hmRowU : m.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hmRowUp : m.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hmBitJ : m.regs rBitJ = 2 ^ j.val) (hmStamp : m.regs rStamp = U + 1)
    (hmSub : m.regs rSub = sub) (hmDone : m.regs rDone = 1) (hsub_lt : sub < 2 ^ x.arity)
    (hlift : ∀ (d' : Data 28), d'.mem = m.mem →
      BaseRegs x d' → d'.regs rU = U → d'.regs rS = 2 ^ x.arity - 1 - U →
      d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
      d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) →
      d'.regs rBitJ = 2 ^ j.val → d'.regs rStamp = U + 1 →
      d'.regs rNextId = m.regs rNextId →
      d'.regs rSub = (canonNextState x.arity U sub).1 →
      d'.regs rDone = (canonNextState x.arity U sub).2 →
      CanonInnerInv x U U' (2 ^ j.val) d0 (canonNextState x.arity U sub).1
        (canonNextState x.arity U sub).2 d') :
    ∃ y, ExecWithin w canonSubStepCode m y 4 ∧
      CanonInnerInv x U U' (2 ^ j.val) d0 (canonNextState x.arity U sub).1
        (canonNextState x.arity U sub).2 y := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hfsub1 : Fits w (sub - 1) := obdd_addr_fits hw (by omega)
  have hfsubnext : Fits w ((sub - 1) &&& (2 ^ x.arity - 1 - U)) := by
    have : (sub - 1) &&& (2 ^ x.arity - 1 - U) ≤ 2 ^ x.arity - 1 - U := Nat.and_le_right
    exact obdd_addr_fits hw (by omega)
  refine (WP.mono' (Q := fun y t => t ≤ 4 ∧ y.mem = m.mem ∧
      y.regs rU = U ∧ y.regs rS = 2 ^ x.arity - 1 - U ∧
      y.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      y.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧
      y.regs rBitJ = 2 ^ j.val ∧ y.regs rStamp = U + 1 ∧
      y.regs rNextId = m.regs rNextId ∧
      y.regs rSub = (canonNextState x.arity U sub).1 ∧
      y.regs rDone = (canonNextState x.arity U sub).2) ?_
    (fun y t he ⟨ht, hmem, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      ⟨ht, hlift y hmem (hmb.of_preserves he (fun _ => preserves_base_canonSubStep))
        h1 h2 h3 h4 h5 h6 h7 h8 h9⟩)).exists_execWithin
  wram_exec [canonSubStepCode, hmb.zero, hmb.one, hmS, hmSub, hmDone]
  · refine ⟨rfl, by wram_simp [hmU], by wram_simp [hmS], by wram_simp [hmRowU],
      by wram_simp [hmRowUp], by wram_simp [hmBitJ], by wram_simp [hmStamp],
      by wram_simp, by wram_simp [canonNextState, ‹sub = 0›, hmSub],
      by wram_simp [canonNextState, ‹sub = 0›, hmb.zero]⟩
  · refine ⟨rfl, by wram_simp [hmU], by wram_simp [hmS], by wram_simp [hmRowU],
      by wram_simp [hmRowUp], by wram_simp [hmBitJ], by wram_simp [hmStamp],
      by wram_simp, by wram_simp [canonNextState, ‹¬sub = 0›],
      by wram_simp [canonNextState, ‹¬sub = 0›, hmDone]⟩

/-- Standalone specification of `canonOuterSetupCode` establishing `CanonInnerInv` at `(S, 1)`. -/
private theorem exec_canonOuterSetupCode (x : MCSP.Instance) {w U : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    {j : Fin x.arity} (hU'_eq : (U &&& (U - 1)) = U - 2 ^ j.val)
    (hbitJ_eq : U - (U &&& (U - 1)) = 2 ^ j.val)
    {d0 : Data 28} (hb : BaseRegs x d0) (hrU : d0.regs rU = U)
    (hc : CanonUpTo x U d0.mem) :
    ∃ d1, ExecWithin w canonOuterSetupCode d0 d1 12 ∧
      CanonInnerInv x U (U &&& (U - 1)) (2 ^ j.val) d0 (2 ^ x.arity - 1 - U) 1 d1 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h4n : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by omega)
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  set S := 2 ^ x.arity - 1 - U
  set U' := U &&& (U - 1)
  have hU'_lt : U' < U := hU'_eq ▸ Nat.sub_lt hUpos (Nat.two_pow_pos j.val)
  have hU'_ltN : U' < 2 ^ x.arity := lt_trans hU'_lt hUlt
  have hS_sub : S ∈ submaskSet S := by rw [mem_submaskSet_iff, Nat.and_self]
  have hshU : U <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using obdd_shift_add_lt_four_pow hUlt (Nat.two_pow_pos x.arity)
  have hshU' : U' <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using obdd_shift_add_lt_four_pow hU'_ltN (Nat.two_pow_pos x.arity)
  have hfS : Fits w S := obdd_addr_fits hw (by omega)
  have hfU1 : Fits w (U - 1) := obdd_addr_fits hw (by omega)
  have hfU' : Fits w U' := obdd_addr_fits hw (by omega)
  have hfbitJ : Fits w (2 ^ j.val) := obdd_addr_fits hw (by omega)
  have hfshU : Fits w (U <<< x.arity) := obdd_addr_fits hw (by omega)
  have hfshU' : Fits w (U' <<< x.arity) := obdd_addr_fits hw (by omega)
  have hfrowU : Fits w (idBase x.arity + (U <<< x.arity)) := obdd_addr_fits hw (by wram_omega)
  have hfrowUp : Fits w (idBase x.arity + (U' <<< x.arity)) := obdd_addr_fits hw (by wram_omega)
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  have hfStamp : Fits w (U + 1) := obdd_addr_fits hw (by omega)
  have hproc0 : canonProc x.arity U S 1 = ∅ := by
    ext t
    simp only [canonProc, ↓reduceIte, Finset.mem_filter, Finset.notMem_empty, iff_false,
      not_and, not_lt]
    intro ht
    have h := mem_submaskSet_iff.mp ht
    exact h ▸ Nat.and_le_right
  refine (WP.mono' (Q := fun d1 t => t ≤ 12 ∧ d1.mem = d0.mem ∧
      d1.regs rU = U ∧ d1.regs rS = S ∧
      d1.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      d1.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧
      d1.regs rBitJ = 2 ^ j.val ∧ d1.regs rStamp = U + 1 ∧
      d1.regs rSub = S ∧ d1.regs rDone = 1 ∧ d1.regs rNextId = 0) ?_
    (fun d1 t he ⟨ht, hmem, hU, hS', hRU, hRUp, hBJ, hSt, hSub, hDn, hNx⟩ =>
      ⟨ht,
        { base := hb.of_preserves he (fun _ => preserves_base_canonOuterSetup)
          rU_eq := hU, rS_eq := hS', rRowU_eq := hRU, rRowUp_eq := hRUp
          rBitJ_eq := hBJ, rStamp_eq := hSt, rSub_eq := hSub, rDone_eq := hDn
          state_ok := Or.inr ⟨rfl, hS_sub⟩
          nextId_eq := by simp [hNx, hproc0]
          proc_id_lt := fun _ h => by simp [hproc0] at h
          proc_stamp_eq := fun _ h => by simp [hproc0] at h
          proc_val_eq := fun _ h => by simp [hproc0] at h
          stamp_back := fun key hkey hst => by
            rw [hmem] at hst
            have := hc.stamp_le key hkey
            omega
          proc_iff := fun _ h => by simp [hproc0] at h
          stamp_le := fun key hkey => hmem ▸ (hc.stamp_le key hkey).trans (Nat.le_succ U)
          frame := fun a _ => congrFun hmem a }⟩)).exists_execWithin
  wram_exec [canonOuterSetupCode, hb.zero, hb.one, hb.three, hb.n, hb.thr, hb.twoN, hb.all,
    hb.fourN, hb.cntB, hb.dpB, hb.idB, hb.stampB, hb.valB, hrU, hbitJ_eq]
  refine ⟨rfl, by wram_simp [hrU], by wram_simp [S], by wram_simp, by wram_simp [U'],
    by wram_simp [U', hbitJ_eq], by wram_simp, by wram_simp [S], by wram_simp, by wram_simp⟩

/-- Standalone loop lemma for the inner submask loop of `canonOuterBody`. -/
private theorem exec_canonInnerLoop (x : MCSP.Instance) {w U U' : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {d0 d1 : Data 28} (hc : CanonUpTo x U d0.mem)
    (hd1 : CanonInnerInv x U U' (2 ^ j.val) d0 (2 ^ x.arity - 1 - U) 1 d1) :
    ∃ (st' : ℕ × ℕ) (z : Data 28),
      ExecWithin w (.loop (.lt rZero rDone) canonInnerBody) d1 z
        (2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) * (21 + 2) + 2) ∧
      CanonInnerInv x U U' (2 ^ j.val) d0 st'.1 st'.2 z ∧ ¬Cond.Holds (.lt rZero rDone) z := by
  set S := 2 ^ x.arity - 1 - U
  have hS_lt : S < 2 ^ x.arity :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos x.arity) Nat.zero_lt_one)
  let μ : ℕ × ℕ → ℕ := fun st =>
    if st.2 = 1 then ((submaskSet S).filter (· ≤ st.1)).card else 0
  have hμ_init : μ (S, 1) = 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) := by
    simp only [μ, ↓reduceIte]
    have hfilt : (submaskSet S).filter (· ≤ S) = submaskSet S :=
      Finset.filter_true_of_mem fun t ht => mem_submaskSet_iff.mp ht ▸ Nat.and_le_right
    rw [hfilt, card_submaskSet hS_lt, maskToFinset_compl hUlt, Finset.card_compl, Fintype.card_fin]
  rw [← hμ_init]
  refine ExecWithin.loop_invariant_state (T := 21)
    (fun st d => CanonInnerInv x U U' (2 ^ j.val) d0 st.1 st.2 d) μ (s := (S, 1)) (x := d1)
    ?_ hd1
  rintro ⟨sub, done⟩ d hInv hcond
  have hdone1 : done = 1 ∧ sub ∈ submaskSet S := by
    simp only [Cond.holds_lt, hInv.base.zero, hInv.rDone_eq] at hcond
    rcases hInv.state_ok with rfl | h
    · omega
    · exact h
  rcases hdone1 with ⟨rfl, hsubS⟩
  have hsub_ltN : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  set st' := canonNextState x.arity U sub
  have hrem_dec : μ st' < μ (sub, 1) := by
    by_cases hsub0 : sub = 0
    · subst hsub0
      simp only [st', canonNextState, ↓reduceIte, μ]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨hsubS, le_rfl⟩⟩
    · simp only [st', canonNextState, hsub0, ↓reduceIte, μ]
      obtain ⟨_, hstep_lt, _⟩ := submask_step_spec hsubS (by omega)
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨sub, Finset.mem_filter.mpr ⟨hsubS, le_rfl⟩,
          fun h => Nat.not_le.mpr hstep_lt (Finset.mem_filter.mp h).2⟩
      · intro t ht
        obtain ⟨htS, htle⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨htS, htle.trans hstep_lt.le⟩
  obtain ⟨m, hm_exec, hmb, hmU, hmS, hmRowU, hmRowUp, hmBitJ, hmStamp, hmSub, hmDone, hlift⟩ :=
    exec_canonHashStoreCode x hw hUpos hUlt hjU hU'_eq hU'_mask hc hInv
  obtain ⟨y, hy_exec, hy_inv⟩ :=
    exec_canonSubStepCode x hw hUlt hmb hmU hmS hmRowU hmRowUp hmBitJ hmStamp hmSub hmDone
      hsub_ltN hlift
  exact ⟨st', y, hm_exec.seq hy_exec, hy_inv, hrem_dec⟩

/-- Execution of `canonOuterBody` for a single positive free-variable mask `U` (`1 ≤ U < 2 ^ n`).
-/
private theorem exec_canonOuterBody (x : MCSP.Instance) {w U : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    {d0 : Data 28} (hb : BaseRegs x d0) (hrU : d0.regs rU = U)
    (hc : CanonUpTo x U d0.mem) :
    ∃ y, ExecWithin w canonOuterBody d0 y
        (23 * 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) + 17) ∧
      BaseRegs x y ∧ y.regs rU = U + 1 ∧ CanonUpTo x (U + 1) y.mem := by
  have hn_pos : 0 < x.arity := by
    by_contra h0
    have heq0 : x.arity = 0 := by omega
    rw [heq0, pow_zero] at hUlt
    omega
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  obtain ⟨j, hjU, hU'_eq, hbitJ_eq, hU'_mask⟩ := clear_lowest_bit (by omega) hUlt
  set N := 2 ^ x.arity
  set S := N - 1 - U
  have hS_lt : S < N := by omega
  -- Phase 1: run outer setup and inner submask loop.
  have hsetup := exec_canonOuterSetupCode x hw hUpos hUlt hU'_eq hbitJ_eq hb hrU hc
  unfold canonOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_call hsetup with d1 hd1_inv
  obtain ⟨st', hinner'⟩ := exec_canonInnerLoop x hw hUpos hUlt hjU hU'_eq hU'_mask hc hd1_inv
  wram_call hinner' with z ⟨hInvZ, hstopZ⟩
  have hzb := hInvZ.base
  have hdone0 : st'.2 = 0 := by
    simp only [Cond.holds_lt, hzb.zero, hInvZ.rDone_eq] at hstopZ
    rcases hInvZ.state_ok with h | ⟨h, _⟩
    · exact h
    · omega
  have hproc_all : canonProc x.arity U st'.1 st'.2 = submaskSet S := by
    simp [canonProc, hdone0, S, N]
  have hcntU : z.regs rNextId = (subfunctions x.function (maskToFinset (n := x.arity) U)).card := by
    rw [hInvZ.nextId_eq, hproc_all, image_subfunAt_eq_subfunctions x.function hUlt]
  have hnext_leN : z.regs rNextId ≤ N := by
    rw [hcntU, ← image_subfunAt_eq_subfunctions x.function hUlt]
    calc ((submaskSet S).image (subfunAt x.function U)).card
        ≤ (submaskSet S).card := Finset.card_image_le
      _ = 2 ^ (maskToFinset (n := x.arity) S).card := card_submaskSet hS_lt
      _ ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity))
  -- Phase 2: write `countArr[U]`, increment `rU`, and extend `CanonUpTo` to `U + 1`.
  have hfcntU : Fits w (cntBase x.arity + U) := obdd_addr_fits hw (by wram_omega)
  have hfU1' : Fits w (U + 1) := obdd_addr_fits hw (by omega)
  have hcnt_lt_id : ∀ V < N, cntBase x.arity + V < idBase x.arity := fun V hV => by
    wram_omega
  have hcntU_lt_row (V sub : ℕ) : cntBase x.arity + U < idBase x.arity + (V <<< x.arity) + sub :=
    Nat.lt_of_lt_of_le (hcnt_lt_id U hUlt)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  wram_exec [hzb.cntB, hzb.one, hInvZ.rU_eq]
  refine ⟨by repeat (first | exact hzb | apply BaseRegs.wr | apply BaseRegs.st _ (by decide)),
    by wram_simp, { cnt := ?_, id_lt := ?_, id_iff := ?_, stamp_le := ?_, table_eq := ?_ }⟩
  · intro V hV
    simp only [Data.set_mem, Data.write_mem]
    by_cases hVU : V = U
    · subst hVU
      rw [Function.update_self, hcntU]
    · rw [Function.update_of_ne (by omega),
        hInvZ.frame _ (Or.inl (lt_of_lt_of_le (hcnt_lt_id V (by omega)) (Nat.le_add_right _ _)))]
      exact hc.cnt V (by omega)
  · intro V hV sub hsub _
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (ne_of_gt (hcntU_lt_row V sub))]
    by_cases hVU : V = U
    · subst hVU
      exact lt_of_lt_of_le (hInvZ.proc_id_lt sub (hproc_all ▸ hsub)) hnext_leN
    · have hsub_lt : sub < N := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub).1
      rw [hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hsub_lt))]
      exact hc.id_lt V (by omega) sub hsub hn_pos
  · intro V hV sub₁ hsub₁ sub₂ hsub₂
    simp only [Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (ne_of_gt (hcntU_lt_row V sub₁)),
      Function.update_of_ne (ne_of_gt (hcntU_lt_row V sub₂))]
    by_cases hVU : V = U
    · subst hVU
      exact hInvZ.proc_iff sub₁ (hproc_all ▸ hsub₁) sub₂ (hproc_all ▸ hsub₂)
    · have hlt₁ : sub₁ < N := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub₁).1
      have hlt₂ : sub₂ < N := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub₂).1
      rw [hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hlt₁)),
        hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hlt₂))]
      exact hc.id_iff V (by omega) sub₁ hsub₁ sub₂ hsub₂
  · intro key hkey
    update_simp
    exact hInvZ.stamp_le key hkey
  · intro t ht
    update_simp
    rw [hInvZ.frame _ (Or.inl (lt_of_lt_of_le (by wram_omega) (Nat.le_add_right _ _)))]
    exact hc.table_eq t ht

/-- Execution of the shared `canonicalizeCode` across all `3 ^ x.arity` subcubes. -/
theorem exec_canonicalizeCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w canonicalizeCode (.init (encodeMCSPWords x)) y
        (23 * 3 ^ x.arity + 29 * 2 ^ x.arity + 26) ∧
      BaseRegs x y ∧ CanonUpTo x (2 ^ x.arity) y.mem := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hf1 : Fits w 1 := obdd_fits_bound hw (by omega)
  unfold canonicalizeCode
  refine (WP.seq ?_).exists_execWithin
  wram_call (exec_setupCode x hw) with y1 ⟨hb1, hmem1⟩
  wram_call (exec_initU0Code x hw hb1 hmem1) with y2 ⟨hb2, hc2⟩
  wram_exec [hb2.zero, hb2.one, hb2.three, hb2.n, hb2.thr, hb2.twoN, hb2.all, hb2.fourN,
    hb2.cntB, hb2.dpB, hb2.idB, hb2.stampB, hb2.valB]
  refine WP.name fun d1 hd1 => ?_
  set N := 2 ^ x.arity
  let charge (U : ℕ) : ℕ := 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card)
  -- Iterate `canonOuterBody` over `U = 1 .. 2 ^ n - 1` with additive charge `2 ^ (n - |U|)`.
  have hloop : ∃ z,
      ExecWithin w (.loop (.lt rU rTwoN) canonOuterBody) d1 z
        (23 * iterationSum (· + 1) charge (N - 1) 1 + (23 + 17 + 2) * (N - 1) + 2) ∧
      CanonOuterInv x 0 ((· + 1)^[N - 1] 1) z := by
    subst hd1
    apply ExecWithin.loop_invariant_state_additive (C := 23) (D := 17)
      (CanonOuterInv x) (· + 1) charge
    · intro U d hI
      simp only [Cond.holds_lt, hI.rU_eq, hI.base.twoN]
      have := hI.sum_eq
      omega
    · intro rem U d hI
      have hUlt : U < N := by
        have := hI.sum_eq
        omega
      refine ⟨by simpa only [Cond.holds_lt, hI.rU_eq, hI.base.twoN] using hUlt, ?_⟩
      obtain ⟨y, hy, hyb, hyU, hyc⟩ :=
        exec_canonOuterBody x hw hI.u_pos hUlt hI.base hI.rU_eq hI.canon
      have hy' : ExecWithin w canonOuterBody d y (23 * (charge U + 1) + 17) :=
        hy.mono (by
          dsimp only [charge]
          omega)
      exact ⟨y, hy', {
        sum_eq := by
          have := hI.sum_eq
          omega
        u_pos := by omega
        base := hyb
        rU_eq := hyU
        canon := hyc }⟩
    · exact
        { sum_eq := by omega
          u_pos := le_rfl
          base := by repeat (first | exact hb2 | apply BaseRegs.st _ (by decide))
          rU_eq := by wram_simp
          canon := by wram_simp [hc2] }
  wram_call hloop with z hzI
  -- Sum the charges across `U = 1 .. N - 1` together with `charge 0 = N` to reach `3 ^ n`.
  have hsum_bound : iterationSum (· + 1) charge (N - 1) 1 + N = 3 ^ x.arity := by
    rw [iterationSum_add_one]
    have hN_succ : N = (N - 1) + 1 := (Nat.sub_add_cancel h2n).symm
    have hsplit : ∑ U ∈ Finset.range N, charge U =
        charge 0 + ∑ i ∈ Finset.range (N - 1), charge (1 + i) := by
      conv_lhs => rw [hN_succ, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => congrArg charge (by omega)
    have hc0 : charge 0 = N := by simp [charge, maskToFinset_zero, N]
    have htot := sum_two_pow_sub_card x.arity
    change ∑ U ∈ Finset.range N, charge U = 3 ^ x.arity at htot
    omega
  have hzc := hzI.canon
  have hiter_eq : (· + 1)^[N - 1] 1 = N := by
    simp [Nat.add_sub_of_le h2n]
  rw [hiter_eq] at hzc
  refine ⟨?_, hzI.base, hzc⟩
  have h23 : 23 * iterationSum (· + 1) charge (N - 1) 1 + 23 * N = 23 * 3 ^ x.arity := by
    rw [← Nat.mul_add, hsum_bound]
  dsimp only [N] at h23 ⊢
  omega

end Cslib.MCSP.OBDDReg
