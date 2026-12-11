/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Echelon
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Subroutines
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.UpdateSimp

/-!
# Internal loop-level execution verification for `sparseRazShpilkaCode`

Proves the loop-level execution contracts (`termRowLoop_spec`, `termLoop_spec`,
`insertAllRowsLoop_spec`, `groupBody_spec`, `groupLoop_spec`, `layerBody_spec`, `layerLoop_spec`,
`setupCode_spec`, `finalCheckCode_spec`), stream layout invariant (`InitStreamSpec`), instruction
bound (`modSparseROABPTime_layerSum_le`), and top-level execution theorem
`exec_sparseRazShpilkaCode` certifying `sparseRazShpilkaCode` against `echelonDecide`.

Imported privately by `PolyTime` and `SparseRazShpilka` so none of these internal loop contracts
enter `CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka`'s public API.

## Implementation notes

* `InitStreamSpec` bundles the header words and `Block.HoldsList` stream invariant as a named
  `Prop`-valued `structure` rather than a 9-conjunct tuple.
* `layerStepCost_le` and `sum_layerStepCost_le` factor the per-layer instruction-bound algebra
  cleanly out of `modSparseROABPTime_layerSum_le`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP.Internal

open Cslib.Algorithms.WordRAM.ROABP Cslib.WordRAM Cslib.Algorithms.WordRAM.ROABP.Internal.Reg

/-! ## Term, group, and layer loop specifications -/

section LoopSpecs

variable {ω p w workBase : ℕ}

private theorem termRowLoop_spec (x : Data 28)
    (hp : 0 < p) (hcore : CoreRegs p w workBase x)
    (t : GroupedCellTerm) (ht : t.Valid w p)
    {currU W : Matrix (Fin w) (Fin w) ℕ}
    (hU_lt : ∀ i j, currU i j < p) (hW_lt : ∀ i j, W i j < p)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hW_mem : MatMem x.mem (workBase + 2 * w + 2 * (w * w)) w W)
    (hu0 : x.regs uReg = 0) (hd0 : x.regs tmpD = workBase + w)
    (hb0 : x.regs tmpB = workBase + 2 * w + 2 * (w * w))
    (hrb : x.regs rowBase = t.row) (hpb : x.regs pivBase = t.col) (hca : x.regs tmpA = t.coeff)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt uReg wReg) termRowBody) x y (14 * w + 2) ∧
      MatMem y.mem (workBase + 2 * w + 2 * (w * w)) w
        (Matrix.of fun u j =>
          if t.col = j.val then (W u j + (currU u ⟨t.row, ht.row_lt⟩ * t.coeff) % p) % p
          else W u j) ∧
      FrameOutside (workBase + 2 * w + 2 * (w * w)) (workBase + 2 * w + 3 * (w * w))
        x.mem y.mem := by
  obtain ⟨⟨ht_row, ht_col⟩, ht_coeff⟩ := ht
  dsimp only [WordFit] at hfit
  have hp_le : p ≤ p * p := Nat.le_mul_self p
  let P (k : ℕ) (s : Data 28) : Prop :=
    s.regs tmpD = workBase + w + k * w ∧
    s.regs tmpB = workBase + 2 * w + 2 * (w * w) + k * w ∧
    (∀ u j : Fin w, s.mem (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) =
      if u.val < k ∧ t.col = j.val then
        (W u j + (currU u ⟨t.row, ht_row⟩ * t.coeff) % p) % p
      else W u j) ∧
    FrameOutside (workBase + 2 * w + 2 * (w * w)) (workBase + 2 * w + 3 * (w * w)) x.mem s.mem
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := w) (T := 12) P (by decide) hcore.hw
    (by
      rw [hu0]
      exact Nat.zero_le _)
    ⟨by simpa [hu0] using hd0, by simpa [hu0] using hb0,
      fun u j => by simpa [hu0] using hW_mem u j, fun _ _ => rfl⟩ ?_ ?_
  · intro k hk v m hk_eq ⟨shd, shb, hWcur, sfr⟩
    wram_simp at hk_eq shd shb hWcur sfr
    let u₀ : Fin w := ⟨k, hk⟩
    have huw_le : (k + 1) * w ≤ w * w := Nat.mul_le_mul_right w hk
    have huw_eq : k * w + w = (k + 1) * w := by ring
    have hlt_row := List.mul_add_lt_sq hk ht_row
    have hlt_col := List.mul_add_lt_sq hk ht_col
    have hU_val : m (workBase + w + k * w + t.row) = currU u₀ ⟨t.row, ht_row⟩ := by
      rw [sfr (workBase + w + k * w + t.row) (by omega)]
      exact hcu_mem u₀ ⟨t.row, ht_row⟩
    have hW_val : m (workBase + 2 * w + 2 * (w * w) + k * w + t.col) =
        W u₀ ⟨t.col, ht_col⟩ := by
      simpa [u₀] using hWcur u₀ ⟨t.col, ht_col⟩
    have hmul_le : currU u₀ ⟨t.row, ht_row⟩ * t.coeff ≤ p * p :=
      Nat.mul_le_mul (hU_lt u₀ ⟨t.row, ht_row⟩).le ht_coeff.le
    have hmod1_lt : currU u₀ ⟨t.row, ht_row⟩ * t.coeff % p < p := Nat.mod_lt _ hp
    have hW_lt0 := hW_lt u₀ ⟨t.col, ht_col⟩
    have hmod2_lt : (W u₀ ⟨t.col, ht_col⟩ + currU u₀ ⟨t.row, ht_row⟩ * t.coeff % p) % p < p :=
      Nat.mod_lt _ hp
    wram_exec * [termRowBody, hcore.hp, hcore.hw, hcore.hone, shd, shb, hrb, hpb, hca,
      hk_eq, hU_val, hW_val]
    refine ⟨by wram_simp [hk_eq], ?_, ?_, ?_, ?_⟩
    · wram_simp
      ring
    · wram_simp
      ring
    · intro u j
      wram_simp [Data.write_mem]
      by_cases huj : u = u₀ ∧ t.col = j.val
      · obtain ⟨rfl, hjc⟩ := huj
        have hjf : j = ⟨t.col, ht_col⟩ := Fin.ext hjc.symm
        subst hjf
        rw [Function.update_self]
        simp [u₀]
      · have hne : ¬(u.val = k ∧ j.val = t.col) := fun ⟨h1, h2⟩ => huj ⟨Fin.ext h1, h2.symm⟩
        update_simp
        rw [hWcur u j]
        have hiff : (u.val ≤ k ∧ t.col = j.val) ↔ (u.val < k ∧ t.col = j.val) := by
          constructor
          · rintro ⟨hu, hj⟩
            have hne : u.val ≠ k := fun h => huj ⟨Fin.ext h, hj⟩
            exact ⟨by omega, hj⟩
          · rintro ⟨hu, hj⟩
            exact ⟨by omega, hj⟩
        simp [hiff]
    · intro a ha
      update_simp
      exact sfr a ha
  · intro v m _ ⟨_, _, hWcur, yfr⟩
    refine ⟨?_, fun u j => by simpa [u.isLt] using hWcur u j, yfr⟩
    wram_simp [hu0]
    omega

private def encodeGroupTerms (terms : List GroupedCellTerm) : List ℕ :=
  terms.length :: (terms.flatMap fun t => [t.row, t.col, t.coeff])

private def encodeGroupedLayerOf (groups : List (List GroupedCellTerm)) : List ℕ :=
  groups.length :: (groups.flatMap encodeGroupTerms)

private theorem encodeGroupedLayer_eq (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    encodeGroupedLayer p states terms =
      encodeGroupedLayerOf (groupedLayerTerms p states terms) := by
  simp only [encodeGroupedLayer, encodeGroupedLayerOf, groupedLayerTerms, encodeGroupTerms,
    List.length_map, List.flatMap_map]

private theorem flatMap_triple_length (ts : List GroupedCellTerm) :
    (ts.flatMap fun t => [t.row, t.col, t.coeff]).length = 3 * ts.length := by
  induction ts with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem termLoop_spec (hp : 0 < p)
    {currU : Matrix (Fin w) (Fin w) ℕ} (hU_lt : ∀ i j, currU i j < p)
    (terms : List GroupedCellTerm) (ht_wf : ∀ t ∈ terms, t.Valid w p)
    (rest : List ℕ) (pos : ℕ)
    (hpos_end : pos + (terms.flatMap fun t => [t.row, t.col, t.coeff]).length +
      rest.length ≤ workBase)
    (W₀ : Matrix (Fin w) (Fin w) ℕ) (hW₀_lt : ∀ i j, W₀ i j < p)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (htrem : x.regs termsRem = terms.length)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hW_mem : MatMem x.mem (workBase + 2 * w + 2 * (w * w)) w W₀)
    (hstream : Block.HoldsList pos ((terms.flatMap fun t => [t.row, t.col, t.coeff]) ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt zero termsRem) termBody) x y
        (terms.length * (14 * w + 14) + 2) ∧
      y.regs cursor = pos + 3 * terms.length ∧
      MatMem y.mem (workBase + 2 * w + 2 * (w * w)) w
        (terms.foldl (fun W t =>
          Matrix.of fun u j =>
            if t.col = j.val then
              if hrow : t.row < w then
                (W u j + (currU u ⟨t.row, hrow⟩ * t.coeff) % p) % p
              else W u j
            else W u j) W₀) ∧
      FrameOutside (workBase + 2 * w + 2 * (w * w)) (workBase + 2 * w + 3 * (w * w))
        x.mem y.mem := by
  induction terms generalizing pos W₀ x with
  | nil =>
    have hstop : ¬ (Cond.lt zero termsRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, htrem]
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by simp), by simpa using hcur, hW_mem,
      fun _ _ => rfl⟩
  | cons t ts ih =>
    dsimp only [WordFit] at hfit
    have ht_cur : t.Valid w p := ht_wf t List.mem_cons_self
    have hts_wf : ∀ t' ∈ ts, t'.Valid w p := fun t' ht' => ht_wf t' (List.mem_cons_of_mem t ht')
    have hflat_cons : ((t :: ts).flatMap fun t => [t.row, t.col, t.coeff]) ++ rest =
        t.row :: t.col :: t.coeff :: ((ts.flatMap fun t => [t.row, t.col, t.coeff]) ++ rest) := by
      simp
    rw [hflat_cons] at hstream
    obtain ⟨hmem0, hst1⟩ := Block.holdsList_cons_iff.mp hstream
    obtain ⟨hmem1, hst2⟩ := Block.holdsList_cons_iff.mp hst1
    obtain ⟨hmem2, hst3⟩ := Block.holdsList_cons_iff.mp hst2
    have hpos3 : pos + 1 + 1 + 1 = pos + 3 := by omega
    rw [hpos3] at hst3
    have hflat_len : ((t :: ts).flatMap fun t => [t.row, t.col, t.coeff]).length =
        3 + (ts.flatMap fun t => [t.row, t.col, t.coeff]).length := by
      rw [flatMap_triple_length, flatMap_triple_length, List.length_cons]
      omega
    have hts_len := flatMap_triple_length ts
    have hcond : (Cond.lt zero termsRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, htrem]
    refine WP.exists_execWithin (WP.loop_iter hcond ?_)
    unfold termBody
    have hmem1' : x.mem (pos + 1) = t.col := hmem1
    have hmem2' : x.mem (pos + 2) = t.coeff := by simpa only [Nat.add_assoc] using hmem2
    wram_exec * [hcore.hzero, hcore.hone, hcore.hcu, hcore.hwm, hcur, hmem0, hmem1', hmem2']
    let W₁ : Matrix (Fin w) (Fin w) ℕ :=
      Matrix.of fun u j =>
        if t.col = j.val then (W₀ u j + (currU u ⟨t.row, ht_cur.row_lt⟩ * t.coeff) % p) % p
        else W₀ u j
    have hW₁_lt : ∀ u j, W₁ u j < p := fun u j => by
      simp only [W₁, Matrix.of_apply]
      split_ifs
      · exact Nat.mod_lt _ hp
      · exact hW₀_lt u j
    wram_call (termRowLoop_spec _ hp (by struct_frame hcore) t ht_cur
        hU_lt hW₀_lt (by simpa only [Data.set_mem] using hcu_mem)
        (by simpa only [Data.set_mem] using hW_mem) (by wram_simp)
        (by wram_simp [hcore.hcu]) (by wram_simp [hcore.hwm]) (by wram_simp [hmem0])
        (by wram_simp [hmem1']) (by wram_simp [hmem2']) hfit) framed
      with v₁ m₁ ⟨hz1_W, hz1_fr⟩
    wram_exec * [hcore.hone, htrem, List.length_cons]
    have hst3' : Block.HoldsList (pos + 3)
        ((ts.flatMap fun t => [t.row, t.col, t.coeff]) ++ rest) m₁ :=
      holdsList_frame hst3 hz1_fr (Or.inl (by
        simp only [List.length_append] at *
        omega))
    wram_call (ih hts_wf (pos + 3) (by omega) W₁ hW₁_lt _ (by struct_frame hcore)
        (by wram_simp) (by wram_simp)
        (by simpa only [Data.set_mem, Data.havoc_mem] using
          matMem_frame hcu_mem hz1_fr (Or.inl (by omega)))
        (by simpa only [Data.set_mem, Data.havoc_mem] using hz1_W)
        (by simpa only [Data.set_mem, Data.havoc_mem] using hst3'))
      with z₂ ⟨hz2_cur, hz2_W, hz2_fr⟩
    wram_simp at hz2_fr
    refine ⟨?_, ?_, by simpa only [List.foldl_cons, ht_cur.row_lt, ↓reduceDIte] using hz2_W,
      fun a ha => (hz2_fr a ha).trans (hz1_fr a ha)⟩
    · simp only [List.length_cons]
      have hmul : (ts.length + 1) * (14 * w + 14) = ts.length * (14 * w + 14) + (14 * w + 14) := by
        ring
      omega
    · rw [hz2_cur, List.length_cons]
      omega

private theorem insertAllRows_tail_mem {k : ℕ} {mem₀ mem₁ : ℕ → ℕ}
    {W : Matrix (Fin w) (Fin w) ℕ}
    (hWfr : FrameOutside (workBase + 2 * w + 2 * (w * w) + k * w)
      (workBase + 2 * w + 2 * (w * w) + k * w + w)
      (fun a => if workBase + 2 * w + 2 * (w * w) ≤ a ∧ a < workBase + 2 * w + 3 * (w * w)
        then mem₀ a else mem₁ a) mem₁)
    (sWrem : ∀ u j : Fin w, k ≤ u.val →
      mem₀ (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) = W u j) :
    ∀ u j : Fin w, k + 1 ≤ u.val →
      mem₁ (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) = W u j := fun u j hu => by
  have hlt_u := List.mul_add_lt_sq u.isLt j.isLt
  have hge_u : k * w + w ≤ u.val * w + j.val := by
    have : (k + 1) * w ≤ u.val * w := Nat.mul_le_mul_right w hu
    nlinarith
  have h1 := hWfr (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) (by omega)
  dsimp only at h1
  have hrange : workBase + 2 * w + 2 * (w * w) ≤
      workBase + 2 * w + 2 * (w * w) + u.val * w + j.val ∧
      workBase + 2 * w + 2 * (w * w) + u.val * w + j.val <
      workBase + 2 * w + 3 * (w * w) := by omega
  rw [ite_eq_left hrange] at h1
  exact h1.trans (sWrem u j (by omega))

private theorem insertAllRowsLoop_spec (hprime : p.Prime)
    {W : Matrix (Fin w) (Fin w) ℕ} (hW_lt : ∀ i j, W i j < p)
    {st₀ : EchelonState w} (hsh₀ : EchelonShape p st₀)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hu0 : x.regs uReg = 0) (hrb0 : x.regs rowBase = workBase + 2 * w + 2 * (w * w))
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st₀.has)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st₀.mat)
    (hW_mem : MatMem x.mem (workBase + 2 * w + 2 * (w * w)) w W)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt uReg wReg) insertAllRowsBody) x y
        (w * (rowBaseTime w + 4) +
          (pivotCount (insertAllRowsNat p W st₀).has - pivotCount st₀.has) *
            pivExtraTime p w + 2) ∧
      VecMem y.mem (workBase + w + w * w) w (insertAllRowsNat p W st₀).has ∧
      MatMem y.mem (workBase + 2 * w + w * w) w (insertAllRowsNat p W st₀).mat ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem := by
  dsimp only [WordFit] at hfit
  let stAt (k : ℕ) : EchelonState w :=
    ((List.finRange w).take k).foldl (fun st u => insertRowNat p st (fun j => W u j)) st₀
  have hshAt : ∀ k, EchelonShape p (stAt k) :=
    fun k => (echelonShape_foldl_insertRowNat hprime hW_lt ((List.finRange w).take k) hsh₀).1
  -- Induct over remaining rows `rem = w - k`, telescoping the amortized pivot-count cost.
  have hloop : ∀ (rem k : ℕ), k + rem = w → ∀ (s : Data 28),
      CoreRegs p w workBase s → s.regs uReg = k →
      s.regs rowBase = workBase + 2 * w + 2 * (w * w) + k * w →
      VecMem s.mem (workBase + w + w * w) w (stAt k).has →
      MatMem s.mem (workBase + 2 * w + w * w) w (stAt k).mat →
      (∀ u j : Fin w, k ≤ u.val →
        s.mem (workBase + 2 * w + 2 * (w * w) + u.val * w + j.val) = W u j) →
      ∃ y, ExecWithin ω (.loop (.lt uReg wReg) insertAllRowsBody) s y
          (rem * (rowBaseTime w + 4) +
            (pivotCount (stAt w).has - pivotCount (stAt k).has) * pivExtraTime p w + 2) ∧
        VecMem y.mem (workBase + w + w * w) w (stAt w).has ∧
        MatMem y.mem (workBase + 2 * w + w * w) w (stAt w).mat ∧
        FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) s.mem y.mem := by
    intro rem
    induction rem with
    | zero =>
      intro k hk s sc su _ snh snu _
      have hkw : k = w := by omega
      subst hkw
      have hstop : ¬ (Cond.lt uReg wReg).Holds s := by simp [Cond.holds_lt, su, sc.hw]
      exact ⟨s, (ExecWithin.loop_exit hstop).mono (by simp), snh, snu, fun _ _ => rfl⟩
    | succ rem ih =>
      intro k hk s sc su srb snh snu sWrem
      have hklt : k < w := by omega
      let u₀ : Fin w := ⟨k, hklt⟩
      have hcond : (Cond.lt uReg wReg).Holds s := by simp [Cond.holds_lt, su, sc.hw, hklt]
      have hst_succ : stAt (k + 1) = insertRowNat p (stAt k) (fun j => W u₀ j) := by
        dsimp only [stAt]
        rw [List.take_succ_finRange hklt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨_, hcnt_le1, _⟩ := echelonShape_insertRowNat hprime (hshAt k) (hW_lt u₀)
      have hcnt_le2 : pivotCount (stAt (k + 1)).has ≤ pivotCount (stAt w).has := by
        have hsplit : stAt w = ((List.finRange w).drop (k + 1)).foldl
            (fun st u => insertRowNat p st (fun j => W u j)) (stAt (k + 1)) := by
          dsimp only [stAt]
          rw [List.take_of_length_le (by simp), ← List.foldl_append, List.take_append_drop]
        rw [hsplit]
        exact (echelonShape_foldl_insertRowNat hprime hW_lt _ (hshAt (k + 1))).2
      have hkw_le : (k + 1) * w ≤ w * w := Nat.mul_le_mul_right w hklt
      have hkw_eq : k * w + w = (k + 1) * w := by ring
      refine WP.exists_execWithin (WP.loop_iter hcond ?_)
      unfold insertAllRowsBody
      refine WP.seq ?_
      wram_call (insertRowCode_spec s hprime sc srb (by omega) (by nlinarith) (hshAt k) (hW_lt u₀)
          snh snu (fun j => sWrem u₀ j le_rfl) hfit) framed
        with v₁ m₁ ⟨hz1_nh, hz1_nu, hz1_fr, hz1_Wfr⟩
      wram_exec * [sc.hw, sc.hone, srb, su]
      wram_call (ih (k + 1) (by omega) _ (by struct_frame sc) (by wram_simp)
          (by wram_simp [Nat.add_assoc, hkw_eq])
          (by simpa only [Data.set_mem, Data.havoc_mem] using hst_succ.symm ▸ hz1_nh)
          (by simpa only [Data.set_mem, Data.havoc_mem] using hst_succ.symm ▸ hz1_nu)
          (by simpa only [Data.set_mem, Data.havoc_mem] using insertAllRows_tail_mem hz1_Wfr sWrem))
        with z₂ ⟨hz2_nh, hz2_nu, hz2_fr⟩
      wram_simp at hz2_fr
      refine ⟨?_, hz2_nh, hz2_nu, fun a ha => (hz2_fr a ha).trans (hz1_fr a ha)⟩
      wram_simp
      rw [← hst_succ]
      have hle1 : pivotCount (stAt k).has ≤ pivotCount (stAt (k + 1)).has :=
        hst_succ.symm ▸ hcnt_le1
      have htel_diff :
          (pivotCount (stAt w).has - pivotCount (stAt (k + 1)).has) +
            (pivotCount (stAt (k + 1)).has - pivotCount (stAt k).has) =
          pivotCount (stAt w).has - pivotCount (stAt k).has :=
        Nat.sub_add_sub_cancel hcnt_le2 hle1
      have hmul_tel :
          (pivotCount (stAt w).has - pivotCount (stAt (k + 1)).has) * pivExtraTime p w +
          (pivotCount (stAt (k + 1)).has - pivotCount (stAt k).has) * pivExtraTime p w =
          (pivotCount (stAt w).has - pivotCount (stAt k).has) * pivExtraTime p w := by
        rw [← Nat.add_mul, htel_diff]
      have hstep_mul : (rem + 1) * (rowBaseTime w + 4) =
          rem * (rowBaseTime w + 4) + (rowBaseTime w + 4) := by ring
      omega
  have hdone := hloop w 0 (by omega) x hcore hu0 (by simpa using hrb0) hnh_mem hnu_mem
    (fun u j _ => hW_mem u j)
  have htake_w : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
  simpa only [stAt, List.take_zero, List.foldl_nil, htake_w, insertAllRowsNat] using hdone

private theorem groupBody_spec (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} (hU_lt : ∀ i j, currU i j < p)
    (g : List GroupedCellTerm) (hg_wf : ∀ t ∈ g, t.Valid w p)
    (rest : List ℕ) (pos grem : ℕ)
    (hpos_end : pos + 1 + 3 * g.length + rest.length ≤ workBase)
    (hgrem_fit : grem ≤ workBase)
    (st₀ : EchelonState w) (hsh₀ : EchelonShape p st₀)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hgrem : x.regs groupsRem = grem + 1)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st₀.has)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st₀.mat)
    (hstream : Block.HoldsList pos (encodeGroupTerms g ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω groupBody x y
        (w * (rowBaseTime w + 4) + 5 * w * w + 15 + g.length * (14 * w + 14) +
          (pivotCount (processGroupNat p currU st₀ g).has - pivotCount st₀.has) *
            pivExtraTime p w) ∧
      y.regs cursor = pos + 1 + 3 * g.length ∧ y.regs groupsRem = grem ∧
      VecMem y.mem (workBase + w + w * w) w (processGroupNat p currU st₀ g).has ∧
      MatMem y.mem (workBase + 2 * w + w * w) w (processGroupNat p currU st₀ g).mat ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem := by
  dsimp only [WordFit] at hfit
  have hp0 : 0 < p := hprime.pos
  have hglen_3 := flatMap_triple_length g
  obtain ⟨hmem_glen, hst_g⟩ := Block.holdsList_cons_iff.mp hstream
  refine WP.exists_execWithin ?_
  unfold groupBody
  -- Step 1: zero the temporary `w × w` matrix `W` at `wMatBase`.
  wram_exec * [hcore.hwm, hcore.hw2]
  wram_call (zeroSliceCode_spec (base := workBase + 2 * w + 2 * (w * w)) (len := w * w) _
      (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone]) (by wram_simp) (by wram_simp)
      (by fits)) framed
    with v₁ m₁ ⟨hz1_zero, hz1_fr⟩
  have hz1_glen : m₁ pos = g.length := (hz1_fr pos (by omega)).trans hmem_glen
  -- Step 2: accumulate the sparse terms of this exponent group into `W`.
  wram_exec * [hcore.hone, hcur, hz1_glen]
  have hW0_mem : MatMem m₁ (workBase + 2 * w + 2 * (w * w)) w 0 := fun u j => by
    simpa only [Nat.add_assoc, Matrix.zero_apply] using
      hz1_zero _ (List.mul_add_lt_sq u.isLt j.isLt)
  have hz1_cu : MatMem m₁ (workBase + w) w currU :=
    matMem_frame hcu_mem hz1_fr (Or.inl (by omega))
  have hz1_st : Block.HoldsList (pos + 1)
      ((g.flatMap fun t => [t.row, t.col, t.coeff]) ++ rest) m₁ := by
    refine holdsList_frame hst_g hz1_fr (Or.inl ?_)
    simp only [List.length_append, hglen_3]
    omega
  wram_call (termLoop_spec hp0 hU_lt g hg_wf rest (pos + 1) (by omega) 0 (fun _ _ => hp0) _
      (by struct_frame hcore) (by wram_simp) (by wram_simp)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz1_cu)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hW0_mem)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz1_st) hfit) framed
    with v₂ m₂ ⟨hz2_cur, hz2_W, hz2_fr⟩
  -- Step 3: insert all `w` rows of `W` into `(nextHas, nextU)`.
  wram_exec * [hcore.hzero, hcore.hwm]
  have hW_spec := accumGroupNat_spec hp0 currU g (fun t ht => (hg_wf t ht).toInBounds)
  have hz2_nh : VecMem m₂ (workBase + w + w * w) w st₀.has :=
    vecMem_frame (vecMem_frame hnh_mem hz1_fr (Or.inl (by omega))) hz2_fr (Or.inl (by omega))
  have hz2_nu : MatMem m₂ (workBase + 2 * w + w * w) w st₀.mat :=
    matMem_frame (matMem_frame hnu_mem hz1_fr (Or.inl (by omega))) hz2_fr (Or.inl (by omega))
  wram_call (insertAllRowsLoop_spec hprime hW_spec.1 hsh₀ _ (by struct_frame hcore)
      (by wram_simp) (by wram_simp)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz2_nh)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz2_nu)
      (by simpa only [Data.set_mem, Data.havoc_mem, accumGroupNat] using hz2_W) hfit) framed
    with v₃ m₃ ⟨hz3_nh, hz3_nu, hz3_fr⟩
  wram_exec * [hcore.hone, hgrem]
  refine ⟨?_, by wram_simp [hz2_cur], by wram_simp,
    by simpa only [Data.set_mem, Data.havoc_mem, processGroupNat] using hz3_nh,
    by simpa only [Data.set_mem, Data.havoc_mem, processGroupNat] using hz3_nu, fun a ha => ?_⟩
  · have h5w : 5 * w * w = 5 * (w * w) := by ring
    change _ ≤ w * (rowBaseTime w + 4) + 5 * w * w + 15 + g.length * (14 * w + 14) +
      (pivotCount (processGroupNat p currU st₀ g).has - pivotCount st₀.has) * pivExtraTime p w
    dsimp only [processGroupNat]
    omega
  · wram_simp
    rw [hz3_fr a ha, hz2_fr a (by omega), hz1_fr a (by omega)]

private theorem length_le_length_flatMap_cons {α β : Type*}
    (enc : α → List β) (hne : ∀ a, 1 ≤ (enc a).length) (xs : List α) :
    xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons a _ ih =>
    have ha := hne a
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem groupLoop_spec (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} (hU_lt : ∀ i j, currU i j < p)
    (groups : List (List GroupedCellTerm))
    (hgroups_wf : ∀ g ∈ groups, ∀ t ∈ g, t.Valid w p)
    (rest : List ℕ) (pos : ℕ)
    (hpos_end : pos + (groups.flatMap encodeGroupTerms).length + rest.length ≤ workBase)
    (st₀ : EchelonState w) (hsh₀ : EchelonShape p st₀)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hgrem : x.regs groupsRem = groups.length)
    (hcu_mem : MatMem x.mem (workBase + w) w currU)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st₀.has)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st₀.mat)
    (hstream : Block.HoldsList pos (groups.flatMap encodeGroupTerms ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt zero groupsRem) groupBody) x y
        (groups.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
          (groups.map List.length).sum * (14 * w + 14) +
          (pivotCount (groups.foldl (processGroupNat p currU) st₀).has - pivotCount st₀.has) *
            pivExtraTime p w + 2) ∧
      y.regs cursor = pos + (groups.flatMap encodeGroupTerms).length ∧
      VecMem y.mem (workBase + w + w * w) w (groups.foldl (processGroupNat p currU) st₀).has ∧
      MatMem y.mem (workBase + 2 * w + w * w) w (groups.foldl (processGroupNat p currU) st₀).mat ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem := by
  induction groups generalizing pos st₀ x with
  | nil =>
    have hstop : ¬ (Cond.lt zero groupsRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, hgrem]
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by simp), by simpa using hcur, hnh_mem, hnu_mem,
      fun _ _ => rfl⟩
  | cons g gs ih =>
    have hg_wf := hgroups_wf g List.mem_cons_self
    have hgs_wf : ∀ g' ∈ gs, ∀ t ∈ g', t.Valid w p :=
      fun g' hg' => hgroups_wf g' (List.mem_cons_of_mem g hg')
    have hglen_3 := flatMap_triple_length g
    have hflat_len : ((g :: gs).flatMap encodeGroupTerms).length =
        1 + 3 * g.length + (gs.flatMap encodeGroupTerms).length := by
      simp only [List.flatMap_cons, List.length_append, encodeGroupTerms, List.length_cons, hglen_3]
      omega
    have hlen_gs : gs.length ≤ (gs.flatMap encodeGroupTerms).length :=
      length_le_length_flatMap_cons encodeGroupTerms (fun _ => by simp [encodeGroupTerms]) gs
    have hstream' : Block.HoldsList pos
        (encodeGroupTerms g ++ (gs.flatMap encodeGroupTerms ++ rest)) x.mem := by
      simpa only [List.flatMap_cons, List.append_assoc] using hstream
    refine WP.exists_execWithin (WP.loop_iter (by simp [Cond.holds_lt, hcore.hzero, hgrem]) ?_)
    have hpos_g : pos + 1 + 3 * g.length + (gs.flatMap encodeGroupTerms ++ rest).length ≤
        workBase := by
      rw [List.length_append]
      omega
    wram_call (groupBody_spec hprime hU_lt g hg_wf (gs.flatMap encodeGroupTerms ++ rest)
        pos gs.length hpos_g (by omega) st₀ hsh₀ x hcore
        hcur hgrem hcu_mem hnh_mem hnu_mem hstream' hfit) framed
      with v₁ m₁ ⟨hz1_cur, hz1_grem, hz1_nh, hz1_nu, hz1_fr⟩
    set st₁ := processGroupNat p currU st₀ g
    obtain ⟨hsh_st1, hcnt_st1⟩ := echelonShape_processGroupNat hprime (currU := currU)
      (fun t ht => (hg_wf t ht).toInBounds) hsh₀
    have hcnt_gs := (echelonShape_foldl_processGroupNat hprime (currU := currU)
      (fun g' hg' t ht => (hgs_wf g' hg' t ht).toInBounds) hsh_st1).2
    have hst_gs : Block.HoldsList (pos + 1 + 3 * g.length)
        (gs.flatMap encodeGroupTerms ++ rest) m₁ := by
      have h1 := (Block.holdsList_append_iff.mp hstream').2
      have hglen_eq : (encodeGroupTerms g).length = 1 + 3 * g.length := by
        simp [encodeGroupTerms, hglen_3]
        omega
      rw [hglen_eq] at h1
      refine holdsList_frame (by simpa only [Nat.add_assoc] using h1) hz1_fr (Or.inl ?_)
      rw [List.length_append]
      omega
    have hz1_cu : MatMem m₁ (workBase + w) w currU :=
      matMem_frame hcu_mem hz1_fr (Or.inl (by omega))
    wram_call (ih hgs_wf (pos + 1 + 3 * g.length) (by omega) st₁ hsh_st1 _ (by struct_frame hcore)
        (by wram_simp [hz1_cur]) (by wram_simp [hz1_grem])
        (by simpa only [Data.havoc_mem] using hz1_cu)
        (by simpa only [Data.havoc_mem] using hz1_nh)
        (by simpa only [Data.havoc_mem] using hz1_nu)
        (by simpa only [Data.havoc_mem] using hst_gs))
      with z₂ ⟨hz2_cur, hz2_nh, hz2_nu, hz2_fr⟩
    wram_simp at hz2_fr
    refine ⟨?_, ?_, hz2_nh, hz2_nu, fun a ha => (hz2_fr a ha).trans (hz1_fr a ha)⟩
    · set stF := gs.foldl (processGroupNat p currU) st₁
      have hmul_tel :
          (pivotCount stF.has - pivotCount st₁.has) * pivExtraTime p w +
          (pivotCount st₁.has - pivotCount st₀.has) * pivExtraTime p w =
          (pivotCount stF.has - pivotCount st₀.has) * pivExtraTime p w := by
        rw [← Nat.add_mul, Nat.sub_add_sub_cancel hcnt_gs hcnt_st1]
      have h1 : (gs.length + 1) * (w * (rowBaseTime w + 4) + 5 * w * w + 17) =
          gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
            (w * (rowBaseTime w + 4) + 5 * w * w + 17) := by ring
      have h2 : (g.length + (gs.map List.length).sum) * (14 * w + 14) =
          g.length * (14 * w + 14) + (gs.map List.length).sum * (14 * w + 14) := by ring
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldl_cons]
      dsimp only [stF, st₁] at hmul_tel ⊢
      omega
    · rw [hz2_cur, hflat_len]
      omega

private theorem copySlice_matMem_eq {dst src : ℕ} {mem₃ mem₄ mem₅ : ℕ → ℕ}
    {M : Matrix (Fin w) (Fin w) ℕ}
    (hcopy : ∀ k < w * w, mem₅ (dst + k) = mem₄ (src + k))
    (hfr : ∀ k < w * w, mem₄ (src + k) = mem₃ (src + k))
    (hM : MatMem mem₃ src w M) : MatMem mem₅ dst w M := fun i j => by
  have hlt := List.mul_add_lt_sq i.isLt j.isLt
  rw [Nat.add_assoc, hcopy _ hlt, hfr _ hlt, ← Nat.add_assoc]
  exact hM i j

/-- Instruction bound for one iteration of `layerBody` on grouped layer `gs`. -/
private def layerStepCost (p w : ℕ) (gs : List (List GroupedCellTerm)) : ℕ :=
  gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
    (gs.map List.length).sum * (14 * w + 14) +
    w * pivExtraTime p w + 12 * (w * w) + 12 * w + 29

private theorem layerBody_spec (hprime : p.Prime)
    (gs : List (List GroupedCellTerm))
    (hgs_wf : ∀ g ∈ gs, ∀ t ∈ g, t.Valid w p)
    (rest : List ℕ) (pos lrem : ℕ)
    (hpos_end : pos + 1 + (gs.flatMap encodeGroupTerms).length + rest.length ≤ workBase)
    (hlrem_fit : lrem ≤ workBase)
    (st₀ : EchelonState w) (hsh₀ : EchelonShape p st₀)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hlrem : x.regs layersRem = lrem + 1)
    (hcu_mem : MatMem x.mem (workBase + w) w st₀.mat)
    (hstream : Block.HoldsList pos (encodeGroupedLayerOf gs ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω layerBody x y
        (gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) +
          (gs.map List.length).sum * (14 * w + 14) +
          w * pivExtraTime p w + 12 * (w * w) + 12 * w + 27) ∧
      y.regs cursor = pos + 1 + (gs.flatMap encodeGroupTerms).length ∧
      y.regs layersRem = lrem ∧
      VecMem y.mem workBase w (processLayerNat p st₀ gs).has ∧
      MatMem y.mem (workBase + w) w (processLayerNat p st₀ gs).mat ∧
      FrameOutside workBase (workBase + 2 * w + 3 * (w * w)) x.mem y.mem := by
  dsimp only [WordFit] at hfit
  obtain ⟨hmem_gslen, hst_gs⟩ := Block.holdsList_cons_iff.mp hstream
  refine WP.exists_execWithin ?_
  unfold layerBody
  -- Step 1: zero `nextHas` and `nextU`.
  wram_exec * [hcore.hnh, hcore.hw]
  wram_call (zeroSliceCode_spec (base := workBase + w + w * w) (len := w) _
      (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone]) (by wram_simp) (by wram_simp)
      (by fits)) framed
    with v₁ m₁ ⟨hz1_zero, hz1_fr⟩
  wram_exec * [hcore.hnu, hcore.hw2]
  wram_call (zeroSliceCode_spec (base := workBase + 2 * w + w * w) (len := w * w) _
      (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone]) (by wram_simp) (by wram_simp)
      (by fits)) framed
    with v₂ m₂ ⟨hz2_zero, hz2_fr⟩
  have hz2_gslen : m₂ pos = gs.length :=
    (hz2_fr pos (by omega)).trans ((hz1_fr pos (by omega)).trans hmem_gslen)
  -- Step 2: fold `groupBody` over every active-exponent group in `gs`.
  wram_exec * [hcore.hone, hcur, hz2_gslen]
  have hz2_cu : MatMem m₂ (workBase + w) w st₀.mat :=
    matMem_frame (matMem_frame hcu_mem hz1_fr (Or.inl (by omega))) hz2_fr (Or.inl (by omega))
  have hz2_nh : VecMem m₂ (workBase + w + w * w) w (EchelonState.zero w).has :=
    vecMem_frame (fun c => hz1_zero c.val c.isLt) hz2_fr (Or.inl (by omega))
  have hz2_nu : MatMem m₂ (workBase + 2 * w + w * w) w (EchelonState.zero w).mat := fun i j => by
    simpa only [EchelonState.zero, Nat.add_assoc, Matrix.zero_apply] using
      hz2_zero _ (List.mul_add_lt_sq i.isLt j.isLt)
  have hz2_st : Block.HoldsList (pos + 1) (gs.flatMap encodeGroupTerms ++ rest) m₂ := by
    have hlen_app : (gs.flatMap encodeGroupTerms ++ rest).length =
        (gs.flatMap encodeGroupTerms).length + rest.length := List.length_append
    exact holdsList_frame
      (holdsList_frame hst_gs hz1_fr (Or.inl (by omega)))
      hz2_fr (Or.inl (by omega))
  wram_call (groupLoop_spec hprime hsh₀.mat_lt gs hgs_wf rest (pos + 1) (by omega)
      (EchelonState.zero w) (echelonShape_zero hprime.pos) _ (by struct_frame hcore)
      (by wram_simp) (by wram_simp)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz2_cu)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz2_nh)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz2_nu)
      (by simpa only [Data.set_mem, Data.havoc_mem] using hz2_st) hfit) framed
    with v₃ m₃ ⟨hz3_cur, hz3_nh, hz3_nu, hz3_fr⟩
  -- Step 3: copy `(nextHas, nextU)` back into `(currHas, currU)`.
  wram_exec * [hcore.hch, hcore.hnh, hcore.hw]
  have hmax1 : max (workBase + w) (workBase + w + w * w + w) ≤
      workBase + 2 * w + 3 * (w * w) := max_le (by omega) (by omega)
  wram_call (copySliceCode_spec (dst := workBase) (src := workBase + w + w * w) (len := w)
      _ (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone]) (by wram_simp) (by wram_simp)
      (by wram_simp) (Or.inl (by omega)) (by fits)) framed
    with v₄ m₄ ⟨hz4_copy, hz4_fr⟩
  wram_exec * [hcore.hcu, hcore.hnu, hcore.hw2]
  have hmax2 : max (workBase + w + w * w) (workBase + 2 * w + w * w + w * w) ≤
      workBase + 2 * w + 3 * (w * w) := max_le (by omega) (by omega)
  wram_call (copySliceCode_spec (dst := workBase + w) (src := workBase + 2 * w + w * w)
      (len := w * w) _ (by wram_simp [hcore.hzero]) (by wram_simp [hcore.hone])
      (by wram_simp) (by wram_simp) (by wram_simp) (Or.inl (by omega)) (by fits)) framed
    with v₅ m₅ ⟨hz5_copy, hz5_fr⟩
  wram_exec * [hcore.hone, hlrem]
  refine ⟨?_, by wram_simp [hz3_cur], by wram_simp, ?_, ?_, fun a ha => ?_⟩
  · let hasF := (processLayerNat p st₀ gs).has
    have hpiv_mul : (pivotCount hasF - pivotCount (EchelonState.zero w).has) * pivExtraTime p w ≤
        w * pivExtraTime p w :=
      Nat.mul_le_mul_right (pivExtraTime p w)
        ((Nat.sub_le (pivotCount hasF) _).trans (pivotCount_le hasF))
    dsimp only [processLayerNat, hasF] at hpiv_mul ⊢
    omega
  · intro c
    wram_simp
    rw [hz5_fr (workBase + c.val) (by omega), hz4_copy c.val c.isLt]
    exact hz3_nh c
  · wram_simp
    exact copySlice_matMem_eq (mem₄ := m₄) (fun k hk => hz5_copy k hk)
      (fun k hk => hz4_fr (workBase + 2 * w + w * w + k) (by omega)) hz3_nu
  · wram_simp
    rw [hz5_fr a (by omega), hz4_fr a (by omega), hz3_fr a (by omega),
      hz2_fr a (by omega), hz1_fr a (by omega)]

private theorem layerLoop_spec (hprime : p.Prime)
    (layers : List (List (List GroupedCellTerm)))
    (hlayers_wf : ∀ gs ∈ layers, ∀ g ∈ gs, ∀ t ∈ g, t.Valid w p)
    (rest : List ℕ) (pos : ℕ)
    (hpos_end : pos + (layers.flatMap encodeGroupedLayerOf).length + rest.length ≤ workBase)
    (st₀ : EchelonState w) (hsh₀ : EchelonShape p st₀)
    (x : Data 28) (hcore : CoreRegs p w workBase x)
    (hcur : x.regs cursor = pos) (hlrem : x.regs layersRem = layers.length)
    (hch_mem : VecMem x.mem workBase w st₀.has)
    (hcu_mem : MatMem x.mem (workBase + w) w st₀.mat)
    (hstream : Block.HoldsList pos (layers.flatMap encodeGroupedLayerOf ++ rest) x.mem)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt zero layersRem) layerBody) x y
        ((layers.map (layerStepCost p w)).sum + 2) ∧
      VecMem y.mem workBase w (layers.foldl (processLayerNat p) st₀).has ∧
      MatMem y.mem (workBase + w) w (layers.foldl (processLayerNat p) st₀).mat ∧
      FrameOutside workBase (workBase + 2 * w + 3 * (w * w)) x.mem y.mem := by
  induction layers generalizing pos st₀ x with
  | nil =>
    have hstop : ¬ (Cond.lt zero layersRem).Holds x := by
      simp [Cond.holds_lt, hcore.hzero, hlrem]
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by simp), hch_mem, hcu_mem, fun _ _ => rfl⟩
  | cons gs restL ih =>
    have hgs_wf := hlayers_wf gs List.mem_cons_self
    have hrestL_wf : ∀ gs' ∈ restL, ∀ g ∈ gs', ∀ t ∈ g, t.Valid w p :=
      fun gs' hgs' => hlayers_wf gs' (List.mem_cons_of_mem gs hgs')
    have hflat_len : ((gs :: restL).flatMap encodeGroupedLayerOf).length =
        1 + (gs.flatMap encodeGroupTerms).length +
          (restL.flatMap encodeGroupedLayerOf).length := by
      simp only [List.flatMap_cons, List.length_append, encodeGroupedLayerOf, List.length_cons]
      omega
    have hlen_rl : restL.length ≤ (restL.flatMap encodeGroupedLayerOf).length :=
      length_le_length_flatMap_cons encodeGroupedLayerOf
        (fun _ => by simp [encodeGroupedLayerOf]) restL
    have hstream' : Block.HoldsList pos
        (encodeGroupedLayerOf gs ++ (restL.flatMap encodeGroupedLayerOf ++ rest)) x.mem := by
      simpa only [List.flatMap_cons, List.append_assoc] using hstream
    have hpos_body : pos + 1 + (gs.flatMap encodeGroupTerms).length +
        (restL.flatMap encodeGroupedLayerOf ++ rest).length ≤ workBase := by
      rw [List.length_append]
      omega
    refine WP.exists_execWithin (WP.loop_iter (by simp [Cond.holds_lt, hcore.hzero, hlrem]) ?_)
    wram_call (layerBody_spec hprime gs hgs_wf (restL.flatMap encodeGroupedLayerOf ++ rest)
        pos restL.length hpos_body (by omega) st₀ hsh₀ x hcore
        hcur hlrem hcu_mem hstream' hfit) framed
      with v₁ m₁ ⟨hz1_cur, hz1_lrem, hz1_ch, hz1_cu, hz1_fr⟩
    set st₁ := processLayerNat p st₀ gs
    have hsh_st1 : EchelonShape p st₁ :=
      (echelonShape_foldl_processGroupNat hprime
        (fun g hg t ht => (hgs_wf g hg t ht).toInBounds) (echelonShape_zero hprime.pos)).1
    have hz1_st : Block.HoldsList (pos + 1 + (gs.flatMap encodeGroupTerms).length)
        (restL.flatMap encodeGroupedLayerOf ++ rest) m₁ := by
      have h1 := (Block.holdsList_append_iff.mp hstream').2
      have hlen_enc :
          (encodeGroupedLayerOf gs).length = 1 + (gs.flatMap encodeGroupTerms).length := by
        simp [encodeGroupedLayerOf]
        omega
      rw [hlen_enc] at h1
      refine holdsList_frame (by simpa only [Nat.add_assoc] using h1) hz1_fr (Or.inl ?_)
      rw [List.length_append]
      omega
    wram_call (ih hrestL_wf (pos + 1 + (gs.flatMap encodeGroupTerms).length) (by omega)
        st₁ hsh_st1 _ (by struct_frame hcore) (by wram_simp [hz1_cur]) (by wram_simp [hz1_lrem])
        (by simpa only [Data.havoc_mem] using hz1_ch)
        (by simpa only [Data.havoc_mem] using hz1_cu)
        (by simpa only [Data.havoc_mem] using hz1_st))
      with z₂ ⟨hz2_ch, hz2_cu, hz2_fr⟩
    wram_simp at hz2_fr
    refine ⟨?_, hz2_ch, hz2_cu, fun a ha => (hz2_fr a ha).trans (hz1_fr a ha)⟩
    simp only [List.map_cons, List.sum_cons, layerStepCost]
    omega

end LoopSpecs

/-! ## Setup, final sink scan, time bound, and top-level execution -/

private theorem finalCheckCode_spec {ω p w workBase snk : ℕ} (x : Data 28)
    (hcore : CoreRegs p w workBase x) (hsnk : snk < w) (hmem4 : x.mem 4 = snk)
    {finalU : Matrix (Fin w) (Fin w) ℕ}
    (hcu_mem : MatMem x.mem (workBase + w) w finalU)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω finalCheckCode x y (9 * w + 8) ∧
      y.regs outReg =
        if (List.finRange w).all fun u => decide (finalU u ⟨snk, hsnk⟩ = 0) then 1 else 0 := by
  dsimp only [WordFit] at hfit
  let P (k : ℕ) (s : Data 28) : Prop :=
    s.regs tmpD = workBase + w + k * w ∧ s.mem = x.mem ∧
    s.regs outReg =
      if ((List.finRange w).take k).all fun u => decide (finalU u ⟨snk, hsnk⟩ = 0) then 1 else 0
  refine WP.exists_execWithin ?_
  unfold finalCheckCode
  wram_exec * [hcore.hone, hcore.hzero, hcore.hcu, hmem4]
  refine WP.loop_count (N := w) (T := 7) P (by decide) (by wram_simp [hcore.hw])
    (by
      wram_simp
      exact Nat.zero_le _)
    ⟨by
      wram_simp
      ring,
      rfl, by wram_simp [List.take_zero, List.all_nil]⟩ ?_ ?_
  · intro k hk v m hk_eq ⟨shd, smem, hout⟩
    wram_simp at hk_eq shd smem hout
    let u₀ : Fin w := ⟨k, hk⟩
    have huw_le : (k + 1) * w ≤ w * w := Nat.mul_le_mul_right w hk
    have huw_eq : k * w + w = (k + 1) * w := by ring
    have hlt_snk := List.mul_add_lt_sq hk hsnk
    have hval : m (workBase + w + k * w + snk) = finalU u₀ ⟨snk, hsnk⟩ :=
      smem ▸ hcu_mem u₀ ⟨snk, hsnk⟩
    have htake : (List.finRange w).take (k + 1) = (List.finRange w).take k ++ [u₀] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk])]
      simp [u₀]
    wram_exec * [checkSnkBody, hcore.hzero, hcore.hone, hcore.hw, shd, hk_eq, hval]
    · have hne : finalU u₀ ⟨snk, hsnk⟩ ≠ 0 := by omega
      refine ⟨by wram_simp [hk_eq], ?_, by wram_simp [smem], ?_⟩
      · wram_simp
        ring
      · rw [htake, List.all_append, List.all_cons, List.all_nil]
        wram_simp
        simp [hne]
    · have h0 : finalU u₀ ⟨snk, hsnk⟩ = 0 := by omega
      refine ⟨by wram_simp [hk_eq], ?_, by wram_simp [smem], ?_⟩
      · wram_simp
        ring
      · rw [htake, List.all_append, List.all_cons, List.all_nil]
        wram_simp
        simp [h0, hout]
  · intro v m _ ⟨_, _, hout⟩
    have htake_w : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
    refine ⟨?_, by simpa only [htake_w] using hout⟩
    wram_simp
    omega

private theorem setupCode_spec {ω p w src snk numL : ℕ} (input : List ℕ)
    (hsrc_lt : src < w) (hlen5 : 5 ≤ input.length)
    (hm0 : (Data.init input : Data 28).mem 0 = input.length)
    (hm1 : (Data.init input : Data 28).mem 1 = p)
    (hm2 : (Data.init input : Data 28).mem 2 = w)
    (hm3 : (Data.init input : Data 28).mem 3 = src)
    (hm4 : (Data.init input : Data 28).mem 4 = snk)
    (hm5 : (Data.init input : Data 28).mem 5 = numL)
    (hfit : WordFit ω p w (input.length + 1)) :
    ∃ y, ExecWithin ω setupCode (.init input) y 23 ∧
      CoreRegs p w (input.length + 1) y ∧
      y.regs cursor = 6 ∧ y.regs layersRem = numL ∧
      VecMem y.mem (input.length + 1) w (EchelonState.init w src).has ∧
      MatMem y.mem (input.length + 1 + w) w (EchelonState.init w src).mat ∧
      y.mem 4 = snk ∧
      ∀ a, a < input.length + 1 → y.mem a = (Data.init input : Data 28).mem a := by
  dsimp only [WordFit] at hfit
  have hsrcw_le : (src + 1) * w ≤ w * w := Nat.mul_le_mul_right w hsrc_lt
  have hsrc_mul : src * w + src ≤ w * w := by
    calc src * w + src ≤ src * w + w := Nat.add_le_add_left hsrc_lt.le _
      _ = (src + 1) * w := by ring
      _ ≤ w * w := hsrcw_le
  refine WP.exists_execWithin ?_
  unfold setupCode
  wram_exec * [hm0, hm1, hm2, hm3, hm5]
  refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp,
      by
        wram_simp
        omega,
      by
        wram_simp
        omega⟩,
    by wram_simp, by wram_simp, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [EchelonState.init]
    by_cases hc : c.val = src
    · update_simp
    · update_simp
      simp [Data.init, List.getD_eq_getElem?_getD]
  · intro i j
    simp only [EchelonState.init, Matrix.of_apply]
    by_cases hij : i.val = src ∧ j.val = src
    · update_simp [hij.1, hij.2]
    · update_simp
      have hge : input.length ≤ input.length + 1 + w + i.val * w + j.val - 1 := by omega
      simp [Data.init, List.getD_eq_getElem?_getD, hge]
  · wram_simp [Data.write_mem]
    update_simp using hm4
  · intro a ha
    wram_simp [Data.write_mem]
    update_simp

private theorem layerStepCost_le (inst : ModSparseROABP) (hw : 1 ≤ inst.effWidth)
    {L : List SparseNatCellTerm} (hL : L ∈ inst.layers) :
    layerStepCost inst.modulus inst.effWidth
        (groupedLayerTerms inst.modulus inst.activeStates L) ≤
      (64 * inst.effWidth * inst.effWidth * inst.effWidth * inst.maxActiveExps +
        32 * inst.effWidth * inst.effWidth * inst.maxActiveExps +
        64 * inst.effWidth * inst.effWidth +
        32 * inst.effWidth * (Nat.log 2 inst.modulus + 1) +
        64 * inst.effWidth + 64) +
      32 * L.length * inst.effWidth := by
  set w := inst.effWidth
  set s := inst.maxActiveExps
  set lp := Nat.log 2 inst.modulus + 1
  set gs := groupedLayerTerms inst.modulus inst.activeStates L
  have hgs_len : gs.length ≤ s := by
    have h1 : gs.length = (layerActiveExps L).length := by simp [gs, groupedLayerTerms]
    rw [h1]
    exact foldl_max_ge_of_mem (inst.layers.map fun L => (layerActiveExps L).length) 0 _
      (List.mem_map_of_mem hL)
  have hgs_terms : (gs.map List.length).sum = L.length := sum_group_lengths_eq _ _ _
  unfold layerStepCost
  rw [hgs_terms]
  have h1 : w * (rowBaseTime w + 4) + 5 * w * w + 17 ≤ 64 * w * w * w + 32 * w * w := by
    unfold rowBaseTime
    have hw2 : w ≤ w * w := Nat.le_mul_self w
    have hw3 : w * w ≤ w * w * w := by nlinarith
    nlinarith
  have h2 : gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17) ≤
      64 * w * w * w * s + 32 * w * w * s :=
    calc gs.length * (w * (rowBaseTime w + 4) + 5 * w * w + 17)
        ≤ s * (64 * w * w * w + 32 * w * w) := Nat.mul_le_mul hgs_len h1
      _ = 64 * w * w * w * s + 32 * w * w * s := by ring
  have h3 : L.length * (14 * w + 14) ≤ 32 * L.length * w := by
    have : 14 * w + 14 ≤ 32 * w := by omega
    calc L.length * (14 * w + 14) ≤ L.length * (32 * w) := Nat.mul_le_mul_left _ this
      _ = 32 * L.length * w := by ring
  have h4 : w * pivExtraTime inst.modulus w + 12 * (w * w) + 12 * w + 29 ≤
      64 * w * w + 32 * w * lp + 64 * w + 64 := by
    unfold pivExtraTime
    dsimp only [lp]
    nlinarith
  omega

private theorem sum_layerStepCost_le {α : Type*} (cost len : α → ℕ) (A B : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, cost x ≤ A + B * len x) →
      (xs.map cost).sum ≤ xs.length * A + B * (xs.map len).sum
  | [], _ => by simp
  | x :: xs, hall => by
    have hx := hall x List.mem_cons_self
    have hxs := sum_layerStepCost_le cost len A B xs
      (fun y hy => hall y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmulA : (xs.length + 1) * A = xs.length * A + A := by ring
    have hmulB : B * (len x + (xs.map len).sum) = B * len x + B * (xs.map len).sum := by ring
    omega

private theorem modSparseROABPTime_layerSum_le (inst : ModSparseROABP) (hw : 1 ≤ inst.effWidth) :
    ((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).map
      (layerStepCost inst.modulus inst.effWidth)).sum + 9 * inst.effWidth + 33 ≤
      modSparseROABPTime inst - 1 := by
  set w := inst.effWidth
  set s := inst.maxActiveExps
  set lp := Nat.log 2 inst.modulus + 1
  set A := 64 * w * w * w * s + 32 * w * w * s + 64 * w * w + 32 * w * lp + 64 * w + 64
  have hsum := sum_layerStepCost_le
    (fun L => layerStepCost inst.modulus w (groupedLayerTerms inst.modulus inst.activeStates L))
    List.length A (32 * w) inst.layers fun L hL => by
      have hL_le := layerStepCost_le inst hw hL
      have hmul : 32 * L.length * w = 32 * w * L.length := by ring
      dsimp only [A, w, s, lp] at hmul ⊢
      omega
  have hmap_eq :
      ((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).map
        (layerStepCost inst.modulus w)).sum =
      (inst.layers.map fun L =>
        layerStepCost inst.modulus w (groupedLayerTerms inst.modulus inst.activeStates L)).sum := by
    rw [List.map_map]
    rfl
  rw [hmap_eq]
  have hmul_tot : 32 * w * (inst.layers.map List.length).sum =
      32 * (inst.layers.map List.length).sum * w := by ring
  unfold modSparseROABPTime
  dsimp only [w, s, lp, A, ModSparseROABP.totalTerms] at hsum hmul_tot ⊢
  omega

/-- Initial Word-RAM memory layout invariant for `encodeModSparseROABP inst`. -/
private structure InitStreamSpec (inst : ModSparseROABP) : Prop where
  len_ge_five : 5 ≤ (encodeModSparseROABP inst).length
  stream_len :
    ((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).flatMap
      encodeGroupedLayerOf).length + 5 = (encodeModSparseROABP inst).length
  mem0 : (Data.init (encodeModSparseROABP inst) : Data 28).mem 0 =
    (encodeModSparseROABP inst).length
  mem1 : (Data.init (encodeModSparseROABP inst) : Data 28).mem 1 = inst.modulus
  mem2 : (Data.init (encodeModSparseROABP inst) : Data 28).mem 2 = inst.activeStates.length
  mem3 : (Data.init (encodeModSparseROABP inst) : Data 28).mem 3 =
    inst.activeStates.idxOf inst.src
  mem4 : (Data.init (encodeModSparseROABP inst) : Data 28).mem 4 =
    inst.activeStates.idxOf inst.snk
  mem5 : (Data.init (encodeModSparseROABP inst) : Data 28).mem 5 = inst.layers.length
  holds_stream : ∀ {mem : ℕ → ℕ},
    (∀ a < (encodeModSparseROABP inst).length + 1,
      mem a = (Data.init (encodeModSparseROABP inst) : Data 28).mem a) →
    Block.HoldsList 6
      ((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).flatMap
        encodeGroupedLayerOf ++ []) mem

private theorem encodeModSparseROABP_init_stream (inst : ModSparseROABP) :
    InitStreamSpec inst := by
  have hlayers_enc :
      encodeModSparseROABP inst =
        [inst.modulus, inst.activeStates.length, inst.activeStates.idxOf inst.src,
          inst.activeStates.idxOf inst.snk, inst.layers.length] ++
        (inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).flatMap
          encodeGroupedLayerOf := by
    simp only [encodeModSparseROABP, List.flatMap_map]
    congr 1
    exact List.flatMap_congr fun L _ => encodeGroupedLayer_eq inst.modulus inst.activeStates L
  have hstream_len :
      ((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).flatMap
        encodeGroupedLayerOf).length + 5 = (encodeModSparseROABP inst).length := by
    have h1 := congrArg List.length hlayers_enc
    rw [List.length_append] at h1
    simp only [List.length_cons, List.length_nil] at h1
    omega
  have hinit_mem : ∀ (k : ℕ) (hk : k < (encodeModSparseROABP inst).length),
      (Data.init (encodeModSparseROABP inst) : Data 28).mem (1 + k) =
        (encodeModSparseROABP inst)[k]'hk := fun k hk => by
    simp [Data.init, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  refine ⟨by omega, hstream_len, by simp [Data.init],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    by simp [Data.init, hlayers_enc],
    fun hmem i => ?_⟩
  have hi : i.val <
      ((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).flatMap
        encodeGroupedLayerOf).length := by
    simpa [List.append_nil] using i.isLt
  dsimp only [Block.read]
  change _ =
    ((inst.layers.map (groupedLayerTerms inst.modulus inst.activeStates)).flatMap
      encodeGroupedLayerOf ++ [])[i.val]
  rw [hmem (6 + i.val) (by omega)]
  have hget := hinit_mem (5 + i.val) (by omega)
  have haddr : 1 + (5 + i.val) = 6 + i.val := by omega
  rw [haddr] at hget
  rw [hget]
  simp only [hlayers_enc, List.append_nil]
  rw [List.getElem_append_right (by simp)]
  simp

/-- Certified execution of `sparseRazShpilkaCode` from `Data.init (encodeModSparseROABP inst)`
matching `echelonDecide inst`. -/
theorem exec_sparseRazShpilkaCode (inst : ModSparseROABP) (ω : ℕ)
    (hprime : inst.modulus.Prime) (hfit : FitsModROABPWidth inst ω) :
    ∃ y, ExecWithin ω sparseRazShpilkaCode (.init (encodeModSparseROABP inst)) y
        (modSparseROABPTime inst - 1) ∧
      y.regs outReg = if echelonDecide inst then 1 else 0 := by
  let states := inst.activeStates
  let w := states.length
  let src' := states.idxOf inst.src
  let snk' := states.idxOf inst.snk
  let input := encodeModSparseROABP inst
  let workBase := input.length + 1
  have hsrc_lt : src' < w := activeStates_src_lt inst
  have hsnk_lt : snk' < w := activeStates_snk_lt inst
  have hw_pos : 1 ≤ w := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hsrc_lt)
  have hwf_fit : WordFit ω inst.modulus w workBase := by
    have heq :
        inst.modulus * inst.modulus + 4 * inst.modulus + workBase + 2 * w + 3 * (w * w) + 31 =
        inst.modulus * inst.modulus + 4 * inst.modulus + 3 * inst.effWidth * inst.effWidth +
          2 * inst.effWidth + (encodeModSparseROABP inst).length + 32 := by
      dsimp only [workBase, w, input, ModSparseROABP.effWidth]
      ring
    dsimp only [WordFit]
    rw [heq]
    exact hfit
  have hinit := encodeModSparseROABP_init_stream inst
  let groupsList := inst.layers.map (groupedLayerTerms inst.modulus states)
  have hgroupsList_wf : ∀ gs ∈ groupsList, ∀ g ∈ gs, ∀ t ∈ g, t.Valid w inst.modulus := by
    intro gs hgs g hg t ht
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hgs
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    have htL : t₀ ∈ L := (List.mem_filter.mp ht₀).left
    exact ⟨⟨List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst t₀.row).mpr
        (Or.inr (Or.inr ⟨L, hL, t₀, htL, Or.inl rfl⟩))),
      List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst t₀.col).mpr
        (Or.inr (Or.inr ⟨L, hL, t₀, htL, Or.inr rfl⟩)))⟩,
      Nat.mod_lt _ hprime.pos⟩
  -- Compose setup, the layer loop, and the final sink-column check.
  change ∃ y, ExecWithin ω sparseRazShpilkaCode (.init input) y (modSparseROABPTime inst - 1) ∧
    y.regs outReg = if echelonDecide inst then 1 else 0
  refine WP.exists_execWithin ?_
  unfold sparseRazShpilkaCode
  refine WP.seq ?_
  wram_call (setupCode_spec input hsrc_lt hinit.len_ge_five hinit.mem0 hinit.mem1 hinit.mem2
      hinit.mem3 hinit.mem4 hinit.mem5 hwf_fit)
    with z₀ ⟨hz0_core, hz0_cur, hz0_lrem, hz0_ch, hz0_cu, hz0_m4, hz0_in⟩
  refine WP.seq ?_
  wram_call (layerLoop_spec hprime groupsList hgroupsList_wf [] 6
      (by
        have hlen := hinit.stream_len
        dsimp only [workBase, input, groupsList, states] at hlen ⊢
        simp only [List.length_nil, add_zero]
        omega)
      (EchelonState.init w src') (echelonShape_init hprime.one_lt src') z₀ hz0_core hz0_cur
      (by simpa [groupsList] using hz0_lrem) hz0_ch hz0_cu (hinit.holds_stream hz0_in) hwf_fit)
      framed
    with v₁ m₁ ⟨_, hz1_cu, hz1_fr⟩
  have hz1_m4 : m₁ 4 = snk' := by
    refine (hz1_fr 4 ?_).trans hz0_m4
    have hge5 := hinit.len_ge_five
    dsimp only [workBase, input] at hge5 ⊢
    omega
  wram_call (finalCheckCode_spec _ (by struct_frame hz0_core) hsnk_lt (by wram_simp [hz1_m4])
      (by simpa only [Data.havoc_mem] using hz1_cu) hwf_fit)
    with z₂ hz2_out
  refine ⟨?_, ?_⟩
  · have hbd := modSparseROABPTime_layerSum_le inst hw_pos
    dsimp only [ModSparseROABP.effWidth] at hbd
    dsimp only [w, groupsList, states] at hbd ⊢
    omega
  · rw [hz2_out]
    dsimp only [echelonDecide]
    change (if ((List.finRange w).all fun u =>
        decide ((groupsList.foldl (processLayerNat inst.modulus) (EchelonState.init w src')).mat
          u ⟨snk', hsnk_lt⟩ = 0)) then 1 else 0) =
      if ((List.finRange w).all fun u =>
        if hsnk : snk' < w then
          decide ((groupsList.foldl (processLayerNat inst.modulus) (EchelonState.init w src')).mat
            u ⟨snk', hsnk⟩ = 0)
        else true) then 1 else 0
    simp only [hsnk_lt, ↓reduceDIte]

end Cslib.Algorithms.WordRAM.ROABP.Internal
