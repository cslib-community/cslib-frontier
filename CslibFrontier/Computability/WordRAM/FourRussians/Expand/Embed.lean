/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Resizable.Basic

/-!
# Register/memory embeddings, address relocation, and scratch clearing

Provides computable register and memory embeddings (`Cslib.WordRAM.FourRussians.embedData`,
`Cslib.WordRAM.FourRussians.shiftAddr`, `Cslib.WordRAM.FourRussians.memInsert`), together with
trailing range and scratch register zeroing (`Cslib.WordRAM.FourRussians.clearRangeCode`,
`Cslib.WordRAM.FourRussians.clearScratchCode`) and their bounded/demonic execution specifications.

## Main definitions

* `Cslib.WordRAM.FourRussians.embedData`, `Cslib.WordRAM.FourRussians.shiftAddr`,
  `Cslib.WordRAM.FourRussians.memInsert`: register extension, address-gap relocation, and disjoint
  table insertion.
* `Cslib.WordRAM.FourRussians.clearRangeCode`, `Cslib.WordRAM.FourRussians.clearScratchCode`:
  zeroing consecutive registers or trailing scratch registers.

## Main results

* `Cslib.WordRAM.FourRussians.memInsert_clear_top`,
  `Cslib.WordRAM.FourRussians.demonicGrow_memInsert`: table insertion and demonic-growth lifting.
* `Cslib.WordRAM.FourRussians.clearRangeCode_execBounded`,
  `Cslib.WordRAM.FourRussians.clearScratchCode_execWithin`: scratch-clearing specifications.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM
open Cslib.WordRAM.Resizable

/-- Embed `Data r` into `Data (r + s)` with appended `extra` registers and identical memory. -/
@[expose] def embedData {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) : Data (r + s) :=
  ⟨Fin.append x.regs extra, x.mem⟩

@[simp] theorem embedData_regs_castAdd {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) (i : Fin r) :
    (embedData extra x).regs (Fin.castAdd s i) = x.regs i := by simp [embedData]

@[simp] theorem embedData_regs_natAdd {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) (j : Fin s) :
    (embedData extra x).regs (Fin.natAdd r j) = extra j := by simp [embedData]

@[simp] theorem comap_embedData {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) :
    (embedData extra x).comap (Fin.castAdd s) = x := by ext i <;> simp [Data.comap, embedData]

theorem embedData_injective {r s : ℕ} (extra : Fin s → ℕ) :
    Function.Injective (embedData (r := r) extra) := fun ⟨_, _⟩ ⟨_, _⟩ h =>
  Data.ext (funext fun i => by simpa using congrArg (fun d => d.regs (Fin.castAdd s i)) h)
    (by simpa [embedData] using congrArg Data.mem h)

private theorem embedRegs_update_left {r s : ℕ} (extra : Fin s → ℕ) (regs : Fin r → ℕ)
    (i : Fin r) (v : ℕ) : Function.update (Fin.append regs extra) (Fin.castAdd s i) v =
      Fin.append (Function.update regs i v) extra := by
  ext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · by_cases hia : a = i
    · exact hia ▸ by simp
    · simp [Function.update_of_ne ((Fin.castAdd_injective r s).ne hia), Function.update_of_ne hia]
  · rw [Function.update_of_ne]
    · simp
    · exact (Fin.ne_of_lt (show Fin.castAdd s i < Fin.natAdd r b from
        Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r b.val))).symm

@[simp] theorem embedData_set {r s : ℕ} (extra : Fin s → ℕ) (x : Data r) (i : Fin r) (v : ℕ) :
    embedData extra (x.set i v) = (embedData extra x).set (Fin.castAdd s i) v := by
  simp [embedData, Data.set, embedRegs_update_left]

theorem embedData_bounded {r s w : ℕ} {extra : Fin s → ℕ} {x : Data r}
    (he : ∀ j, Fits w (extra j)) (hx : x.Bounded w) : (embedData extra x).Bounded w :=
  ⟨Fin.addCases (fun i => by simpa [embedData] using hx.1 i)
    (fun j => by simpa [embedData] using he j), hx.2⟩

/-- Reconstruct `d` as `embedData aux (d.comap _)` when its auxiliary register tail equals
`aux`. -/
theorem embedData_eq_of {r nAux : ℕ} (aux : Fin nAux → ℕ) {d : Data (r + nAux)}
    (h : ∀ j, d.regs (Fin.natAdd r j) = aux j) :
    d = embedData aux (d.comap (Fin.castAdd nAux)) :=
  Data.ext (funext fun reg => Fin.addCases
    (fun _ => by simp only [embedData, Fin.append_left, Data.comap, Function.comp_apply])
    (fun j => by simp only [embedData, Fin.append_right, h j]) reg) rfl

/-- Open a gap `[base, base + len)` in addresses while keeping `[0, base)` unchanged. -/
@[expose] def shiftAddr (base len a : ℕ) : ℕ :=
  if a < base then a else a + len

theorem shiftAddr_lt {base len a : ℕ} (h : a < base) :
    shiftAddr base len a = a := by simp [shiftAddr, h]

theorem shiftAddr_ge {base len a : ℕ} (h : base ≤ a) :
    shiftAddr base len a = a + len := by simp [shiftAddr, show ¬a < base by omega]

theorem shiftAddr_injective (base len : ℕ) : Function.Injective (shiftAddr base len) := by
  intro a b h
  unfold shiftAddr at h
  split_ifs at h <;> omega

/-- Insert read-only `tabMem` into `[base, base + len)`, shifting virtual addresses `a ≥ base`. -/
@[expose] def memInsert (base len : ℕ) (tabMem mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a < base then mem a else if a < base + len then tabMem a else mem (a - len)

theorem memInsert_shiftAddr (base len : ℕ) (tabMem mem : ℕ → ℕ) (a : ℕ) :
    memInsert base len tabMem mem (shiftAddr base len a) = mem a := by
  unfold memInsert shiftAddr
  split_ifs <;> first | rfl | (congr 1; omega)

theorem memInsert_tab {base len a : ℕ} (tabMem mem : ℕ → ℕ) (hlo : base ≤ a)
    (hhi : a < base + len) : memInsert base len tabMem mem a = tabMem a := by
  unfold memInsert
  split_ifs <;> first | rfl | omega

theorem memInsert_injective (base len : ℕ) (tabMem : ℕ → ℕ) :
    Function.Injective (memInsert base len tabMem) := fun _ _ h =>
  funext fun a => by simpa only [memInsert_shiftAddr] using congrFun h (shiftAddr base len a)

theorem memInsert_update_shiftAddr (base len : ℕ) (tabMem mem : ℕ → ℕ) (a v : ℕ) :
    Function.update (memInsert base len tabMem mem) (shiftAddr base len a) v =
      memInsert base len tabMem (Function.update mem a v) := by
  ext b
  by_cases hba : b = shiftAddr base len a
  · subst hba
    rw [Function.update_self, memInsert_shiftAddr, Function.update_self]
  · rw [Function.update_of_ne hba]
    unfold memInsert
    by_cases hb1 : b < base
    · have hne : b ≠ a := fun h => hba (by rw [h, shiftAddr_lt (h ▸ hb1)])
      simp [hb1, Function.update_of_ne hne]
    · by_cases hb2 : b < base + len
      · simp [hb1, hb2]
      · have hne : b - len ≠ a :=
          fun h => hba (by rw [shiftAddr_ge (by omega), ← h, Nat.sub_add_cancel (by omega)])
        simp [hb1, hb2, Function.update_of_ne hne]

theorem memInsert_clear_top {base len fr : ℕ} (tabMem mem : ℕ → ℕ) (hfr : base < fr) :
    clear (memInsert base len tabMem mem) (shiftAddr base len fr - 1) 1 =
      memInsert base len tabMem (clear mem (fr - 1) 1) := by
  ext a
  rw [shiftAddr_ge hfr.le]
  simp only [clear, memInsert]
  split_ifs <;> first | rfl | omega

theorem demonicGrow_memInsert {w base len fr : ℕ} {tabMem mem mem'' : ℕ → ℕ} (hbase : base ≤ fr)
    (h : DemonicGrow w (shiftAddr base len fr) 1 (memInsert base len tabMem mem) mem'') :
    ∃ mem', DemonicGrow w fr 1 mem mem' ∧ memInsert base len tabMem mem' = mem'' := by
  rw [shiftAddr_ge hbase] at h
  let mem' : ℕ → ℕ := fun a => if a < fr then mem a else if a = fr then mem'' (fr + len) else 0
  refine ⟨mem', ⟨fun a ha => by simp [mem', ha], fun a hlo hhi => ?_, fun a ha => ?_⟩, ?_⟩
  · have haf : a = fr := by omega
    rw [haf]
    simpa [mem', haf] using h.2.1 (fr + len) le_rfl (by omega)
  · simp [mem', show ¬a < fr by omega, show a ≠ fr by omega]
  · ext a
    by_cases ha1 : a < base
    · simpa [memInsert, ha1, mem', show a < fr by omega] using (h.1 a (by omega)).symm
    · by_cases ha2 : a < base + len
      · simpa [memInsert, ha1, ha2] using (h.1 a (by omega)).symm
      · by_cases ha3 : a < fr + len
        · simpa [memInsert, ha1, ha2, mem', show a - len < fr by omega] using (h.1 a ha3).symm
        · by_cases ha4 : a = fr + len
          · subst ha4
            simp [memInsert, ha1, ha2, mem']
          · simp [memInsert, ha1, ha2, mem', show ¬a - len < fr by omega,
              show a - len ≠ fr by omega, h.2.2 a (by omega)]

/-- Zero `k` consecutive registers starting at `base`. -/
def clearRangeCode {B : Basis} {N : ℕ} (base : ℕ) : (k : ℕ) → base + k ≤ N → Code B N
  | 0, _ => .skip
  | k + 1, hk => .seq (clearRangeCode base k (by omega)) (.op (.const ⟨base + k, hk⟩ 0))

/-- Zero `nScr` trailing scratch registers `r + nEnv .. r + nEnv + nScr - 1` in `nScr` steps. -/
def clearScratchCode {B : Basis} (r nEnv : ℕ) (nScr : ℕ) : Code B (r + (nEnv + nScr)) :=
  clearRangeCode (r + nEnv) nScr (by omega)

theorem clearRangeCode_not_readsWidth {B : Basis} {N : ℕ} (base k : ℕ) (hk : base + k ≤ N) :
    ¬(clearRangeCode (B := B) base k hk).ReadsWidth := by
  induction k with
  | zero => exact id
  | succ _ ih => exact fun h => h.elim (ih _) id

theorem clearScratchCode_not_readsWidth {B : Basis} (r nEnv nScr : ℕ) :
    ¬(clearScratchCode (B := B) r nEnv nScr).ReadsWidth :=
  clearRangeCode_not_readsWidth (r + nEnv) nScr (by omega)

theorem clearRangeCode_isRegOnly {B : Basis} {N : ℕ} (base k : ℕ) (hk : base + k ≤ N) :
    IsRegOnlyCode (clearRangeCode (B := B) base k hk) := by
  induction k with
  | zero => exact trivial
  | succ _ ih => exact ⟨ih _, trivial⟩

theorem clearScratchCode_isRegOnly {B : Basis} (r nEnv nScr : ℕ) :
    IsRegOnlyCode (clearScratchCode (B := B) r nEnv nScr) :=
  clearRangeCode_isRegOnly (r + nEnv) nScr (by omega)

theorem clearRangeCode_execBounded {B : Basis} {N w L : ℕ} (base k : ℕ) (hk : base + k ≤ N)
    (d : Data N) : ∃ y, ExecBounded w L (clearRangeCode (B := B) base k hk) d y k ∧ y.mem = d.mem ∧
      (∀ i : Fin N, i.val < base ∨ base + k ≤ i.val → y.regs i = d.regs i) ∧
      (∀ j : Fin N, base ≤ j.val → j.val < base + k → y.regs j = 0) := by
  induction k with
  | zero => exact ⟨d, ExecBoundedExact.skip.within, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁, hm₁, hpres, hzero⟩ := ih (by omega)
    let regK : Fin N := ⟨base + k, hk⟩
    refine ⟨y₁.set regK 0, hy₁.seq (.const (fits_zero w)), hm₁, fun i hi => ?_, fun j hlo hhi => ?_⟩
    · have hne : i ≠ regK := fun h => by
        simp only [Fin.ext_iff, regK] at h
        omega
      rw [Data.set_regs, Function.update_of_ne hne]
      exact hpres i (by omega)
    · by_cases hjk : j = regK
      · exact hjk ▸ by simp [Data.set]
      · rw [Data.set_regs, Function.update_of_ne hjk]
        exact hzero j hlo (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hhi) fun h => hjk (Fin.ext h))

theorem clearScratchCode_execWithin {B : Basis} {r nEnv nScr w : ℕ}
    (x : Data r) (env : Fin nEnv → ℕ) (scr : Fin nScr → ℕ) :
    ExecWithin w (clearScratchCode (B := B) r nEnv nScr)
      (embedData (Fin.append env scr) x)
      (embedData (Fin.append env (fun _ => 0)) x) nScr := by
  obtain ⟨y, hy, hm, hpres, hzero⟩ :=
    clearRangeCode_execBounded (B := B) (w := w) (L := 0) (r + nEnv) nScr (by omega)
      (embedData (Fin.append env scr) x)
  have heq : y = embedData (Fin.append env (fun _ => 0)) x := by
    refine Data.ext (funext fun i => ?_) hm
    refine Fin.addCases (fun a => ?_) (Fin.addCases (fun u => ?_) (fun v => ?_)) i
    · simpa [embedData] using hpres (Fin.castAdd (nEnv + nScr) a)
        (Or.inl (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right r nEnv)))
    · simpa [embedData, Fin.append_left] using hpres (Fin.natAdd r (Fin.castAdd nScr u))
        (Or.inl (by simp))
    · have hhi : (Fin.natAdd r (Fin.natAdd nEnv v)).val < r + nEnv + nScr := by
        simp only [Fin.val_natAdd]
        omega
      simpa [embedData, Fin.append_right] using hzero _ (by simp) hhi
  exact heq ▸ hy.toExecWithin

end Cslib.WordRAM.FourRussians
