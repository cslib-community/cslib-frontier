/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontierTests.WordRAMBitVecPilot.SymbolicExec
import CslibFrontier.DataStructure.FenwickTree.WordRAM

/-!
# Pilot 2: Fenwick Tree (`FenwickTree/WordRAM.lean`) under Syntactic `BitVec w`

Ports the core representation invariant (`Rep`), memory view (`treeOfMem`,
`tree_treeOfMem_update_add`), downward prefix-query loop (`queryBody`, `queryLoop`,
`queryLoop_spec`), and upward point-update loop (`updateBody`, `updateLoop`, `updateLoop_spec`)
from `CslibFrontier/DataStructure/FenwickTree/WordRAM.lean`, proving the **exact same theorems**
against `Cslib.DataStructure.FenwickTree.Valid`, `downChain`, `upChain`, and `addLoop`.

## What this pilot measures (Mixed Bitwise + Memory Indexing + `ℕ` Spec)

* **Wins:** `Rep.bounded : x.Bounded w` disappears; `queryBody_exec` drops 2 of 4 `Fits` checks
  (`sub`, `and`) and `updateBody_exec` drops 4 of 7 `Fits` checks (`sub`, `and`, `sub`, `sub`).
  With the 13-lemma `OfNatBridge` in `bv_wram_simps`, `queryBody_exec` takes 5 proof lines (4 in
  native-`BitVec` Style B `queryBody_exec_bv`), `updateBody_exec` takes 8 proof lines (down from 56
  before `OfNatBridge`, vs 14 + helpers in the original), and the total across all four theorems
  drops from 193 lines to 165 lines.
* **Friction:** `treeOfMem` and `tree_treeOfMem_update_add` bridge `BitVec w`-addressed memory to
  `FenwickTree ℕ`, adding explicit non-aliasing (`base + n ≤ 2 ^ w`) and no-wrap
  (`(mem addr).toNat + v < 2 ^ w`) hypotheses to `tree_treeOfMem_update_add`.
-/

namespace CslibFrontierTests.WordRAMBitVecPilot.Pilot2_FenwickTree

open Cslib.DataStructure Cslib.DataStructure.FenwickTree

/-! ## Address non-aliasing helper (`BitVec w`) -/

private theorem ofNat_ne_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hne : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro h
  have := congrArg BitVec.toNat h
  rw [bv_toNat_ofNat_of_lt ha, bv_toNat_ofNat_of_lt hb] at this
  exact hne this

/-! ## Memory view as `FenwickTree ℕ` -/

/-- Extract `[base, base + n)` of `BitVec w`-addressed memory as a `FenwickTree ℕ`. -/
def treeOfMem {w : ℕ} (base n : ℕ) (mem : BitVec w → BitVec w) : FenwickTree ℕ :=
  ⟨Array.ofFn fun i : Fin n => (mem (BitVec.ofNat w (base + i.val))).toNat⟩

@[simp] theorem size_treeOfMem {w : ℕ} (base n : ℕ) (mem : BitVec w → BitVec w) :
    (treeOfMem base n mem).size = n := by
  simp only [FenwickTree.size, treeOfMem, Array.size_ofFn]

@[simp] theorem size_tree_treeOfMem {w : ℕ} (base n : ℕ) (mem : BitVec w → BitVec w) :
    (treeOfMem base n mem).tree.size = n := by
  simp only [treeOfMem, Array.size_ofFn]

@[simp] theorem getElem_treeOfMem {w : ℕ} (base n : ℕ) (mem : BitVec w → BitVec w) (i : ℕ)
    (hi : i < (treeOfMem base n mem).tree.size) :
    (treeOfMem base n mem).tree[i] = (mem (BitVec.ofNat w (base + i))).toNat := by
  simp only [treeOfMem, Array.getElem_ofFn]

/-- FRICTION POINT: unlike the `ℕ` version (which held unconditionally), here updating
`BitVec w`-addressed memory matches `Array.modify (· + v)` only under explicit non-aliasing
(`base + n ≤ 2 ^ w`) and no-wrap (`(mem addr).toNat + v < 2 ^ w`) premises. -/
theorem tree_treeOfMem_update_add {w base n idx v : ℕ} {mem : BitVec w → BitVec w}
    (hidx : idx < n) (haddr : base + n ≤ 2 ^ w)
    (hsum : (mem (BitVec.ofNat w (base + idx))).toNat + v < 2 ^ w) :
    (treeOfMem base n
        (Function.update mem (BitVec.ofNat w (base + idx))
          (mem (BitVec.ofNat w (base + idx)) + BitVec.ofNat w v))).tree =
      (treeOfMem base n mem).tree.modify idx (· + v) := by
  refine Array.ext (by simp) fun i hi₁ hi₂ => ?_
  simp only [size_tree_treeOfMem] at hi₁
  simp only [getElem_treeOfMem, Array.getElem_modify]
  by_cases heq : idx = i
  · subst heq
    have hv : v < 2 ^ w := by omega
    simp only [↓reduceIte, Function.update_self, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hsum]
  · have hne : BitVec.ofNat w (base + i) ≠ BitVec.ofNat w (base + idx) :=
      ofNat_ne_of_lt (by omega) (by omega) (by omega)
    simp only [heq, ↓reduceIte, Function.update_of_ne hne]

/-! ## Registers and `Rep` (NO `bounded : x.Bounded w` field!) -/

abbrev rFrontier : Fin 12 := 0
abbrev rBase : Fin 12 := 1
abbrev rLen : Fin 12 := 2
abbrev rTag : Fin 12 := 3
abbrev rPos : Fin 12 := 4
abbrev rDelta : Fin 12 := 5
abbrev rAns : Fin 12 := 6
abbrev rIdx : Fin 12 := 7
abbrev rZero : Fin 12 := 8
abbrev rOne : Fin 12 := 9
abbrev rTmp1 : Fin 12 := 10
abbrev rTmp2 : Fin 12 := 11

/-- Representation invariant: notice `bounded : x.Bounded w` is **gone**! -/
structure Rep (b n w : ℕ) (s : List ℕ) (x : Data w 12) : Prop where
  base_eq : x.regs rBase = BitVec.ofNat w b
  size_eq : x.regs rLen = BitVec.ofNat w n
  sum_fits : s.sum < 2 ^ w
  valid_tree : Valid (treeOfMem b n x.mem) s

/-! ## Downward prefix-query loop (`queryLoop`) -/

def queryBody : Code standardSignature 12 :=
  .seq (.op (.bin .sub rTmp1 rIdx rOne))
    (.seq (.op (.bin .add rTmp2 rBase rTmp1))
      (.seq (.op (.load rTmp2 rTmp2))
        (.seq (.op (.bin .add rAns rAns rTmp2))
          (.op (.bin .and rIdx rIdx rTmp1)))))

def queryLoop : Code standardSignature 12 :=
  .loop (.lt rZero rIdx) queryBody

/-- Compare with `FenwickTree/WordRAM.lean` `queryBody_exec`:
* `hf_sub : Fits w (m - 1)` — **GONE**
* `hand_le : m &&& (m - 1) ≤ m` and `hf_and : Fits w (m &&& (m - 1))` — **GONE**
* Only the 2 real addition-overflow bounds + `1 ≤ m` remain. -/
theorem queryBody_exec {w b n m a : ℕ} {x : Data w 12}
    (ho : x.regs rOne = BitVec.ofNat w 1) (hb : x.regs rBase = BitVec.ofNat w b)
    (hm_reg : x.regs rIdx = BitVec.ofNat w m) (ha_reg : x.regs rAns = BitVec.ofNat w a)
    (hm_pos : 0 < m) (hm_le : m ≤ n)
    (hfit_addr : b + n < 2 ^ w)
    (hfit_sum : a + (x.mem (BitVec.ofNat w (b + (m - 1)))).toNat < 2 ^ w) :
    ∃ x₁, ExecWithin .exact w queryBody x x₁ 5 ∧
      x₁.regs rZero = x.regs rZero ∧
      x₁.regs rOne = BitVec.ofNat w 1 ∧
      x₁.regs rBase = BitVec.ofNat w b ∧
      x₁.regs rLen = x.regs rLen ∧
      x₁.regs rFrontier = x.regs rFrontier ∧
      x₁.regs rIdx = BitVec.ofNat w (m - lowbit m) ∧
      x₁.regs rAns = BitVec.ofNat w (a + (x.mem (BitVec.ofNat w (b + (m - 1)))).toNat) ∧
      x₁.mem = x.mem := by
  unfold queryBody
  bv_wram_exec [ho, hb, hm_reg, ha_reg, hfit_sum]
  exact ⟨by bv_wram_simp, by bv_wram_simp [ho], by bv_wram_simp [hb], by bv_wram_simp,
    by bv_wram_simp, by bv_wram_simp [and_pred_eq_sub_lowbit], by bv_wram_simp, by bv_wram_simp⟩

/-- Style B comparison: native `BitVec w`-typed step specification (zero `BitVec.ofNat`
conversions in the body; the `toNat` bridge happens once at the loop-invariant boundary). -/
theorem queryBody_exec_bv {w : ℕ} {b m a : BitVec w} {x : Data w 12}
    (ho : x.regs rOne = 1) (hb : x.regs rBase = b)
    (hm_reg : x.regs rIdx = m) (ha_reg : x.regs rAns = a)
    (hw1 : 1 < 2 ^ w) (hm_pos : 0 < m.toNat)
    (hfit_addr : b.toNat + (m - 1).toNat < 2 ^ w)
    (hfit_sum : a.toNat + (x.mem (b + (m - 1))).toNat < 2 ^ w) :
    ∃ x₁, ExecWithin .exact w queryBody x x₁ 5 ∧
      x₁.regs rIdx = m &&& (m - 1) ∧
      x₁.regs rAns = a + x.mem (b + (m - 1)) ∧
      x₁.mem = x.mem := by
  unfold queryBody
  bv_wram_exec [ho, hb, hm_reg, ha_reg, hfit_addr, hfit_sum]
  exact ⟨by bv_wram_simp, by bv_wram_simp, by bv_wram_simp⟩

/-- Full port of `FenwickTree.WordRAM.queryLoop_spec` against the real `FenwickTree.Valid`. -/
theorem queryLoop_spec {w b n m a : ℕ} {s : List ℕ} {x : Data w 12}
    (hvt : Valid (treeOfMem b n x.mem) s)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = BitVec.ofNat w 1)
    (hb : x.regs rBase = BitVec.ofNat w b)
    (hm_reg : x.regs rIdx = BitVec.ofNat w m) (ha_reg : x.regs rAns = BitVec.ofNat w a)
    (hm_le : m ≤ n)
    (hfit_addr : b + n < 2 ^ w)
    (hfit_sum : a + (s.take m).sum < 2 ^ w) :
    ∃ y, ExecWithin .exact w queryLoop x y (7 * (downChain m).length + 2) ∧
      y.regs rAns = BitVec.ofNat w (a + (s.take m).sum) ∧
      y.regs rBase = BitVec.ofNat w b ∧
      y.regs rLen = x.regs rLen ∧
      y.regs rFrontier = x.regs rFrontier ∧
      y.mem = x.mem := by
  fun_induction downChain m generalizing x a with
  | case1 m hm_pos ih =>
    have hm_sz : m ≤ (treeOfMem b n x.mem).tree.size := by
      simpa only [size_tree_treeOfMem] using hm_le
    have hcell : (x.mem (BitVec.ofNat w (b + (m - 1)))).toNat =
        ((s.take m).drop (m - lowbit m)).sum := by
      simpa only [getElem_treeOfMem] using hvt.2 m hm_pos hm_sz
    have hlt : m - lowbit m < m := Nat.sub_lt hm_pos (lowbit_pos hm_pos)
    have hsplit : (s.take m).sum =
        (s.take (m - lowbit m)).sum + ((s.take m).drop (m - lowbit m)).sum := by
      conv_lhs =>
        rw [← List.take_append_drop (m - lowbit m) (s.take m),
          List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt), List.sum_append]
    have hfit_step : a + (x.mem (BitVec.ofNat w (b + (m - 1)))).toNat < 2 ^ w := by
      rw [hcell]; omega
    obtain ⟨x₁, hbody, hz₁, ho₁, hb₁, hsz₁, hfr₁, hm₁, ha₁, hmem₁⟩ :=
      queryBody_exec ho hb hm_reg ha_reg hm_pos hm_le hfit_addr hfit_step
    have hvt₁ : Valid (treeOfMem b n x₁.mem) s := hmem₁ ▸ hvt
    have hfit_next :
        (a + (x.mem (BitVec.ofNat w (b + (m - 1)))).toNat) +
          (s.take (m - lowbit m)).sum < 2 ^ w := by
      rw [hcell]; omega
    obtain ⟨y, hy, hy_ans, hy_b, hy_sz, hy_fr, hy_mem⟩ :=
      ih hvt₁ (hz₁.trans hz) ho₁ hb₁ hm₁ ha₁ (by omega) hfit_next
    have hcond : (Cond.lt rZero rIdx).Holds x := by
      bv_wram_simp [Cond.holds_lt, hz, hm_reg]; exact hm_pos
    refine ⟨y, (hbody.loop_iter hcond hy).mono (by simp only [List.length_cons]; omega), ?_, hy_b,
      hy_sz.trans hsz₁, hy_fr.trans hfr₁, hy_mem.trans hmem₁⟩
    rw [hy_ans, hcell, hsplit]; congr 1; omega
  | case2 m hm_not_pos =>
    obtain rfl : m = 0 := by omega
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by simp), ?_, hb, rfl, rfl, rfl⟩
    · simp only [Cond.holds_lt, hz, hm_reg]; exact BitVec.lt_irrefl _
    · simpa only [List.take_zero, List.sum_nil, add_zero] using ha_reg

/-! ## Upward point-update loop (`updateLoop`) -/

def updateBody : Code standardSignature 12 :=
  .seq (.op (.bin .sub rTmp1 rIdx rOne))
    (.seq (.op (.bin .add rTmp2 rBase rTmp1))
      (.seq (.op (.load rAns rTmp2))
        (.seq (.op (.bin .add rAns rAns rDelta))
          (.seq (.op (.store rTmp2 rAns))
            (.seq (.op (.bin .and rTmp1 rIdx rTmp1))
              (.seq (.op (.bin .sub rTmp1 rIdx rTmp1))
                (.seq (.op (.bin .sub rTmp2 rLen rIdx))
                  (.branch (.lt rTmp2 rTmp1)
                    (.op (.const rIdx 0))
                    (.op (.bin .add rIdx rIdx rTmp1))))))))))

def updateLoop : Code standardSignature 12 :=
  .loop (.lt rZero rIdx) updateBody

/-- Compare with `FenwickTree/WordRAM.lean` `updateBody_exec`:
* 4 of 7 `Fits` proofs (`hf_sub1`, `hf_and`, `hf_lb`, `hf_rem`) **disappear**.
* Only the 3 real addition-overflow bounds + 3 subtraction-underflow bounds remain. -/
theorem updateBody_exec {w b n m δ : ℕ} {x : Data w 12}
    (ho : x.regs rOne = BitVec.ofNat w 1) (hb : x.regs rBase = BitVec.ofNat w b)
    (hsz : x.regs rLen = BitVec.ofNat w n)
    (hm_reg : x.regs rIdx = BitVec.ofNat w m) (hd_reg : x.regs rDelta = BitVec.ofNat w δ)
    (hm_pos : 0 < m) (hm_le : m ≤ n)
    (hfit_addr : b + n < 2 ^ w)
    (hfit_val : (x.mem (BitVec.ofNat w (b + (m - 1)))).toNat + δ < 2 ^ w) :
    ∃ x₁, ExecWithin .exact w updateBody x x₁ 11 ∧
      x₁.regs rZero = x.regs rZero ∧
      x₁.regs rOne = BitVec.ofNat w 1 ∧
      x₁.regs rBase = BitVec.ofNat w b ∧
      x₁.regs rLen = BitVec.ofNat w n ∧
      x₁.regs rFrontier = x.regs rFrontier ∧
      x₁.regs rDelta = BitVec.ofNat w δ ∧
      x₁.regs rIdx = (if n - m < lowbit m then 0 else BitVec.ofNat w (m + lowbit m)) ∧
      x₁.mem = Function.update x.mem (BitVec.ofNat w (b + (m - 1)))
        (x.mem (BitVec.ofNat w (b + (m - 1))) + BitVec.ofNat w δ) := by
  have hlb_le : lowbit m ≤ m := lowbit_le m
  have hand_le : m &&& (m - 1) ≤ m := by rw [and_pred_eq_sub_lowbit]; omega
  unfold updateBody
  bv_wram_exec [ho, hb, hsz, hm_reg, hd_reg, hfit_val, sub_and_pred_eq_lowbit]
  all_goals exact ⟨by bv_wram_simp, by bv_wram_simp [ho], by bv_wram_simp [hb],
    by bv_wram_simp [hsz], by bv_wram_simp, by bv_wram_simp [hd_reg],
    by bv_wram_simp; split_ifs; rfl, by bv_wram_simp⟩

/-- Full port of `FenwickTree.WordRAM.updateLoop_spec` against `FenwickTree.addLoop` and
`upChain`. -/
theorem updateLoop_spec {w b n m δ S : ℕ} {x : Data w 12}
    (hz : x.regs rZero = 0) (ho : x.regs rOne = BitVec.ofNat w 1)
    (hb : x.regs rBase = BitVec.ofNat w b) (hsz : x.regs rLen = BitVec.ofNat w n)
    (hm_reg : x.regs rIdx = BitVec.ofNat w m) (hd_reg : x.regs rDelta = BitVec.ofNat w δ)
    (hm_pos : 0 < m) (hm_le : m ≤ n)
    (hfit_addr : b + n < 2 ^ w)
    (hfit_sum : S + δ < 2 ^ w)
    (hcells : ∀ k, m ≤ k → k ≤ n → (x.mem (BitVec.ofNat w (b + (k - 1)))).toNat ≤ S) :
    ∃ y, ExecWithin .exact w updateLoop x y (13 * (upChain n m).length + 2) ∧
      (treeOfMem b n y.mem).tree = addLoop n m δ (treeOfMem b n x.mem).tree ∧
      (∀ a : BitVec w, (∀ i < n, a ≠ BitVec.ofNat w (b + i)) → y.mem a = x.mem a) ∧
      y.regs rBase = BitVec.ofNat w b ∧
      y.regs rLen = BitVec.ofNat w n ∧
      y.regs rFrontier = x.regs rFrontier := by
  induction m using (_root_.measure fun m => n + 1 - m).wf.induction generalizing x with
  | h m ih =>
    have hfit_val : (x.mem (BitVec.ofNat w (b + (m - 1)))).toNat + δ < 2 ^ w :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (hcells m (Nat.le_refl m) hm_le) δ) hfit_sum
    obtain ⟨x₁, hbody, hz₁, ho₁, hb₁, hsz₁, hfr₁, hd₁, hidx₁, hx₁_mem⟩ :=
      updateBody_exec ho hb hsz hm_reg hd_reg hm_pos hm_le hfit_addr hfit_val
    have hmod₁ : ∀ a : BitVec w, (∀ i < n, a ≠ BitVec.ofNat w (b + i)) → x₁.mem a = x.mem a := by
      intro a ha
      rw [hx₁_mem, Function.update_of_ne (ha (m - 1) (by omega))]
    have htree₁ : (treeOfMem b n x₁.mem).tree =
        (treeOfMem b n x.mem).tree.modify (m - 1) (· + δ) := by
      rw [hx₁_mem]
      exact tree_treeOfMem_update_add (by omega) (by omega) hfit_val
    have hcond : (Cond.lt rZero rIdx).Holds x := by
      bv_wram_simp [Cond.holds_lt, hz, hm_reg]; exact hm_pos
    have hlb_pos : 0 < lowbit m := lowbit_pos hm_pos
    by_cases hstop : n - m < lowbit m
    · simp only [hstop, ↓reduceIte] at hidx₁
      have hexit : ExecWithin .exact w updateLoop x₁ x₁ 2 :=
        ExecWithin.loop_exit
          (by simp only [Cond.holds_lt, hz₁, hz, hidx₁]; exact BitVec.lt_irrefl _)
      have hchain : (upChain n m).length = 1 := by
        rw [upChain]
        simp only [hm_pos, hm_le, and_self, ↓reduceDIte, List.length_cons]
        rw [upChain]
        have hnot : ¬ (0 < m + lowbit m ∧ m + lowbit m ≤ n) := by omega
        simp only [hnot, ↓reduceDIte, List.length_nil]
      have hloop_eq : addLoop n m δ (treeOfMem b n x.mem).tree =
          (treeOfMem b n x.mem).tree.modify (m - 1) (· + δ) := by
        conv_lhs => rw [addLoop]
        simp only [hm_pos, hm_le, and_self, ↓reduceDIte]
        conv_lhs => rw [addLoop]
        have hnot : ¬ (0 < m + lowbit m ∧ m + lowbit m ≤ n) := by omega
        simp only [hnot, ↓reduceDIte]
      exact ⟨x₁, (hbody.loop_iter hcond hexit).mono (by rw [hchain]),
        htree₁.trans hloop_eq.symm, hmod₁, hb₁, hsz₁, hfr₁⟩
    · simp only [hstop, ↓reduceIte] at hidx₁
      have hm_next_le : m + lowbit m ≤ n := by omega
      have hcells₁ : ∀ k, m + lowbit m ≤ k → k ≤ n →
          (x₁.mem (BitVec.ofNat w (b + (k - 1)))).toNat ≤ S := by
        intro k hk1 hk2
        have hne : BitVec.ofNat w (b + (k - 1)) ≠ BitVec.ofNat w (b + (m - 1)) :=
          ofNat_ne_of_lt (by omega) (by omega) (by omega)
        rw [hx₁_mem, Function.update_of_ne hne]
        exact hcells k (by omega) hk2
      obtain ⟨y, hy, hy_tree, hy_mod, hy_b, hy_sz, hy_fr⟩ :=
        @ih (m + lowbit m) (show n + 1 - (m + lowbit m) < n + 1 - m by omega)
          x₁ (hz₁.trans hz) ho₁ hb₁ hsz₁ hidx₁ hd₁ (by omega) hm_next_le hcells₁
      have hchain : (upChain n m).length = (upChain n (m + lowbit m)).length + 1 := by
        conv_lhs => rw [upChain]
        simp only [hm_pos, hm_le, and_self, ↓reduceDIte, List.length_cons]
      have hloop_eq : addLoop n m δ (treeOfMem b n x.mem).tree =
          addLoop n (m + lowbit m) δ ((treeOfMem b n x.mem).tree.modify (m - 1) (· + δ)) := by
        conv_lhs => rw [addLoop]
        simp only [hm_pos, hm_le, and_self, ↓reduceDIte]
      refine ⟨y, (hbody.loop_iter hcond hy).mono (by rw [hchain]; omega), ?_,
        fun a ha => (hy_mod a ha).trans (hmod₁ a ha), hy_b, hy_sz, hy_fr.trans hfr₁⟩
      rw [hy_tree, htree₁, hloop_eq]

end CslibFrontierTests.WordRAMBitVecPilot.Pilot2_FenwickTree
