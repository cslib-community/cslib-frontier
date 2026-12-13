/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.StridedComparisonCount
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Count and write all physical slot ranks within their gathered groups

The input tapes store keys and original scratch ordinals with stride two.
The output stores one rank per original scratch row. A rank counts the strictly smaller
keys in the same group, so equal keys share a rank. The theorem `exec` verifies `code`
on `initial` states whose ordinal array specifies a permutation.

## Main definitions

* `Cslib.WordRAM.GroupedRanks.code` visits the groups and writes the ranks.
* `Cslib.WordRAM.GroupedRanks.initial` loads the tape addresses and group dimensions.

## Main results

* `Cslib.WordRAM.GroupedRanks.exec` proves the ranks, memory frame and step bound.
-/

public section

namespace Cslib.WordRAM.GroupedRanks

private abbrev localBank : Fin 7 → Fin 15 := Fin.castAdd 8
private abbrev startPtr : Fin 15 := 0
private abbrev lastPtr : Fin 15 := 1
private abbrev two : Fin 15 := 2
private abbrev one : Fin 15 := 3
private abbrev query : Fin 15 := 4
private abbrev found : Fin 15 := 6
private abbrev cursor : Fin 15 := 7
private abbrev stop : Fin 15 := 8
private abbrev keys : Fin 15 := 9
private abbrev source : Fin 15 := 10
private abbrev target : Fin 15 := 11
private abbrev degree : Fin 15 := 12
private abbrev group : Fin 15 := 13
private abbrev address : Fin 15 := 14

private def setup : Code .exact 15 := ram_exact[
  group ← cursor / degree; group ← group * degree; startPtr ← two * group;
  startPtr ← keys + startPtr; lastPtr ← two * degree; lastPtr ← startPtr + lastPtr;
  address ← cursor * two; address ← keys + address; query ← *address; found ← #0]

private def finish : Code .exact 15 := ram_exact[
  address ← cursor * two; address ← source + address; address ← *address;
  address ← target + address; *address ← found; cursor ← cursor + one]

private def visit : Code .exact 15 :=
  .seq setup (.seq (StridedComparisonCount.code.rename localBank) finish)

/-- Run one native group count for each gathered slot and update its scratch rank. -/
def code : Code .exact 15 := .loop (.lt cursor stop) visit

/-- The gather input address points to the second word of the first record. -/
@[expose] def initial (keyBase ordBase dst count deg : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  ⟨![0, 0, 2, 1, 0, 0, 0, 0, count, keyBase, ordBase, dst, deg, 0, 0], mem⟩

private theorem exec_setup {w deg keyBase dst qry count : ℕ} (z : Data 15)
    (i : Fin count) (iAt : z.regs cursor = i.val) (readTwo : z.regs two = 2)
    (readOne : z.regs one = 1) (readDeg : z.regs degree = deg) (readKeys : z.regs keys = keyBase)
    (hDeg : 0 < deg) (hread : z.mem (keyBase + i.val * 2) = qry)
    (keyEnd : keyBase + 2 * count ≤ dst) (space : Fits w (dst + count))
    (groupEnd : i.val / deg * deg + deg ≤ count) :
    ∃ a, ExecWithin w setup z a 10 ∧ a.mem = z.mem ∧
      StridedComparisonCount.Ready (keyBase + 2 * (i.val / deg * deg)) 2 deg qry
        (a.comap localBank) := by
  let firstRow := i.val / deg * deg
  let groupBase := keyBase + 2 * firstRow
  have hi := i.isLt
  have iFit : Fits w (i.val / deg) := space.of_le ((Nat.div_le_self _ _).trans (by omega))
  have gFit : Fits w firstRow := space.of_le (by omega)
  have fromFit : Fits w groupBase := space.of_le (by omega)
  have offFit : Fits w (2 * firstRow) := space.of_le (by omega)
  have lenFit : Fits w (2 * deg) := space.of_le (by omega)
  have stopFit : Fits w (groupBase + 2 * deg) := space.of_le (by omega)
  have idxFit : Fits w (i.val * 2) := space.of_le (by omega)
  have srcFit : Fits w (keyBase + i.val * 2) := space.of_le (by omega)
  apply WP.exists_execWithin
  wram_exec [setup, iAt, readTwo, readOne, readDeg, readKeys, Nat.ne_of_gt hDeg, iFit,
    gFit, fromFit, offFit, lenFit, stopFit, idxFit, srcFit, hread, firstRow, groupBase]
  refine ⟨rfl, ?_⟩
  intro q hq
  fin_cases q <;> first | rfl | exact readTwo | exact readOne | contradiction

private theorem exec_finish {w count ordBase dst rank : ℕ} (b : Data 15) (i j : Fin count)
    (idxAt : b.regs cursor = i.val) (twoAt : b.regs two = 2) (oneAt : b.regs one = 1)
    (srcAt : b.regs source = ordBase) (dstAt : b.regs target = dst)
    (ordAt : b.mem (ordBase + i.val * 2) = j.val) (actual : b.regs found = rank)
    (ordEnd : ordBase + 2 * count ≤ dst) (space : Fits w (dst + count)) :
    ∃ y, ExecWithin w finish b y 6 ∧ y.regs cursor = i.val + 1 ∧
      y.mem = Function.update b.mem (dst + j.val) rank := by
  have hi := i.isLt
  have idxFit : Fits w (i.val * 2) := space.of_le (by omega)
  have addressFit : Fits w (ordBase + i.val * 2) := space.of_le (by omega)
  have destFit : Fits w (dst + j.val) := space.of_le (Nat.add_le_add_left j.isLt.le _)
  have nextFit : Fits w (i.val + 1) := space.of_le (by omega)
  apply WP.exists_execWithin
  wram_exec [finish, idxAt, twoAt, oneAt, srcAt, dstAt, ordAt, actual, idxFit, addressFit,
    destFit, nextFit]
  exact ⟨rfl, rfl⟩

/-- The original scratch ordinals form a permutation with equal-sized endpoint groups. -/
theorem exec {w groups deg : ℕ} (order : Fin (groups * deg) ≃ Fin (groups * deg))
    (keyBase ordBase dst : ℕ) (mem : ℕ → ℕ) (hDeg : 0 < deg)
    (keyEnd : keyBase + 2 * (groups * deg) ≤ dst) (ordEnd : ordBase + 2 * (groups * deg) ≤ dst)
    (space : Fits w (dst + groups * deg))
    (payload : ∀ i : Fin (groups * deg), mem (ordBase + 2 * i.val) = (order i).val) :
    ∃ y, ExecWithin w code (initial keyBase ordBase dst (groups * deg) deg mem) y
      ((7 * deg + 20) * (groups * deg) + 2) ∧
      (∀ i : Fin (groups * deg), y.mem (dst + (order i).val) =
        ∑ h : Fin deg, if mem (keyBase + 2 * ((i.val / deg) * deg) + 2 * h.val) <
          mem (keyBase + 2 * i.val) then 1 else 0) ∧
      ∀ a, a < dst ∨ dst + groups * deg ≤ a → y.mem a = mem a := by
  let count := groups * deg
  let x := initial keyBase ordBase dst count deg mem
  let expected (i : Fin count) := ∑ h : Fin deg,
    if mem (keyBase + 2 * (i.val / deg * deg) + 2 * h.val) < mem (keyBase + 2 * i.val)
    then 1 else 0
  let stable (z : Data 15) := ∀ k : Fin 15,
    k = two ∨ k = one ∨ (stop.val ≤ k.val ∧ k.val ≤ degree.val) → z.regs k = x.regs k
  let I (z : Data 15) := stable z ∧ z.regs cursor ≤ count ∧
    (∀ i : Fin count, i.val < z.regs cursor → z.mem (dst + (order i).val) = expected i) ∧
    ∀ a, a < dst ∨ dst + count ≤ a → z.mem a = mem a
  have first : I x := ⟨fun _ _ => rfl, Nat.zero_le _,
    fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩
  have progress (z : Data 15) (inv : I z) (cond : (Cond.lt cursor stop).Holds z) :
    ∃ y, ExecWithin w visit z y (7 * deg + 18) ∧ I y ∧
      count - y.regs cursor < count - z.regs cursor := by
    obtain ⟨controls, _, done, frame⟩ := inv
    have hc : z.regs cursor < count := by
      change z.regs cursor < z.regs stop at cond
      rwa [controls stop (.inr (.inr (by decide)))] at cond
    let i : Fin count := ⟨z.regs cursor, hc⟩
    let firstRow := (i.val / deg) * deg
    let groupBase := keyBase + 2 * firstRow
    let qry := mem (keyBase + 2 * i.val)
    have inGroup : i.val / deg < groups :=
      (Nat.div_lt_iff_lt_mul hDeg).mpr i.isLt
    have groupEnd : firstRow + deg ≤ count := by
      have h := Nat.mul_le_mul_right deg (Nat.succ_le_of_lt inGroup)
      rw [Nat.succ_mul] at h
      exact h
    have hi := i.isLt
    have fromEnd : groupBase + 2 * deg ≤ dst := by omega
    have hread : z.mem (keyBase + i.val * 2) = qry := by
      rw [Nat.mul_comm i.val]
      exact frame _ (.inl (by omega))
    have readTwo : z.regs two = 2 := controls two (.inl rfl)
    have readOne : z.regs one = 1 := controls one (.inr (.inl rfl))
    have readDeg : z.regs degree = deg := controls degree (.inr (.inr (by decide)))
    have readKeys : z.regs keys = keyBase := controls keys (.inr (.inr (by decide)))
    obtain ⟨a, aRun, aMem, ready⟩ :=
      exec_setup z i rfl readTwo readOne readDeg readKeys hDeg hread keyEnd space groupEnd
    have queryRun := StridedComparisonCount.exec (a.comap localBank) ready (by decide)
      (space.of_le (by omega))
    obtain ⟨b, bRun, ⟨bMem, foundAt⟩, _⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective 7 8) queryRun
    have actual : b.regs found = expected i := by
      change b.regs found = _ at foundAt
      rw [foundAt]
      apply Finset.sum_congr rfl
      intro h _
      have hh := h.isLt
      have hm : (a.comap localBank).mem (groupBase + 2 * h.val) = mem (groupBase + 2 * h.val) :=
        (congrFun aMem _).trans (frame _ (.inl (by omega)))
      change (if (a.comap localBank).mem (groupBase + 2 * h.val) < qry then 1 else 0) =
        if mem (groupBase + 2 * h.val) < qry then 1 else 0
      simp only [hm]
    have keep (k : Fin 15) (hk : k = two ∨ k = one ∨
        (cursor.val ≤ k.val ∧ k.val ≤ degree.val)) : b.regs k = z.regs k :=
      (bRun.regs_eq (Code.preserves_rename_of_forall fun j hj =>
        StridedComparisonCount.preserves j (by
          subst k
          exact (by decide : ∀ i : Fin 7, localBank i = two ∨ localBank i = one ∨
            (cursor.val ≤ i.val ∧ i.val ≤ degree.val) → i ≠ 0 ∧ i ≠ 5 ∧ i ≠ 6) j hk))).trans
        (aRun.regs_eq (Code.preserves_of_preservesAllPred (P := fun l =>
            l = two ∨ l = one ∨ (cursor.val ≤ l.val ∧ l.val ≤ degree.val)) (by decide) k hk))
    have idxAt : b.regs cursor = i.val := keep cursor (.inr (.inr (by decide)))
    have twoAt : b.regs two = 2 := (keep two (.inl rfl)).trans readTwo
    have oneAt : b.regs one = 1 := (keep one (.inr (.inl rfl))).trans readOne
    have srcAt : b.regs source = ordBase :=
      (keep source (.inr (.inr (by decide)))).trans (controls source (.inr (.inr (by decide))))
    have dstAt : b.regs target = dst :=
      (keep target (.inr (.inr (by decide)))).trans (controls target (.inr (.inr (by decide))))
    have unchanged : b.mem = z.mem := bMem.trans aMem
    have ordAt : b.mem (ordBase + i.val * 2) = (order i).val := by
      rw [unchanged, Nat.mul_comm i.val, frame _ (.inl (by omega))]
      exact payload i
    obtain ⟨y, run, pos, write⟩ :=
      exec_finish b i (order i) idxAt twoAt oneAt srcAt dstAt ordAt actual ordEnd space
    rw [unchanged] at write
    refine ⟨y, (aRun.seq (bRun.seq run)).mono (by omega), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k hk
      have before : k = two ∨ k = one ∨ (cursor.val ≤ k.val ∧ k.val ≤ degree.val) := by
        rcases hk with eq | eq | bounds
        · exact .inl eq
        · exact .inr (.inl eq)
        · exact .inr (.inr ⟨Nat.le_trans (by decide) bounds.1, bounds.2⟩)
      have framed := run.regs_eq (Code.preserves_of_preservesAllPred (P := fun l =>
        l = two ∨ l = one ∨ (stop.val ≤ l.val ∧ l.val ≤ degree.val)) (by decide) k hk)
      exact framed.trans ((keep k before).trans (controls k hk))
    · rw [pos]
      exact i.isLt
    · intro h hn
      rw [write]
      by_cases he : h = i
      · subst h
        rw [Function.update_self]
      · have ne : dst + (order h).val ≠ dst + (order i).val :=
          fun ht => he (order.injective (Fin.ext (Nat.add_left_cancel ht)))
        rw [Function.update_of_ne ne]
        apply done
        rw [pos] at hn
        have : h.val ≠ i.val := fun h => he (Fin.ext h)
        change h.val < i.val
        omega
    · intro loc out
      have hj := (order i).isLt
      rw [write, Function.update_of_ne (by omega)]
      exact frame _ out
    · rw [pos]
      change count - (i.val + 1) < count - i.val
      omega
  obtain ⟨y, run, ⟨ctl, lim, foundRanks, framed⟩, halted⟩ :=
    ExecWithin.loop_invariant I (fun z => count - z.regs cursor) progress first
  have endAt : y.regs cursor = count := by
    change ¬y.regs cursor < y.regs stop at halted
    have hstop : y.regs stop = count := ctl stop (.inr (.inr (by decide)))
    rw [hstop] at halted
    omega
  refine ⟨y, ?_, ?_, framed⟩
  · rw [show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm count,
      show 7 * deg + 18 + 2 = 7 * deg + 20 by omega] at run
    exact run
  · intro i
    apply foundRanks
    rw [endAt]
    exact i.isLt

end Cslib.WordRAM.GroupedRanks
